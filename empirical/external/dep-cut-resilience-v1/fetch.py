"""Read-only, cached access to crates.io, its sparse index and OSV.

Every response is stored under ``DEPCUT_CACHE`` (default: a scratch
directory outside the repository) so that a rerun reads the same bytes. A
manifest of SHA-256 digests for the cached files goes into the snapshot.
crates.io API calls are spaced at least 1.1 s apart, as its crawler
policy requires.
"""

from __future__ import annotations

import hashlib
import json
import os
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

UA = "theories-dep-cut-resilience-v1/1.0 (read-only research audit; 1 req/s)"
DEFAULT_CACHE = Path("/Users/ren/.gemini/antigravity/brain/9addf415-c71d-4572-a985-97c76c3de397/scratch/depcut-cache")


class Fetcher:
    def __init__(self, cache: Path | None = None, offline: bool = False):
        self.cache = Path(os.environ.get("DEPCUT_CACHE", cache or DEFAULT_CACHE))
        self.cache.mkdir(parents=True, exist_ok=True)
        self.offline = offline
        self._last_api = 0.0
        self.requests = 0

    def _path(self, kind: str, key: str) -> Path:
        safe = urllib.parse.quote(key, safe="")
        return self.cache / kind / f"{safe}.json"

    def _get(self, url: str, data: bytes | None = None, api: bool = False, attempts: int = 4):
        if self.offline:
            raise FileNotFoundError(url)
        for i in range(attempts):
            if api:
                wait = self._last_api + 1.1 - time.monotonic()
                if wait > 0:
                    time.sleep(wait)
                self._last_api = time.monotonic()
            headers = {"User-Agent": UA, "Accept": "application/json"}
            if data is not None:
                headers["Content-Type"] = "application/json"
            req = urllib.request.Request(url, data=data, headers=headers)
            try:
                with urllib.request.urlopen(req, timeout=60) as r:
                    self.requests += 1
                    return r.status, r.read()
            except urllib.error.HTTPError as e:
                if e.code == 404:
                    return 404, b""
                if e.code in (429, 500, 502, 503, 504) and i + 1 < attempts:
                    time.sleep(5 * (i + 1))
                    continue
                raise
            except (urllib.error.URLError, TimeoutError):
                if i + 1 < attempts:
                    time.sleep(5 * (i + 1))
                    continue
                raise
        raise RuntimeError(url)

    def _cached(self, kind: str, key: str, produce):
        path = self._path(kind, key)
        if path.exists():
            return json.loads(path.read_text(encoding="utf-8"))
        value = produce()
        path.parent.mkdir(parents=True, exist_ok=True)
        tmp = path.with_suffix(".tmp")
        tmp.write_text(json.dumps(value, sort_keys=True), encoding="utf-8")
        tmp.replace(path)
        return value

    # --- crates.io -------------------------------------------------------
    def top_crates(self, page: int, per_page: int = 100):
        def produce():
            url = f"https://crates.io/api/v1/crates?sort=downloads&per_page={per_page}&page={page}"
            status, body = self._get(url, api=True)
            data = json.loads(body)
            return [{"name": c["name"], "created_at": c["created_at"], "repository": c.get("repository"),
                     "downloads": c.get("downloads")} for c in data["crates"]]
        return self._cached("top", f"downloads-{per_page}-{page}", produce)

    def versions(self, name: str):
        """All published versions with creation time, yank flag and size."""
        def produce():
            out = []
            url = f"https://crates.io/api/v1/crates/{urllib.parse.quote(name)}/versions?per_page=100"
            seen = set()
            while url:
                status, body = self._get(url, api=True)
                if status == 404:
                    return None
                data = json.loads(body)
                for v in data.get("versions", []):
                    if v["num"] in seen:
                        continue
                    seen.add(v["num"])
                    out.append({"num": v["num"], "created_at": v["created_at"], "yanked": v["yanked"],
                                "updated_at": v.get("updated_at"), "crate_size": v.get("crate_size")})
                nxt = (data.get("meta") or {}).get("next_page")
                url = f"https://crates.io/api/v1/crates/{urllib.parse.quote(name)}/versions{nxt}" if nxt else None
            return out
        return self._cached("versions", name, produce)

    def depsdev_versions(self, name: str):
        """All version publication timestamps from deps.dev (fast, no crates.io throttle)."""
        def produce():
            url = f"https://api.deps.dev/v3/systems/cargo/packages/{urllib.parse.quote(name)}"
            status, body = self._get(url, api=False)
            if status == 404:
                return None
            data = json.loads(body)
            out = []
            for v in data.get("versions", []):
                ver = (v.get("versionKey") or {}).get("version")
                pub = v.get("publishedAt")
                if ver and pub:
                    out.append({"num": ver, "created_at": pub,
                                "yanked": bool(v.get("isDeprecated") and v.get("deprecatedReason") == "yanked"),
                                "updated_at": None, "crate_size": None})
            return out
        return self._cached("depsdev-versions", name, produce)

    def index(self, name: str):
        """Sparse-index lines (deps, features, yanked) for every version."""
        def produce():
            n = name.lower()
            if len(n) == 1:
                path = f"1/{n}"
            elif len(n) == 2:
                path = f"2/{n}"
            elif len(n) == 3:
                path = f"3/{n[0]}/{n}"
            else:
                path = f"{n[:2]}/{n[2:4]}/{n}"
            status, body = self._get(f"https://index.crates.io/{path}")
            if status == 404:
                return None
            return [json.loads(line) for line in body.decode("utf-8").splitlines() if line.strip()]
        return self._cached("index", name, produce)

    # --- OSV -------------------------------------------------------------
    def osv_ids(self, names: list[str]) -> dict[str, list[str]]:
        out: dict[str, list[str]] = {}
        todo = []
        for n in names:
            path = self._path("osv-ids", n)
            if path.exists():
                out[n] = json.loads(path.read_text(encoding="utf-8"))
            else:
                todo.append(n)
        for start in range(0, len(todo), 500):
            chunk = todo[start:start + 500]
            queries = [{"package": {"name": n, "ecosystem": "crates.io"}} for n in chunk]
            status, body = self._get("https://api.osv.dev/v1/querybatch",
                                     data=json.dumps({"queries": queries}).encode())
            results = json.loads(body)["results"]
            for n, res in zip(chunk, results, strict=True):
                ids = [v["id"] for v in res.get("vulns", [])]
                token = res.get("next_page_token")
                while token:
                    status, body = self._get("https://api.osv.dev/v1/query", data=json.dumps(
                        {"package": {"name": n, "ecosystem": "crates.io"}, "page_token": token}).encode())
                    more = json.loads(body)
                    ids += [v["id"] for v in more.get("vulns", [])]
                    token = more.get("next_page_token")
                ids = sorted(set(ids))
                path = self._path("osv-ids", n)
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(json.dumps(ids), encoding="utf-8")
                out[n] = ids
        return out

    def osv_record(self, vid: str):
        def produce():
            status, body = self._get(f"https://api.osv.dev/v1/vulns/{urllib.parse.quote(vid)}")
            return None if status == 404 else json.loads(body)
        return self._cached("osv", vid, produce)

    def manifest(self) -> dict:
        digest = hashlib.sha256()
        count = 0
        for path in sorted(self.cache.rglob("*.json")):
            digest.update(str(path.relative_to(self.cache)).encode())
            digest.update(hashlib.sha256(path.read_bytes()).digest())
            count += 1
        return {"cache_files": count, "cache_tree_sha256": digest.hexdigest()}
