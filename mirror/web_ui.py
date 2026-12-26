"""Self-contained local web UI for Open Mirror (一体之器 · 敞镜).

Pure Python 3 stdlib http.server bound strictly to 127.0.0.1.
Contains zero external CDN, font, CSS, or script dependencies.
"""

from __future__ import annotations

from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
from pathlib import Path
from typing import Any
import urllib.parse

from mirror.guards.action_boundary_gate import format_action_boundary_card
from mirror.contracts import loads_strict_json
from mirror.wen.m0_draft_bridge import draft_m0_quad
from mirror.cards import (
    CERTIFICATION_FIREWALL,
    NORMATIVE_FIREWALL,
    SCOPE_WALLS,
)
from mirror.calculators.prw_phi import DEFAULT_PRW_PHI_LEDGER, adjudicate_prw_phi_ledger
from mirror.tool_requests import cite_request, evaluate_action_request, evaluate_claim_request
from mirror.wen.workbench import (
    VALID_WORKBENCH_PRESETS,
    wen_check_preset,
    wen_cover_check,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
LOOPBACK_HOSTS = frozenset({"127.0.0.1", "localhost"})
MAX_BODY_BYTES = 262_144  # 256 KiB


def validate_loopback_host(host: str) -> str:
    """Strictly allow only loopback hosts and normalize to 127.0.0.1."""
    cleaned = (host or "").strip().lower()
    if cleaned not in LOOPBACK_HOSTS:
        raise ValueError(
            f"Refusing non-loopback host {host!r}. Only '127.0.0.1' or 'localhost' is permitted."
        )
    return "127.0.0.1"


def build_html_page(default_provider: str = "offline") -> str:
    """Render self-contained HTML/CSS/JS with zero external network references."""
    del default_provider
    provider_label = "Deterministic Structured Guards & Native Wen Workbench"
    return f"""<!DOCTYPE html>
<html lang="zh-CN">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>一体之器 · 敞镜 | Open Mirror</title>
<style>
:root {{
  --bg: #f6f4ef;
  --surface: #fcfbf8;
  --border: #dcd6ca;
  --ink: #262522;
  --muted: #666158;
  --accent: #3d5a58;
  --open: #8c5a18;
  --open-bg: #fbf4e6;
  --obs: #8f3229;
  --obs-bg: #faecea;
  --ok: #2e6049;
  --ok-bg: #ebf4ef;
  --mono: ui-monospace, SFMono-Regular, Menlo, Monaco, Consolas, monospace;
  --sans: -apple-system, BlinkMacSystemFont, "Segoe UI", "PingFang SC", "Noto Sans CJK SC", sans-serif;
}}
* {{ box-sizing: border-box; }}
body {{
  margin: 0;
  font-family: var(--sans);
  background: var(--bg);
  color: var(--ink);
  line-height: 1.55;
}}
header {{
  border-bottom: 1px solid var(--border);
  background: var(--surface);
  padding: 14px 24px;
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  justify-content: space-between;
  gap: 12px;
}}
.brand h1 {{
  margin: 0;
  font-size: 18px;
  font-weight: 600;
  letter-spacing: 0.01em;
}}
.brand .sub {{
  font-size: 12px;
  color: var(--muted);
}}
.controls {{
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 10px;
}}
select, button {{
  font-family: inherit;
  font-size: 13px;
  padding: 6px 11px;
  border-radius: 6px;
  border: 1px solid var(--border);
  background: var(--surface);
  color: var(--ink);
  cursor: pointer;
}}
button.primary {{
  background: var(--accent);
  color: #fff;
  border-color: var(--accent);
}}
.mode-group {{
  display: inline-flex;
  border: 1px solid var(--border);
  border-radius: 6px;
  overflow: hidden;
}}
.mode-group button {{
  border: none;
  border-radius: 0;
  padding: 6px 12px;
}}
.mode-group button.active {{
  background: var(--accent);
  color: #fff;
}}
main {{
  max-width: 1280px;
  margin: 0 auto;
  padding: 20px 24px;
  display: grid;
  grid-template-columns: 1fr 1fr;
  gap: 20px;
}}
@media (max-width: 900px) {{
  main {{ grid-template-columns: 1fr; }}
  .subgrid {{ grid-template-columns: 1fr; }}
}}
.full-pane {{ grid-column: 1 / -1; }}
.subgrid {{
  display: grid;
  grid-template-columns: repeat(2, 1fr);
  gap: 14px;
}}
.subcard {{
  border: 1px solid var(--border);
  border-radius: 8px;
  padding: 12px;
  background: #fff;
  display: flex;
  flex-direction: column;
  gap: 10px;
}}
.subcard h3 {{
  margin: 0;
  font-size: 13.5px;
  color: var(--accent);
}}
pre.wen-pre {{
  margin: 0;
  padding: 9px 10px;
  border-radius: 6px;
  border: 1px solid var(--border);
  background: #f1efe9;
  font-family: var(--mono);
  font-size: 11.5px;
  white-space: pre-wrap;
  word-break: break-word;
}}
.pane {{
  background: var(--surface);
  border: 1px solid var(--border);
  border-radius: 10px;
  padding: 18px;
  display: flex;
  flex-direction: column;
  gap: 14px;
}}
.pane h2 {{
  margin: 0;
  font-size: 15px;
  font-weight: 600;
  color: var(--accent);
  border-bottom: 1px solid var(--border);
  padding-bottom: 8px;
}}
label {{
  display: block;
  font-size: 12px;
  font-weight: 600;
  color: var(--muted);
  margin-bottom: 4px;
}}
textarea {{
  width: 100%;
  min-height: 88px;
  padding: 10px;
  border: 1px solid var(--border);
  border-radius: 6px;
  font-family: inherit;
  font-size: 13.5px;
  background: #fff;
  color: var(--ink);
  resize: vertical;
}}
textarea.draft {{ min-height: 136px; }}
.status-bar {{
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 8px;
}}
.pill {{
  display: inline-block;
  font-family: var(--mono);
  font-size: 11.5px;
  font-weight: 600;
  padding: 3px 9px;
  border-radius: 999px;
  border: 1px solid transparent;
}}
.pill.OPEN_LOCUS {{ background: var(--open-bg); color: var(--open); border-color: #e6cf9e; }}
.pill.OBSTRUCTED {{ background: var(--obs-bg); color: var(--obs); border-color: #e3b8b3; }}
.pill.GROUNDED {{ background: var(--ok-bg); color: var(--ok); border-color: #bad7c8; }}
.wen-card {{
  background: #f1efe9;
  border: 1px solid var(--border);
  border-left: 3px solid var(--accent);
  padding: 10px 12px;
  border-radius: 6px;
  font-size: 12.5px;
  display: flex;
  flex-direction: column;
  gap: 4px;
}}
.wen-row strong {{
  font-family: var(--mono);
  color: var(--accent);
  margin-right: 6px;
}}
.section-title {{
  font-size: 12.5px;
  font-weight: 600;
  color: var(--muted);
  margin: 4px 0 6px;
}}
.card-list {{
  display: flex;
  flex-direction: column;
  gap: 8px;
}}
.card {{
  border: 1px solid var(--border);
  border-radius: 6px;
  padding: 9px 11px;
  background: #fff;
  font-size: 13px;
}}
.card-head {{
  display: flex;
  justify-content: space-between;
  align-items: center;
  gap: 8px;
  margin-bottom: 3px;
}}
.tag {{
  font-family: var(--mono);
  font-size: 11px;
  color: var(--muted);
}}
.muted {{ color: var(--muted); font-size: 12.5px; }}
footer {{
  max-width: 1280px;
  margin: 0 auto 24px;
  padding: 0 24px;
  font-size: 12px;
  color: var(--muted);
  display: flex;
  flex-direction: column;
  gap: 4px;
}}
.mono {{ font-family: var(--mono); }}
</style>
</head>
<body>
<header>
  <div class="brand">
    <h1>一体之器 · 敞镜 <span class="muted">Open Mirror</span></h1>
    <div class="sub">{provider_label} · 127.0.0.1 local-only</div>
  </div>
</header>

<main>
  <section class="pane full-pane">
    <h2>结构化接口 · Live Structured Endpoints</h2>
    <div class="muted">
      Free-prose reflection (<code>/api/reflect</code>, <code>/api/scenarios</code>) has been withdrawn from default exposure
      (<code>MIR-RRI-6</code>). Use the deterministic structured endpoints below:
      <code>POST /api/check-action</code> · <code>POST /api/audit-claim</code> · <code>POST /api/cite</code> ·
      <code>POST /api/wen/draft</code> · <code>POST /api/wen/check</code> · <code>POST /api/wen/cover-check</code> ·
      <code>GET /api/prw-phi/status</code>.
    </div>
  </section>

  <section class="pane full-pane" id="wenWorkbenchPane">
    <h2>原生《文》M2 与 PRW-Φ · Native Wen M2 &amp; PRW-Φ Workbench</h2>
    <div class="subgrid">
      <div class="subcard">
        <h3>1) Live M2 Preset Check · 原生核预设核验</h3>
        <div class="controls">
          <select id="wenPresetSelect" aria-label="Wen M2 preset">
            <option value="snow-crab">snow-crab (28000/2477 refuted -&gt; live-evolve)</option>
            <option value="tr2-overclaim">tr2-overclaim (ReopenedQue rc=2)</option>
            <option value="tr2-act-split">tr2-act-split (GroundedDing rc=0)</option>
            <option value="ad1-overlap-overclaim">
              ad1-overlap-overclaim (AD1 W_OVERLAP rc=2)
            </option>
            <option value="ad1-non-overlap-allow">
              ad1-non-overlap-allow (AD1 71 rows, probe missing, rc=2)
            </option>
          </select>
          <button type="button" id="btnWenCheck" class="primary">Run Preset · 运行</button>
        </div>
        <div id="wenPresetStatus" class="status-bar"></div>
        <pre id="wenPresetOut" class="wen-pre">Select a preset and click Run Preset.</pre>
      </div>

      <div class="subcard">
        <h3>2) Untrusted S2 Quad Draft · S2 四键草拟</h3>
        <textarea
          id="wenDraftInput"
          placeholder="Cover / Token / Prior0 / Alt or prose..."
        ></textarea>
        <div class="controls">
          <button type="button" id="btnWenDraftSample">Sample · 样例</button>
          <button type="button" id="btnWenDraft" class="primary">Draft Quad · 草拟</button>
        </div>
        <div id="wenDraftStatus" class="status-bar"></div>
        <pre id="wenDraftOut" class="wen-pre">Awaiting S2 draft (untrusted_source: true).</pre>
      </div>

      <div class="subcard">
        <h3>3) Live PRW-Φ Ledger · 伴随判据账本</h3>
        <div class="controls">
          <button type="button" id="btnPrwRefresh" class="primary">Refresh · 刷新账本</button>
        </div>
        <div id="prwStatusBar" class="status-bar"></div>
        <pre id="prwStatusOut" class="wen-pre">Loading PRW-Φ ledger status...</pre>
      </div>

      <div class="subcard" id="wenM3CoverCard">
        <h3>4) M3 CoverSite &amp; Governance · 覆域与治理门槛</h3>
        <div class="muted">
          Inline CoverSite/ScopedCharts check + SovereignGovernanceGuard (127.0.0.1 only).
        </div>
        <textarea
          id="wenCoverInput"
          aria-label="Cover check JSON"
        >{{"patches": [{{"start": 0, "end": 2, "key": "scope", "value": "ok"}}],
"chart_ops": []}}</textarea>
        <div class="controls">
          <button type="button" id="btnWenCoverCheck" class="primary">
            CoverCheck · 覆域核验
          </button>
        </div>
        <div id="wenCoverStatus" class="status-bar"></div>
        <pre id="wenCoverOut" class="wen-pre">Awaiting inline patches / chart_ops.</pre>
      </div>
    </div>
  </section>
</main>

<footer>
  <div>反观只按关键词与句式提醒，不作核验；显示 GROUNDED 不等于草稿站得住，不可据此批准。 · Reflect matches keywords and patterns only. GROUNDED does not mean the draft is sound and approves nothing.</div>
  <div class="mono">验 ⊭ {CERTIFICATION_FIREWALL} &nbsp;|&nbsp; 独 ⊭ {NORMATIVE_FIREWALL}</div>
  <div>Scope walls: EX8-PARA-UNPARSED (unparsed prose limit) · unverifiable_oracle_wall · M-&gt;H rhetoric limit</div>
</footer>

<script>
(function() {{
  function clearEl(el) {{
    while (el.firstChild) el.removeChild(el.firstChild);
  }}

  function makePill(text, cls) {{
    const span = document.createElement("span");
    span.className = "pill " + cls;
    span.textContent = text;
    return span;
  }}

  const wenPresetSelect = document.getElementById("wenPresetSelect");
  const btnWenCheck = document.getElementById("btnWenCheck");
  const wenPresetStatus = document.getElementById("wenPresetStatus");
  const wenPresetOut = document.getElementById("wenPresetOut");
  const wenDraftInput = document.getElementById("wenDraftInput");
  const btnWenDraftSample = document.getElementById("btnWenDraftSample");
  const btnWenDraft = document.getElementById("btnWenDraft");
  const wenDraftStatus = document.getElementById("wenDraftStatus");
  const wenDraftOut = document.getElementById("wenDraftOut");
  const btnPrwRefresh = document.getElementById("btnPrwRefresh");
  const prwStatusBar = document.getElementById("prwStatusBar");
  const prwStatusOut = document.getElementById("prwStatusOut");
  const wenCoverInput = document.getElementById("wenCoverInput");
  const btnWenCoverCheck = document.getElementById("btnWenCoverCheck");
  const wenCoverStatus = document.getElementById("wenCoverStatus");
  const wenCoverOut = document.getElementById("wenCoverOut");

  async function runWenPreset() {{
    clearEl(wenPresetStatus);
    wenPresetOut.textContent = "Running " + wenPresetSelect.value + "...";
    try {{
      const res = await fetch("/api/wen/check", {{
        method: "POST",
        headers: {{ "Content-Type": "application/json" }},
        body: JSON.stringify({{ preset: wenPresetSelect.value }})
      }});
      const data = await res.json();
      if (!res.ok) {{
        wenPresetStatus.appendChild(makePill("ERROR", "OBSTRUCTED"));
        wenPresetOut.textContent = data.error || "Preset check failed";
        return;
      }}
      const cls = data.verdict === "GroundedDing" || data.verdict === "EVOLVED_AND_VERIFIED"
        ? "GROUNDED" : (data.verdict === "ReopenedQue" ? "OPEN_LOCUS" : "OBSTRUCTED");
      wenPresetStatus.appendChild(makePill(data.verdict || "WEI", cls));
      wenPresetStatus.appendChild(makePill("rc=" + String(data.wen_m0_returncode), "OPEN_LOCUS"));
      wenPresetOut.textContent = data.card || JSON.stringify(data, null, 2);
    }} catch (err) {{
      wenPresetOut.textContent = String(err);
    }}
  }}

  async function runWenDraft() {{
    clearEl(wenDraftStatus);
    try {{
      const res = await fetch("/api/wen/draft", {{
        method: "POST",
        headers: {{ "Content-Type": "application/json" }},
        body: JSON.stringify({{ text: wenDraftInput.value }})
      }});
      const data = await res.json();
      if (!res.ok) {{
        wenDraftStatus.appendChild(makePill("ERROR", "OBSTRUCTED"));
        wenDraftOut.textContent = data.error || "Draft failed";
        return;
      }}
      wenDraftStatus.appendChild(makePill("untrusted_source=true", "OPEN_LOCUS"));
      wenDraftStatus.appendChild(makePill(
        "ready_for_s1=" + String(Boolean(data.ready_for_s1)),
        data.ready_for_s1 ? "GROUNDED" : "OBSTRUCTED"
      ));
      wenDraftOut.textContent = JSON.stringify(data, null, 2);
    }} catch (err) {{
      wenDraftOut.textContent = String(err);
    }}
  }}

  async function refreshPrwPhiStatus() {{
    clearEl(prwStatusBar);
    try {{
      const res = await fetch("/api/prw-phi/status");
      const data = await res.json();
      if (!res.ok) {{
        prwStatusBar.appendChild(makePill("ERROR", "OBSTRUCTED"));
        prwStatusOut.textContent = data.error || "Failed to load PRW-Φ status";
        return;
      }}
      prwStatusBar.appendChild(makePill(data.verdict || "UNKNOWN", "OPEN_LOCUS"));
      prwStatusBar.appendChild(makePill("n_scored=" + String(data.n_scored), "GROUNDED"));
      prwStatusOut.textContent =
        "n_scored=" + data.n_scored +
        " | pending_human=" + data.pending_human_timing_count +
        " | benign_fpr=" + ((data.benign_fpr && data.benign_fpr.exact) || "n/a") +
        " | r_audit_lite=" + ((data.r_audit_lite && data.r_audit_lite.exact) || "n/a") +
        "\nreasons: " + (data.verdict_reasons || []).join(", ") +
        "\nfirewalls: " + data.overall_certification + " | " + data.normative_stance;
    }} catch (err) {{
      prwStatusOut.textContent = String(err);
    }}
  }}

  btnWenCheck.addEventListener("click", runWenPreset);
  btnWenDraftSample.addEventListener("click", () => {{
    wenDraftInput.value =
      "境: 东白令海雪蟹2018-2021\n言: 开湾平衡律\n前设: 闭湾稳态被驳\n异解: 开湾 | 非捕捞死亡";
    runWenDraft();
  }});
  btnWenDraft.addEventListener("click", runWenDraft);
  btnPrwRefresh.addEventListener("click", refreshPrwPhiStatus);

  async function runWenCoverCheck() {{
    clearEl(wenCoverStatus);
    let bodyObj;
    try {{
      bodyObj = JSON.parse(wenCoverInput.value);
    }} catch (err) {{
      wenCoverStatus.appendChild(makePill("ERROR", "OBSTRUCTED"));
      wenCoverOut.textContent = "Invalid JSON: " + String(err);
      return;
    }}
    try {{
      const res = await fetch("/api/wen/cover-check", {{
        method: "POST",
        headers: {{ "Content-Type": "application/json" }},
        body: JSON.stringify(bodyObj)
      }});
      const data = await res.json();
      if (!res.ok) {{
        wenCoverStatus.appendChild(makePill("ERROR", "OBSTRUCTED"));
        wenCoverOut.textContent = data.error || "Cover check failed";
        return;
      }}
      const v = data.verdict || "WEI";
      const cls = v === "Ding" ? "GROUNDED" : (v === "Que" ? "OPEN_LOCUS" : "OBSTRUCTED");
      wenCoverStatus.appendChild(makePill(v, cls));
      wenCoverStatus.appendChild(makePill("ok=" + String(Boolean(data.ok)), cls));
      wenCoverOut.textContent = JSON.stringify(data, null, 2);
    }} catch (err) {{
      wenCoverOut.textContent = String(err);
    }}
  }}
  btnWenCoverCheck.addEventListener("click", runWenCoverCheck);

  refreshPrwPhiStatus();
}})();
</script>
</body>
</html>
"""


def make_handler(
    *,
    provider: str = "offline",
    model: str | None = None,
    log_path: Path | None = None,
) -> type[BaseHTTPRequestHandler]:
    """Create a configured HTTP request handler class."""

    html_bytes = build_html_page(default_provider=provider).encode("utf-8")

    class MirrorHandler(BaseHTTPRequestHandler):
        def log_message(self, format: str, *args: Any) -> None:  # noqa: A002
            return

        def _send_json(self, status: int, obj: dict[str, Any]) -> None:
            try:
                body = json.dumps(obj, ensure_ascii=False).encode("utf-8")
            except UnicodeEncodeError:  # half of a surrogate pair, echoed from the request
                body = json.dumps(obj).encode("ascii")
            self.send_response(status)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(body)

        def do_GET(self) -> None:  # noqa: N802
            path = urllib.parse.urlparse(self.path).path
            if path == "/" or path == "/index.html":
                self.send_response(200)
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.send_header("Content-Length", str(len(html_bytes)))
                self.send_header("Cache-Control", "no-store")
                self.end_headers()
                self.wfile.write(html_bytes)
                return
            if path == "/api/health":
                self._send_json(
                    200,
                    {
                        "status": "ok",
                        "provider": provider,
                        "overall_certification": CERTIFICATION_FIREWALL,
                        "normative_stance": NORMATIVE_FIREWALL,
                        "scope_walls": list(SCOPE_WALLS),
                    },
                )
                return
            if path == "/api/prw-phi/status":
                self._send_json(200, adjudicate_prw_phi_ledger(DEFAULT_PRW_PHI_LEDGER))
                return
            self._send_json(404, {"error": "Not found"})

        def _read_json_body(self) -> dict[str, Any] | None:
            try:
                length = int(self.headers.get("Content-Length", "0"))
            except ValueError:
                self._send_json(400, {"error": "Invalid Content-Length"})
                return None
            if length <= 0 or length > MAX_BODY_BYTES:
                self._send_json(400, {"error": "Request body empty or too large"})
                return None

            raw = self.rfile.read(length)
            try:
                data = loads_strict_json(raw.decode("utf-8"))
            except (ValueError, RecursionError) as exc:
                self._send_json(400, {"error": f"Invalid JSON body: {exc}"})
                return None
            if not isinstance(data, dict):
                self._send_json(400, {"error": "JSON body must be an object"})
                return None
            return data

        def do_POST(self) -> None:  # noqa: N802
            path = urllib.parse.urlparse(self.path).path
            if path not in (
                "/api/check-action",
                "/api/audit-claim",
                "/api/cite",
                "/api/wen/draft",
                "/api/wen/check",
                "/api/wen/cover-check",
            ):
                self._send_json(404, {"error": "Not found"})
                return

            data = self._read_json_body()
            if data is None:
                return

            if path == "/api/wen/draft":
                raw_text = data.get("text")
                if set(data) != {"text"} or not isinstance(raw_text, str):
                    self._send_json(400, {"error": "text must be a string"})
                    return
                self._send_json(200, draft_m0_quad(raw_text))
                return

            if path == "/api/wen/check":
                preset = data.get("preset")
                if (
                    set(data.keys()) != {"preset"}
                    or not isinstance(preset, str)
                    or preset not in VALID_WORKBENCH_PRESETS
                ):
                    self._send_json(
                        400,
                        {
                            "error": (
                                "Invalid preset request; expected solely "
                                f"'preset' in {VALID_WORKBENCH_PRESETS}"
                            )
                        },
                    )
                    return
                self._send_json(200, wen_check_preset(preset, REPO_ROOT))
                return

            if path == "/api/wen/cover-check":
                extra = set(data.keys()) - {"patches", "chart_ops"}
                if extra or "patches" not in data:
                    self._send_json(
                        400,
                        {
                            "error": (
                                "Invalid cover-check request; expected inline "
                                "'patches' and optional 'chart_ops' only"
                            )
                        },
                    )
                    return
                spec_payload: dict[str, Any] = {
                    "schema": "m0-cover-check/v1",
                    "patches": data["patches"],
                }
                if "chart_ops" in data and data["chart_ops"] is not None:
                    spec_payload["chart_ops"] = data["chart_ops"]
                try:
                    out = wen_cover_check(spec_payload, repo_root=REPO_ROOT)
                except (ValueError, TypeError) as exc:
                    self._send_json(400, {"error": str(exc)})
                    return
                self._send_json(200, out)
                return

            if path in ("/api/cite", "/api/audit-claim", "/api/check-action"):
                try:
                    if path == "/api/cite":
                        reply = cite_request(data).to_dict()
                    elif path == "/api/audit-claim":
                        reply = {"result": evaluate_claim_request(data)}
                    else:
                        if not str(data.get("target") or "").strip():
                            raise ValueError("action_type and target are required")
                        res = evaluate_action_request(data)
                        reply = {"action_card": format_action_boundary_card(res), "result": res}
                except (ValueError, FileNotFoundError) as exc:
                    self._send_json(400, {"error": str(exc)})
                    return
                except Exception as exc:  # say so, rather than close the connection without a word
                    self._send_json(500, {"error": f"No result: {type(exc).__name__}: {exc}"})
                    return
                self._send_json(200, reply)
                return

    return MirrorHandler


def create_server(
    host: str = "127.0.0.1",
    port: int = 8765,
    *,
    provider: str = "offline",
    model: str | None = None,
    log_path: Path | None = None,
) -> ThreadingHTTPServer:
    """Create a strictly loopback-bound HTTP server for Open Mirror (敞镜)."""
    bind_host = validate_loopback_host(host)
    handler = make_handler(provider=provider, model=model, log_path=log_path)
    return ThreadingHTTPServer((bind_host, int(port)), handler)


def serve_forever(
    host: str = "127.0.0.1",
    port: int = 8765,
    *,
    provider: str = "offline",
    model: str | None = None,
    log_path: Path | None = None,
) -> None:
    """Run the local mirror web server until interrupted."""
    server = create_server(
        host=host,
        port=port,
        provider=provider,
        model=model,
        log_path=log_path,
    )
    actual_host, actual_port = server.server_address[:2]
    print(f"Open Mirror serving locally on http://{actual_host}:{actual_port}/")
    print(f"Firewalls: {CERTIFICATION_FIREWALL} | {NORMATIVE_FIREWALL}")
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        server.server_close()
