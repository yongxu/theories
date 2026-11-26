"""AI-written. Measure two unmodified Redis CLI subscribers at different BLOCK limits."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

from broker import Client, server


LIMITS = {"short": 180, "long": 1800}
DELAYS = {"fast": 20, "delayed": 550}
PUBLISH = """local value = redis.call('LPOP', KEYS[1])
if not value then return redis.error_reply('expected a pending obligation') end
return redis.call('XADD', KEYS[2], '*', 'payload', value)"""


def collect(process, argv, role, start):
    timed_out = False
    try:
        stdout, stderr = process.communicate(timeout=5)
    except subprocess.TimeoutExpired:
        timed_out = True
        process.kill()
        stdout, stderr = process.communicate()
    end = time.monotonic_ns()
    try:
        reply = json.loads(stdout)
        json_ok = True
    except ValueError:
        reply = None
        json_ok = False
    return {"role": role, "argv": argv, "pid": process.pid, "start_ns": start,
            "exit_ns": end, "returncode": process.returncode, "stdout": stdout,
            "stderr": stderr, "reply": reply, "json_ok": json_ok, "timed_out": timed_out}


def info_field(client, section, name):
    for line in client.cmd("INFO", section).splitlines():
        key, _, value = line.partition(":")
        if key == name:
            return value
    raise ValueError(f"Redis did not report {name} in INFO {section}")


def trial(cli, path, cli_version, redis_version, pair, order, arm):
    prefix = f"timed:{pair}:{arm}"
    stream = prefix + ":deliveries"
    pending = prefix + ":pending"
    payload = f"accepted-obligation-{pair}"
    row = {"pair": pair, "order": order, "arm": arm, "stream": stream,
           "pending_key": pending, "payload": payload, "delay_ms": DELAYS[arm],
           "short_ms": LIMITS["short"], "long_ms": LIMITS["long"],
           "cli_version": cli_version, "redis_version": redis_version, "error": None,
           "trial_start_ns": time.monotonic_ns()}
    tickets = {}
    with ThreadPoolExecutor(max_workers=4) as watchers:
        def launch(role, *args):
            argv = [cli, "-s", path, "-2", "--json", *args]
            start = time.monotonic_ns()
            proc = subprocess.Popen(argv, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                    stderr=subprocess.PIPE, text=True, encoding="utf-8")
            tickets[role] = watchers.submit(collect, proc, argv, role, start)

        try:
            with Client(path) as admin:
                launch("prior", "RPUSH", pending, payload)
                previous = tickets["prior"].result()
                if previous["returncode"] != 0 or previous["reply"] != 1:
                    raise RuntimeError("predecessor failed to enqueue the unique payload")
                receivers = ("short", "long") if pair % 2 == 0 else ("long", "short")
                for role in receivers:
                    launch(role, "XREAD", "BLOCK", str(LIMITS[role]), "STREAMS", stream, "0-0")
                rendezvous_limit = time.monotonic_ns() + 2_000_000_000
                while time.monotonic_ns() < rendezvous_limit:
                    blocked = int(info_field(admin, "clients", "blocked_clients"))
                    if blocked == 2:
                        break
                    time.sleep(0.001)
                else:
                    raise RuntimeError("two blocked subscribers were not observed before rendezvous expiry")
                row["blocked_clients"] = blocked
                row["ready_ns"] = time.monotonic_ns()
                row["target_ns"] = row["ready_ns"] + DELAYS[arm] * 1_000_000
                row["ready_client_list"] = admin.cmd("CLIENT", "LIST")
                remaining = row["target_ns"] - time.monotonic_ns()
                if remaining > 0:
                    time.sleep(remaining / 1_000_000_000)
                # The schedule only depends on rendezvous and the assigned delay.
                # Both subscribers continue waiting independently inside Redis.
                launch("publish", "EVAL", PUBLISH, "2", pending, stream)
                publication = tickets["publish"].result()
                row["dispatch_slip_ns"] = publication["start_ns"] - row["target_ns"]
                row["outstanding"] = admin.cmd("LLEN", pending)
                row["ledger"] = admin.cmd("XRANGE", stream, "-", "+")
        except (OSError, ValueError, RuntimeError) as exc:
            row["error"] = f"{type(exc).__name__}: {exc}"
        finally:
            for role, ticket in tickets.items():
                row[role] = ticket.result()
    row["trial_end_ns"] = time.monotonic_ns()
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    errors = []
    with args.out.open("x", encoding="utf-8") as output:
        try:
            cli = shutil.which("redis-cli")
            if not cli:
                raise RuntimeError("redis-cli must be available on PATH")
            cli_version = subprocess.check_output([cli, "--version"], text=True, timeout=5).strip()
            with server() as path, Client(path) as admin:
                redis_version = info_field(admin, "server", "redis_version")
                for pair in range(8):
                    arms = ("fast", "delayed") if pair % 2 == 0 else ("delayed", "fast")
                    for order, arm in enumerate(arms):
                        row = trial(cli, path, cli_version, redis_version, pair, order, arm)
                        output.write(json.dumps(row, sort_keys=True) + "\n")
                        output.flush()
                        os.fsync(output.fileno())
                        if row["error"] is not None:
                            errors.append({"pair": pair, "arm": arm, "error": row["error"]})
        except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
            errors.append({"run": f"{type(exc).__name__}: {exc}"})
    if errors:
        fault_log = args.out.with_name(args.out.name + ".errors.json")
        with fault_log.open("x", encoding="utf-8") as out:
            json.dump(errors, out, indent=2)
            out.write("\n")
        raise SystemExit(f"raw observations retained; setup or runtime errors recorded in {fault_log}")


if __name__ == "__main__":
    main()
