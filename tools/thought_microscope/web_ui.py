"""Self-contained local web UI for Thought Microscope (思微镜 · 非主宰关系演算显微镜).

Pure Python 3 stdlib http.server bound strictly to 127.0.0.1 / localhost.
Offline-first: zero external CDNs, fonts, stylesheets, or scripts.
Zero float literals or runtime floats; zero bare assert statements.
"""

from __future__ import annotations

from fractions import Fraction
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import html as html_lib
import json
import threading
from typing import Any, Mapping, Sequence
import urllib.parse

from .calculus import (
    CERTIFICATION_FIREWALL,
    ERR_FW2_BLOCK,
    ERR_S1_IMMUTABLE,
    NORMATIVE_FIREWALL,
    OPEN_LOCUS,
    VALID_SCRIPTS,
    MicroscopeEngine,
    MicroscopeError,
    canonical_sha256,
)
from .lexicon import GrowingOperatorSet, ScenarioSpec

LOOPBACK_HOSTS = frozenset({"127.0.0.1", "localhost"})
MAX_BODY_BYTES = 524_288  # 512 KiB


def validate_loopback_host(host: str) -> str:
    """Strictly allow only loopback hosts and normalize to 127.0.0.1."""
    cleaned = (host or "").strip().lower()
    if cleaned not in LOOPBACK_HOSTS:
        raise ValueError(
            f"Refusing non-loopback host {host!r}. Only '127.0.0.1' or 'localhost' is permitted."
        )
    return "127.0.0.1"


def to_json_safe(obj: Any) -> Any:
    """Recursively convert values into JSON-safe exact primitives without floats."""
    if obj is None or isinstance(obj, (bool, int, str)):
        return obj
    if isinstance(obj, Fraction):
        return str(obj)
    if isinstance(obj, Mapping):
        return {str(k): to_json_safe(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple, set, frozenset)):
        return [to_json_safe(item) for item in obj]
    if hasattr(obj, "to_dict") and callable(obj.to_dict):
        return to_json_safe(obj.to_dict())
    if hasattr(obj, "__dict__"):
        return to_json_safe(vars(obj))
    return str(obj)


def parse_operator_tokens(raw: Sequence[str] | str) -> list[str]:
    """Parse comma/arrow/whitespace separated operator tokens cleanly."""
    if not isinstance(raw, str):
        return [str(t).strip() for t in raw if str(t).strip()]
    normalized = raw.replace("→", ",").replace("->", ",").replace("，", ",").replace(";", ",")
    parts: list[str] = []
    for chunk in normalized.split(","):
        for piece in chunk.strip().split():
            if piece:
                parts.append(piece)
    return parts


def parse_csv_items(raw: Sequence[str] | str | None) -> list[str]:
    if raw is None:
        return []
    if not isinstance(raw, str):
        return [str(x).strip() for x in raw if str(x).strip()]
    normalized = raw.replace("，", ",").replace(";", ",")
    return [p.strip() for p in normalized.split(",") if p.strip()]


def _scenario_to_meta(sc: ScenarioSpec) -> dict[str, Any]:
    data = sc.to_dict(include_traces=False)
    data["scenario_id"] = sc.name
    return to_json_safe(data)


def _extract_error_code(exc: Exception) -> str:
    code = getattr(exc, "code", None)
    if code:
        return str(code)
    msg = str(exc)
    for candidate in (ERR_S1_IMMUTABLE, ERR_FW2_BLOCK, CERTIFICATION_FIREWALL):
        if candidate in msg:
            return candidate
    return "E_VALIDATION"


class MicroscopeSession:
    """Thread-safe session holding a GrowingOperatorSet and MicroscopeEngine."""

    def __init__(self) -> None:
        self._lock = threading.Lock()
        self.op_set = GrowingOperatorSet()
        self.engine = MicroscopeEngine()

    def list_scenarios(self) -> list[dict[str, Any]]:
        with self._lock:
            return [_scenario_to_meta(sc) for sc in self.op_set.list_scenarios()]

    def list_operators(self) -> list[dict[str, Any]]:
        with self._lock:
            return [to_json_safe(op.to_dict()) for op in self.op_set.list_operators()]

    def run_trace(
        self,
        *,
        scenario: str | None = None,
        ops: Sequence[str] | str | None = None,
        script: str = "zh",
        variant: str | None = None,
    ) -> dict[str, Any]:
        if script not in VALID_SCRIPTS:
            raise ValueError(f"Unsupported script {script!r}; expected one of {VALID_SCRIPTS}")
        with self._lock:
            has_ops = ops is not None and (
                (isinstance(ops, str) and bool(ops.strip()))
                or (not isinstance(ops, str) and len(ops) > 0)
            )
            if has_ops and ops is not None:
                tokens = parse_operator_tokens(ops)
                trace_res = self.op_set.compose_tokens(tokens, script=script, engine=self.engine)
                payload = to_json_safe(trace_res.to_dict())
            else:
                target_name = scenario
                if not target_name:
                    scenarios = self.op_set.list_scenarios()
                    if not scenarios:
                        raise ValueError("No scenarios available and no operators provided")
                    target_name = scenarios[0].name
                trace_res = self.op_set.run_scenario(
                    target_name,
                    script=script,
                    variant=variant,
                    engine=self.engine,
                )
                payload = to_json_safe(trace_res.to_dict())
                payload["scenario_id"] = target_name

            payload["overall_certification"] = CERTIFICATION_FIREWALL
            payload["normative_stance"] = NORMATIVE_FIREWALL
            if not payload.get("canonical_sha256"):
                payload["canonical_sha256"] = canonical_sha256(payload.get("steps", payload))
            return payload

    def check_isomorphism(
        self,
        *,
        scenario: str | None = None,
        ops: Sequence[str] | str | None = None,
        script: str | None = None,
    ) -> dict[str, Any]:
        with self._lock:
            has_ops = ops is not None and (
                (isinstance(ops, str) and bool(ops.strip()))
                or (not isinstance(ops, str) and len(ops) > 0)
            )
            if scenario and not has_ops:
                sc = self.op_set.get_scenario(scenario)
                rep = self.engine.check_script_isomorphism(
                    sc.initial_space,
                    sc.operators,
                    sc.operators,
                    script_a="zh",
                    script_b="en",
                    verify_sym=True,
                )
            elif has_ops and ops is not None:
                tokens = parse_operator_tokens(ops)
                if not tokens:
                    raise ValueError("Provide a scenario name or non-empty operator tokens")
                # Resolve tokens cleanly (respecting explicit script hint or auto-matching)
                resolved_ops = self.op_set.resolve_tokens(tokens, script=script or "zh")
                # If script hint wasn't specified and some tokens fell back to unmapped, try cross-script lookup
                if script is None:
                    matched = []
                    for tok, op in zip(tokens, resolved_ops):
                        if op.unmapped_tokens:
                            any_op = self.op_set.get(tok, script=None)
                            matched.append(any_op if any_op is not None else op)
                        else:
                            matched.append(op)
                    resolved_ops = tuple(matched)
                base_trace = self.op_set.compose_tokens(
                    [op.op_id for op in resolved_ops],
                    script="zh",
                    engine=self.engine,
                )
                rep = self.engine.check_script_isomorphism(
                    base_trace.initial_space,
                    resolved_ops,
                    resolved_ops,
                    script_a="zh",
                    script_b="en",
                    verify_sym=True,
                )
            else:
                raise ValueError("Provide a scenario name or non-empty operator tokens")

            payload = to_json_safe(rep.to_dict())
            payload["scenario_id"] = scenario
            payload["all_equal"] = bool(rep.isomorphic)
            payload["digests"] = dict(rep.all_scripts_sha256)
            payload["overall_certification"] = CERTIFICATION_FIREWALL
            payload["normative_stance"] = NORMATIVE_FIREWALL
            return payload

    def reify_operator(
        self,
        *,
        op_id: str,
        zh: str,
        en: str,
        sym: str,
        literal_sequence: Sequence[str],
        extra_conditions: Sequence[str],
        dropped_structure: Sequence[str],
        added_effects: Sequence[str],
        stratum: str = "S2",
        provenance: str = "web_ui:reify",
        lean_anchors: Sequence[str] = (),
        cluster: str = "合",
    ) -> dict[str, Any]:
        with self._lock:
            spec = self.op_set.reify(
                op_id=op_id,
                skins={"zh": zh, "en": en, "sym": sym},
                literal_sequence=list(literal_sequence),
                extra_conditions=list(extra_conditions),
                dropped_structure=list(dropped_structure),
                added_effects=list(added_effects),
                stratum=stratum,
                provenance=provenance,
                lean_anchors=tuple(lean_anchors),
                cluster=cluster,
            )
            return {
                "status": "reified",
                "operator": to_json_safe(spec.to_dict()),
                "operators": [to_json_safe(op.to_dict()) for op in self.op_set.list_operators()],
                "overall_certification": CERTIFICATION_FIREWALL,
                "normative_stance": NORMATIVE_FIREWALL,
            }

    def build_offline_snapshot(self) -> dict[str, Any]:
        """Precompute scenarios, operators, traces across all 3 scripts, and isomorphism reports."""
        scenarios = self.list_scenarios()
        operators = self.list_operators()
        traces: dict[str, dict[str, Any]] = {}
        isomorphisms: dict[str, Any] = {}
        for sc in scenarios:
            sc_id = str(sc["scenario_id"])
            traces[sc_id] = {}
            for scr in VALID_SCRIPTS:
                traces[sc_id][scr] = self.run_trace(scenario=sc_id, script=scr)
            isomorphisms[sc_id] = self.check_isomorphism(scenario=sc_id)
        return {
            "scenarios": scenarios,
            "operators": operators,
            "traces": traces,
            "isomorphisms": isomorphisms,
            "overall_certification": CERTIFICATION_FIREWALL,
            "normative_stance": NORMATIVE_FIREWALL,
        }


def build_html_page(
    snapshot: Mapping[str, Any] | None = None,
    *,
    initial_scenario: str | None = None,
    initial_script: str = "zh",
    standalone: bool = False,
) -> str:
    """Render self-contained offline-first HTML/CSS/JS Thought Microscope."""
    if initial_script not in VALID_SCRIPTS:
        initial_script = "zh"
    safe_snapshot = to_json_safe(
        snapshot
        or {
            "scenarios": [],
            "operators": [],
            "traces": {},
            "isomorphisms": {},
            "overall_certification": CERTIFICATION_FIREWALL,
            "normative_stance": NORMATIVE_FIREWALL,
        }
    )
    snapshot_json = json.dumps(safe_snapshot, ensure_ascii=False).replace("</", "<\\/")
    init_sc = json.dumps(initial_scenario or "", ensure_ascii=False)
    init_scr = json.dumps(initial_script, ensure_ascii=False)
    standalone_js = "true" if standalone else "false"
    mode_badge = (
        "Standalone Offline Snapshot · 离线静态快照"
        if standalone
        else "Local Server · 127.0.0.1 非主宰本地服务"
    )
    escaped_cert = html_lib.escape(CERTIFICATION_FIREWALL)
    escaped_norm = html_lib.escape(NORMATIVE_FIREWALL)
    escaped_open = html_lib.escape(OPEN_LOCUS)

    return f"""<!DOCTYPE html>
<html lang="zh-CN">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>思微镜 · Thought Microscope | 情境算子演算</title>
<style>
:root {{
  --bg: #f4f2ec;
  --surface: #fcfbf8;
  --surface-alt: #f0ede5;
  --border: #d5cfc1;
  --ink: #1e1d1a;
  --muted: #5c574e;
  --accent: #1d4e4e;
  --accent-soft: #e4efef;
  --blue: #1d4ed8;
  --blue-bg: #e8f0fe;
  --amber: #9a5200;
  --amber-bg: #fdf1dc;
  --crimson: #9f1d1d;
  --crimson-bg: #fdeaea;
  --violet: #5b21b6;
  --violet-bg: #efeafd;
  --emerald: #166534;
  --emerald-bg: #e7f6ec;
  --mono: ui-monospace, SFMono-Regular, Menlo, Monaco, Consolas, monospace;
  --sans: -apple-system, BlinkMacSystemFont, "Segoe UI", "PingFang SC", "Noto Sans CJK SC", sans-serif;
}}
* {{ box-sizing: border-box; }}
body {{
  margin: 0;
  background: var(--bg);
  color: var(--ink);
  font-family: var(--sans);
  line-height: 1.5;
}}
header.topbar {{
  background: var(--surface);
  border-bottom: 2px solid var(--border);
  padding: 12px 20px;
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  justify-content: space-between;
  gap: 12px;
  position: sticky;
  top: 0;
  z-index: 20;
}}
.brand {{
  display: flex;
  flex-direction: column;
  gap: 2px;
}}
.brand h1 {{
  margin: 0;
  font-size: 18px;
  font-weight: 700;
  letter-spacing: 0.01em;
}}
.brand .sub {{
  font-size: 12px;
  color: var(--muted);
}}
.top-controls {{
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 10px;
}}
select, input, textarea, button {{
  font-family: inherit;
  font-size: 13px;
  border-radius: 6px;
  border: 1px solid var(--border);
  background: #fff;
  color: var(--ink);
  padding: 6px 10px;
}}
button {{
  cursor: pointer;
  background: var(--surface);
  font-weight: 500;
}}
button:hover {{
  border-color: var(--accent);
}}
button.primary {{
  background: var(--accent);
  border-color: var(--accent);
  color: #fff;
}}
button.danger {{
  background: var(--crimson-bg);
  border-color: #e5b3b3;
  color: var(--crimson);
}}
.seg-group {{
  display: inline-flex;
  border: 1px solid var(--border);
  border-radius: 6px;
  overflow: hidden;
}}
.seg-group button {{
  border: none;
  border-radius: 0;
  padding: 6px 11px;
}}
.seg-group button.active {{
  background: var(--accent);
  color: #fff;
}}
.epistemic-banner {{
  background: #1f2421;
  color: #f4f2ec;
  padding: 7px 20px;
  font-size: 12px;
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  justify-content: space-between;
  gap: 10px;
}}
.epistemic-banner .mono {{
  font-family: var(--mono);
}}
.iso-badge {{
  display: inline-flex;
  align-items: center;
  gap: 6px;
  padding: 4px 10px;
  border-radius: 999px;
  font-family: var(--mono);
  font-size: 11px;
  font-weight: 700;
  border: 1px solid var(--border);
}}
.iso-badge.equal {{
  background: var(--emerald-bg);
  color: var(--emerald);
  border-color: #a9d9b8;
}}
.iso-badge.divergent {{
  background: var(--amber-bg);
  color: var(--amber);
  border-color: #e4c38e;
}}
.workspace {{
  max-width: 1380px;
  margin: 0 auto;
  padding: 16px 20px 28px;
  display: flex;
  flex-direction: column;
  gap: 16px;
}}
.panel {{
  background: var(--surface);
  border: 1px solid var(--border);
  border-radius: 10px;
  padding: 14px 16px;
}}
.panel-head {{
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  justify-content: space-between;
  gap: 10px;
  margin-bottom: 10px;
}}
.panel-head h2 {{
  margin: 0;
  font-size: 15px;
  color: var(--accent);
}}
.composer-row {{
  display: flex;
  flex-wrap: wrap;
  gap: 8px;
  align-items: center;
}}
.composer-row input {{
  flex: 1 1 340px;
  font-family: var(--mono);
}}
.highlights-row {{
  display: flex;
  flex-wrap: wrap;
  gap: 6px;
  margin-top: 8px;
}}
.chip-palette {{
  display: flex;
  flex-wrap: wrap;
  gap: 6px;
  margin-top: 10px;
  max-height: 150px;
  overflow-y: auto;
  padding-top: 4px;
}}
.op-chip {{
  font-size: 12px;
  padding: 3px 9px;
  border-radius: 999px;
  background: var(--surface-alt);
  border: 1px solid var(--border);
  cursor: pointer;
  display: inline-flex;
  align-items: center;
  gap: 5px;
}}
.op-chip:hover {{
  background: var(--accent-soft);
  border-color: var(--accent);
}}
.op-chip .stratum-tag {{
  font-family: var(--mono);
  font-size: 10px;
  color: var(--muted);
}}
.timeline-strip {{
  display: flex;
  flex-wrap: wrap;
  gap: 10px;
  align-items: stretch;
}}
.step-node {{
  min-width: 175px;
  max-width: 250px;
  flex: 1 1 185px;
  background: #fff;
  border: 2px solid var(--border);
  border-radius: 8px;
  padding: 10px;
  cursor: pointer;
  display: flex;
  flex-direction: column;
  gap: 6px;
  transition: border-color 120ms ease;
}}
.step-node:hover {{
  border-color: var(--accent);
}}
.step-node.selected {{
  border-color: var(--accent);
  background: var(--accent-soft);
}}
.step-node.retro-collapsed {{
  border-color: var(--blue);
  box-shadow: 0 0 0 2px rgba(29, 78, 216, 0.28);
}}
.step-top {{
  display: flex;
  justify-content: space-between;
  align-items: center;
  font-family: var(--mono);
  font-size: 11px;
  color: var(--muted);
}}
.step-token {{
  font-size: 16px;
  font-weight: 700;
}}
.step-opid {{
  font-family: var(--mono);
  font-size: 11px;
  color: var(--muted);
}}
.badge-row {{
  display: flex;
  flex-wrap: wrap;
  gap: 4px;
}}
.badge {{
  display: inline-block;
  font-family: var(--mono);
  font-size: 10.5px;
  font-weight: 700;
  padding: 2px 6px;
  border-radius: 4px;
  border: 1px solid transparent;
}}
.badge.back {{ background: var(--blue-bg); color: var(--blue); border-color: #b8cdfa; }}
.badge.p1 {{ background: var(--crimson-bg); color: var(--crimson); border-color: #eab5b5; }}
.badge.p2 {{ background: var(--amber-bg); color: var(--amber); border-color: #e9c992; }}
.badge.p3 {{ background: var(--violet-bg); color: var(--violet); border-color: #cbbaf7; }}
.badge.open {{ background: var(--amber-bg); color: var(--amber); border-color: #e4c38e; }}
.badge.idiom {{ background: var(--emerald-bg); color: var(--emerald); border-color: #a9d9b8; }}
.badge.meta {{ background: var(--accent-soft); color: var(--accent); border-color: #a8c7c7; }}
.channels-grid {{
  display: grid;
  grid-template-columns: repeat(2, minmax(0, 1fr));
  gap: 14px;
}}
@media (max-width: 960px) {{
  .channels-grid {{ grid-template-columns: 1fr; }}
}}
.channel-card {{
  background: #fff;
  border: 1px solid var(--border);
  border-radius: 8px;
  padding: 12px 14px;
  display: flex;
  flex-direction: column;
  gap: 8px;
}}
.channel-card h3 {{
  margin: 0;
  font-size: 13.5px;
  color: var(--accent);
  border-bottom: 1px solid var(--border);
  padding-bottom: 6px;
  display: flex;
  justify-content: space-between;
  align-items: center;
}}
.kv-list {{
  display: flex;
  flex-direction: column;
  gap: 6px;
  font-size: 13px;
}}
.kv-row {{
  display: flex;
  flex-wrap: wrap;
  gap: 6px;
  align-items: baseline;
}}
.kv-key {{
  font-family: var(--mono);
  font-size: 11.5px;
  font-weight: 700;
  color: var(--muted);
  min-width: 148px;
}}
.witness-box {{
  border: 1px solid #e6b8b8;
  background: var(--crimson-bg);
  border-radius: 6px;
  padding: 8px 10px;
  font-size: 12.5px;
}}
.witness-diff {{
  display: grid;
  grid-template-columns: 1fr 1fr;
  gap: 8px;
  margin-top: 6px;
}}
.witness-side {{
  background: #fff;
  border: 1px solid var(--border);
  border-radius: 5px;
  padding: 6px 8px;
  font-family: var(--mono);
  font-size: 11.5px;
}}
.res-row {{
  border: 1px solid var(--border);
  border-radius: 6px;
  padding: 6px 8px;
  font-size: 12px;
  font-family: var(--mono);
  background: var(--surface);
}}
.res-row.breach {{
  border-color: #e9c992;
  background: var(--amber-bg);
  color: var(--amber);
}}
.mobius-box {{
  border: 1px solid #cbbaf7;
  background: var(--violet-bg);
  border-radius: 6px;
  padding: 8px 10px;
  font-size: 12.5px;
}}
.idiom-box {{
  border: 1px solid #a9d9b8;
  background: var(--emerald-bg);
  border-radius: 6px;
  padding: 8px 10px;
  font-size: 12.5px;
}}
.drawer {{
  display: none;
  border: 2px solid var(--accent);
}}
.drawer.open {{
  display: block;
}}
.form-grid {{
  display: grid;
  grid-template-columns: repeat(3, minmax(0, 1fr));
  gap: 10px;
}}
@media (max-width: 820px) {{
  .form-grid {{ grid-template-columns: 1fr; }}
}}
.field label {{
  display: block;
  font-size: 11.5px;
  font-weight: 600;
  color: var(--muted);
  margin-bottom: 3px;
}}
.field input, .field select {{
  width: 100%;
}}
.feedback-box {{
  margin-top: 10px;
  padding: 8px 10px;
  border-radius: 6px;
  font-size: 12.5px;
  display: none;
}}
.feedback-box.ok {{
  display: block;
  background: var(--emerald-bg);
  border: 1px solid #a9d9b8;
  color: var(--emerald);
}}
.feedback-box.err {{
  display: block;
  background: var(--crimson-bg);
  border: 1px solid #eab5b5;
  color: var(--crimson);
}}
.muted {{ color: var(--muted); font-size: 12.5px; }}
.mono {{ font-family: var(--mono); }}
</style>
</head>
<body>
<header class="topbar">
  <div class="brand">
    <h1>思微镜 · Thought Microscope <span class="muted">情境算子演算 · Situational Operator Calculus</span></h1>
    <div class="sub">{html_lib.escape(mode_badge)} · 6-Channel Relational Differential Inspector</div>
  </div>
  <div class="top-controls">
    <select id="scenarioSelect" aria-label="Preset scenario"></select>
    <div class="seg-group" role="group" aria-label="Script switcher">
      <button type="button" data-script="zh" class="active">中文 zh</button>
      <button type="button" data-script="en">English en</button>
      <button type="button" data-script="sym">Symbolic sym</button>
    </div>
    <span id="isoBadge" class="iso-badge equal">ISO: checking…</span>
    <button type="button" id="toggleReifyBtn">+ Grow / Reify Operator · 生长算子</button>
  </div>
</header>

<div class="epistemic-banner">
  <div class="mono">验 ⊭ {escaped_cert} &nbsp;|&nbsp; 独 ⊭ {escaped_norm}</div>
  <div>Rule 2: 未言之域保持 <span class="mono">{escaped_open}</span> · 非主宰关系视野 (Non-Sovereign Relational Mirror)</div>
</div>

<div class="workspace">
  <section class="panel">
    <div class="panel-head">
      <h2>算子组合编排器 · Operator Sequence Composer</h2>
      <span id="scenarioSummary" class="muted"></span>
    </div>
    <div class="composer-row">
      <input id="opsInput" type="text" placeholder="输入算子序列，如: 打, 打水  或  只看渔获量  或  如[假], 东西">
      <button type="button" id="composeBtn" class="primary">Compose &amp; Inspect · 推演</button>
      <button type="button" id="resetScenarioBtn">Reset Preset · 重置预设</button>
    </div>
    <div id="scenarioHighlights" class="highlights-row"></div>
    <div id="composerError" class="muted"></div>
    <div id="opPalette" class="chip-palette"></div>
  </section>

  <section id="reifyDrawer" class="panel drawer">
    <div class="panel-head">
      <h2>算子生长与凝结 · Grow / Reify Operator Drawer (<span class="mono">GrowingOperatorSet</span>)</h2>
      <div class="top-controls">
        <button type="button" id="presetDongxiBtn">Preset: 东西</button>
        <button type="button" id="presetFengliuBtn">Preset: 风流</button>
        <button type="button" id="presetChumaiBtn">Preset: 出卖</button>
        <button type="button" id="presetS1FailBtn" class="danger">Test E_S1_IMMUTABLE</button>
        <button type="button" id="presetFw2FailBtn" class="danger">Test E_FW2_BLOCK</button>
      </div>
    </div>
    <div class="form-grid">
      <div class="field"><label>op_id</label><input id="reifyId" placeholder="idiom_dongxi_custom"></div>
      <div class="field"><label>中文 skin (zh)</label><input id="reifyZh" placeholder="东西"></div>
      <div class="field"><label>English skin (en)</label><input id="reifyEn" placeholder="thing_object"></div>
      <div class="field"><label>Symbolic skin (sym)</label><input id="reifySym" placeholder="IDIOM[E-W->OBJ]"></div>
      <div class="field"><label>Literal sequence (comma-sep)</label><input id="reifyLiteral" placeholder="东, 西"></div>
      <div class="field">
        <label>Stratum (S1=immutable, S2=calibrated, S3/U=isolated)</label>
        <select id="reifyStratum">
          <option value="S2" selected>S2 (Calibrated / Reified)</option>
          <option value="S1">S1 (Kernel Immutable)</option>
          <option value="S3">S3 (Normative / Isolated)</option>
          <option value="U">U (Unmapped / Isolated)</option>
        </select>
      </div>
      <div class="field"><label>extra_conditions (comma-sep)</label><input id="reifyExtra" placeholder="material_binding, non_directional"></div>
      <div class="field"><label>dropped_structure (comma-sep)</label><input id="reifyDropped" placeholder="east_axis, west_axis"></div>
      <div class="field"><label>added_effects (comma-sep)</label><input id="reifyAdded" placeholder="object_reification"></div>
      <div class="field"><label>lean_anchors (must be empty for S3/U)</label><input id="reifyAnchors" placeholder=""></div>
      <div class="field"><label>provenance</label><input id="reifyProv" value="web_ui:reify"></div>
    </div>
    <div class="composer-row" style="margin-top: 10px;">
      <button type="button" id="submitReifyBtn" class="primary">Register Reified Operator · 注册算子</button>
      <button type="button" id="closeReifyBtn">Close · 收起</button>
    </div>
    <div id="reifyFeedback" class="feedback-box"></div>
  </section>

  <section class="panel">
    <div class="panel-head">
      <h2>算子组合时间线 · Operator Composition Timeline</h2>
      <div id="traceMeta" class="mono muted"></div>
    </div>
    <div id="timelineStrip" class="timeline-strip"></div>
  </section>

  <section class="panel">
    <div class="panel-head">
      <h2>六通道差分显微镜 · 6-Channel Differential Inspector <span id="selectedStepLabel" class="mono"></span></h2>
      <div id="stepHighlightBadges" class="badge-row"></div>
    </div>
    <div id="channelsGrid" class="channels-grid"></div>
  </section>
</div>

<script>
(function() {{
  const SNAPSHOT = {snapshot_json};
  const STANDALONE = {standalone_js} || window.location.protocol === "file:";
  const INIT_SCENARIO = {init_sc};
  const INIT_SCRIPT = {init_scr};

  function scIdOf(sc, idx) {{
    return sc.scenario_id || sc.name || sc.id || ("sc_" + idx);
  }}

  let state = {{
    scenarios: SNAPSHOT.scenarios || [],
    operators: SNAPSHOT.operators || [],
    currentScenario: INIT_SCENARIO || ((SNAPSHOT.scenarios && SNAPSHOT.scenarios[0] && scIdOf(SNAPSHOT.scenarios[0], 0)) || ""),
    currentScript: INIT_SCRIPT || "zh",
    trace: null,
    isomorphism: null,
    selectedStepIndex: 0
  }};

  const scenarioSelect = document.getElementById("scenarioSelect");
  const scenarioSummary = document.getElementById("scenarioSummary");
  const scenarioHighlights = document.getElementById("scenarioHighlights");
  const opsInput = document.getElementById("opsInput");
  const composerError = document.getElementById("composerError");
  const opPalette = document.getElementById("opPalette");
  const isoBadge = document.getElementById("isoBadge");
  const timelineStrip = document.getElementById("timelineStrip");
  const traceMeta = document.getElementById("traceMeta");
  const channelsGrid = document.getElementById("channelsGrid");
  const selectedStepLabel = document.getElementById("selectedStepLabel");
  const stepHighlightBadges = document.getElementById("stepHighlightBadges");
  const reifyDrawer = document.getElementById("reifyDrawer");
  const reifyFeedback = document.getElementById("reifyFeedback");

  function clearEl(el) {{
    while (el.firstChild) el.removeChild(el.firstChild);
  }}

  function el(tag, cls, text) {{
    const node = document.createElement(tag);
    if (cls) node.className = cls;
    if (text !== undefined && text !== null) node.textContent = String(text);
    return node;
  }}

  function fmtVal(v) {{
    if (v === null || v === undefined) return "—";
    if (typeof v === "string" || typeof v === "number" || typeof v === "boolean") return String(v);
    if (Array.isArray(v)) return v.length ? v.map(fmtVal).join(", ") : "[]";
    return JSON.stringify(v);
  }}

  function addKvRow(parent, key, val) {{
    const row = el("div", "kv-row");
    row.appendChild(el("span", "kv-key", key));
    row.appendChild(el("span", "", fmtVal(val)));
    parent.appendChild(row);
  }}

  function renderScenarioSelect() {{
    clearEl(scenarioSelect);
    state.scenarios.forEach((sc, idx) => {{
      const id = scIdOf(sc, idx);
      const opt = document.createElement("option");
      opt.value = id;
      opt.textContent = (sc.title_zh || id) + " / " + (sc.title_en || id);
      if (id === state.currentScenario) opt.selected = true;
      scenarioSelect.appendChild(opt);
    }});
  }}

  function renderPalette() {{
    clearEl(opPalette);
    opPalette.appendChild(el("span", "muted", "可用算子 · Palette (click to append): "));
    state.operators.forEach(op => {{
      const skins = op.skins || {{}};
      const token = skins[state.currentScript] || skins.zh || op.op_id;
      const chip = document.createElement("button");
      chip.type = "button";
      chip.className = "op-chip";
      chip.title = (op.op_id || "") + " [" + (op.stratum || "?") + "] " + (op.cluster || "");
      chip.appendChild(el("span", "", token));
      chip.appendChild(el("span", "stratum-tag", op.stratum || ""));
      chip.addEventListener("click", () => {{
        const cur = opsInput.value.trim();
        opsInput.value = cur ? (cur + ", " + token) : token;
      }});
      opPalette.appendChild(chip);
    }});
  }}

  function hasDrainBreach(resDeltas) {{
    if (!Array.isArray(resDeltas)) return false;
    return resDeltas.some(r => r && (r.draw_le_supply === false || r.above_floor === false));
  }}

  function hasGluingConflict(gluing, dyn) {{
    if (gluing === "CONTRADICTION") return true;
    const wits = (dyn && dyn.p3_contradiction_witnesses) || [];
    return Array.isArray(wits) && wits.length > 0;
  }}

  function getStepBadges(step, traceRetro) {{
    const badges = [];
    const ig = step.info_gain || {{}};
    const il = step.info_loss || {{}};
    const dyn = step.dynamics_changes || {{}};
    const res = step.open_residual || {{}};
    const back = ig.backward_disambiguations || [];
    const blind = il.blindness_witnesses || [];
    const resDeltas = dyn.resource_deltas || [];
    const gluing = dyn.p3_gluing_status || "NONE";
    const openDims = res.untouched_dimensions || [];
    const unmapped = res.unmapped_tokens || [];
    const opId = String(step.op_id || "");
    const stepIdx = step.step_index;

    if (back.length > 0) badges.push(["back", "↩ 逆向消歧 (" + back.length + ")"]);
    if (Array.isArray(traceRetro) && traceRetro.some(r => r.origin_step_index === stepIdx)) {{
      badges.push(["back", "⇢ 被后续收束"]);
    }}
    if (blind.length > 0) badges.push(["p1", "⚠ P1 FiberSplit (" + blind.length + ")"]);
    if (hasDrainBreach(resDeltas)) badges.push(["p2", "⚡ P2 资源耗竭"]);
    if (hasGluingConflict(gluing, dyn)) badges.push(["p3", "∞ P3 MobiusTriCycle"]);
    if (openDims.length > 0 || unmapped.length > 0) badges.push(["open", "◇ OPEN_LOCUS 没说的"]);
    if (res.idiom_delta) badges.push(["idiom", "✦ IdiomDelta"]);
    if (opId.includes("meta_fork") || opId.includes("dang") || opId.includes("chang") || opId.includes("ru_")) {{
      badges.push(["meta", "❖ MetaFork / 如"]);
    }}
    return badges;
  }}

  function getRetroCollapsedIndices(selectedStep) {{
    const set = new Set();
    if (!selectedStep) return set;
    const back = (selectedStep.info_gain && selectedStep.info_gain.backward_disambiguations) || [];
    back.forEach(item => {{
      if (item && item.origin_step_index !== undefined && item.origin_step_index !== null) {{
        set.add(Number(item.origin_step_index));
      }}
    }});
    return set;
  }}

  function renderIsoBadge() {{
    const iso = state.isomorphism;
    if (!iso) {{
      isoBadge.className = "iso-badge divergent";
      isoBadge.textContent = "ISO: unavailable";
      return;
    }}
    const digests = iso.all_scripts_sha256 || iso.digests || {{}};
    const dZh = digests.zh || iso.sha256_a || "";
    const shortHash = dZh ? String(dZh).slice(0, 12) : "—";
    const ok = Boolean(iso.isomorphic !== undefined ? iso.isomorphic : iso.all_equal);
    if (ok) {{
      isoBadge.className = "iso-badge equal";
      isoBadge.textContent = "zh ≡ en ≡ sym · SHA256:" + shortHash;
      isoBadge.title = JSON.stringify(digests, null, 2);
    }} else {{
      isoBadge.className = "iso-badge divergent";
      isoBadge.textContent = "ISO DIFF · " + shortHash;
      isoBadge.title = JSON.stringify(iso.mismatches || digests, null, 2);
    }}
  }}

  function renderTimeline() {{
    clearEl(timelineStrip);
    const trace = state.trace;
    if (!trace || !Array.isArray(trace.steps) || trace.steps.length === 0) {{
      timelineStrip.appendChild(el("div", "muted", "暂无推演步骤 · No steps in trace."));
      traceMeta.textContent = "";
      return;
    }}
    const sha = trace.canonical_sha256 || trace.trace_sha256 || "—";
    traceMeta.textContent =
      "steps=" + trace.steps.length +
      " · sha256=" + String(sha).slice(0, 16) + "…" +
      " · " + (trace.overall_certification || "NEVER_CERTIFIED_BY_FINITE_LOGS");

    if (state.selectedStepIndex >= trace.steps.length) state.selectedStepIndex = 0;
    const selectedStep = trace.steps[state.selectedStepIndex];
    const retroSet = getRetroCollapsedIndices(selectedStep);
    const traceRetro = trace.retroactive_resolutions || [];

    trace.steps.forEach((step, idx) => {{
      const stepIdx = step.step_index !== undefined ? step.step_index : idx;
      const node = el("div", "step-node");
      if (idx === state.selectedStepIndex) node.classList.add("selected");
      if (retroSet.has(stepIdx)) node.classList.add("retro-collapsed");

      const top = el("div", "step-top");
      top.appendChild(el("span", "", "t=" + stepIdx));
      top.appendChild(el("span", "", (step.cluster || "") + " · " + (step.stratum || "")));
      node.appendChild(top);

      node.appendChild(el("div", "step-token", step.skin_label || step.op_id || ("op_" + idx)));
      node.appendChild(el("div", "step-opid", step.op_id || ""));

      const badgeRow = el("div", "badge-row");
      if (retroSet.has(stepIdx)) {{
        const selIdx = selectedStep.step_index !== undefined ? selectedStep.step_index : state.selectedStepIndex;
        badgeRow.appendChild(el("span", "badge back", "被 t=" + selIdx + " 逆向收束"));
      }}
      getStepBadges(step, traceRetro).forEach(([cls, label]) => {{
        badgeRow.appendChild(el("span", "badge " + cls, label));
      }});
      node.appendChild(badgeRow);

      node.addEventListener("click", () => {{
        state.selectedStepIndex = idx;
        renderTimeline();
        renderInspector();
      }});
      timelineStrip.appendChild(node);
    }});
  }}

  function renderInspector() {{
    clearEl(channelsGrid);
    clearEl(stepHighlightBadges);
    const trace = state.trace;
    if (!trace || !Array.isArray(trace.steps) || trace.steps.length === 0) {{
      selectedStepLabel.textContent = "";
      return;
    }}
    const step = trace.steps[state.selectedStepIndex] || trace.steps[0];
    const stepIdx = step.step_index !== undefined ? step.step_index : state.selectedStepIndex;
    selectedStepLabel.textContent = "t=" + stepIdx + " · " + (step.skin_label || step.op_id || "");

    getStepBadges(step, trace.retroactive_resolutions || []).forEach(([cls, label]) => {{
      stepHighlightBadges.appendChild(el("span", "badge " + cls, label));
    }});

    // Channel 1: Preconditions & Suspended Obligations
    const ch1 = el("div", "channel-card");
    ch1.appendChild(el("h3", "", "1. 前置条件与悬置义务 · Preconditions & Obligations"));
    const pre = step.preconditions || {{}};
    const kv1 = el("div", "kv-list");
    addKvRow(kv1, "satisfied", pre.satisfied);
    addKvRow(kv1, "suspended_obligations", pre.suspended_obligations);
    addKvRow(kv1, "violated", pre.violated);
    ch1.appendChild(kv1);
    channelsGrid.appendChild(ch1);

    // Channel 2: Information Gain & World Branch Survival
    const ch2 = el("div", "channel-card");
    ch2.appendChild(el("h3", "", "2. 信息增益与分支收束 · Info Gain & Narrowing"));
    const ig = step.info_gain || {{}};
    const kv2 = el("div", "kv-list");
    addKvRow(kv2, "worlds_before -> after", String(ig.worlds_before ?? "?") + " -> " + String(ig.worlds_after ?? "?"));
    addKvRow(kv2, "narrowing_ratio", ig.narrowing_ratio);
    addKvRow(kv2, "pruned_world_ids", ig.pruned_world_ids);
    addKvRow(kv2, "backward_disambiguations", ig.backward_disambiguations);
    ch2.appendChild(kv2);
    channelsGrid.appendChild(ch2);

    // Channel 3: Quotient Loss & FiberSplit Witness Diff
    const ch3 = el("div", "channel-card");
    ch3.appendChild(el("h3", "", "3. 商损失与盲区见证 · Quotient Loss & FiberSplit"));
    const il = step.info_loss || {{}};
    const kv3 = el("div", "kv-list");
    addKvRow(kv3, "quotient_merges", il.quotient_merges);
    ch3.appendChild(kv3);
    const witnesses = il.blindness_witnesses || [];
    if (witnesses.length === 0) {{
      ch3.appendChild(el("div", "muted", "无 FiberSplit 盲区见证 · No FiberSplit witness triggered."));
    }} else {{
      witnesses.forEach(w => {{
        const wbox = el("div", "witness-box");
        wbox.appendChild(el(
          "div",
          "",
          "FiberSplit Witness (" + (w.observer_id || "observer") + ") · shared_view=" +
            fmtVal(w.shared_view) + " · predicate=" + fmtVal(w.split_predicate)
        ));
        const diff = el("div", "witness-diff");
        const left = el("div", "witness-side");
        left.appendChild(el("div", "", "w1 (P holds): " + fmtVal(w.w1_id)));
        const right = el("div", "witness-side");
        right.appendChild(el("div", "", "w2 (¬P fails): " + fmtVal(w.w2_id)));
        diff.appendChild(left);
        diff.appendChild(right);
        wbox.appendChild(diff);
        ch3.appendChild(wbox);
      }});
    }}
    channelsGrid.appendChild(ch3);

    // Channel 4: Boundary Cuts
    const ch4 = el("div", "channel-card");
    ch4.appendChild(el("h3", "", "4. 边界切分 · Boundary Cuts"));
    const bc = step.boundary_cuts || {{}};
    const kv4 = el("div", "kv-list");
    addKvRow(kv4, "created", bc.created);
    addKvRow(kv4, "split", bc.split);
    addKvRow(kv4, "merged", bc.merged);
    addKvRow(kv4, "shifted", bc.shifted);
    ch4.appendChild(kv4);
    channelsGrid.appendChild(ch4);

    // Channel 5: Dynamics, Resources (P2) & Gluing (P3 MobiusTriCycle)
    const ch5 = el("div", "channel-card");
    ch5.appendChild(el("h3", "", "5. 动力学、资源(P2)与粘合(P3) · Dynamics & Gluing"));
    const dyn = step.dynamics_changes || {{}};
    const kv5 = el("div", "kv-list");
    addKvRow(kv5, "edge_deltas", dyn.edge_deltas);
    addKvRow(kv5, "commitment_deltas", dyn.commitment_deltas);
    addKvRow(kv5, "p3_gluing_status", dyn.p3_gluing_status);
    ch5.appendChild(kv5);
    const resDeltas = dyn.resource_deltas || [];
    if (resDeltas.length > 0) {{
      resDeltas.forEach(r => {{
        const breached = r.draw_le_supply === false || r.above_floor === false;
        const rdiv = el("div", breached ? "res-row breach" : "res-row");
        rdiv.textContent =
          (r.world_id || "?") + "." + (r.resource_id || "?") +
          " | storage: " + r.storage_before + "->" + r.storage_after +
          " | draw=" + r.draw + " supply=" + r.supply + " (net=" + r.net_flow + ")" +
          " | floor=" + r.floor + " margin=" + r.margin_after +
          (breached ? " [BREACH]" : " [OK]");
        ch5.appendChild(rdiv);
      }});
    }} else {{
      ch5.appendChild(el("div", "muted", "resource_deltas: []"));
    }}
    const p3Wits = dyn.p3_contradiction_witnesses || [];
    if (hasGluingConflict(dyn.p3_gluing_status || "NONE", dyn)) {{
      const mbox = el("div", "mobius-box");
      mbox.appendChild(el("div", "", "P3 MobiusTriCycle 局部自洽但全局无截面 (Local charts green, ¬GlobalSection)"));
      if (p3Wits.length > 0) {{
        p3Wits.forEach(gw => {{
          mbox.appendChild(el(
            "div",
            "mono",
            "[" + (gw.constraint_id || "?") + " | contexts=" + fmtVal(gw.contexts) + "] " + (gw.detail || "")
          ));
        }});
      }}
      ch5.appendChild(mbox);
    }}
    channelsGrid.appendChild(ch5);

    // Channel 6: Open Residuals ("没说的" / OPEN_LOCUS) & Idiom Delta
    const ch6 = el("div", "channel-card");
    ch6.appendChild(el("h3", "", "6. 未言之域(没说的)与习语增量 · OPEN_LOCUS & IdiomDelta"));
    const res = step.open_residual || {{}};
    const kv6 = el("div", "kv-list");
    addKvRow(kv6, "untouched (OPEN_LOCUS)", res.untouched_dimensions);
    addKvRow(kv6, "dimension_markers", res.dimension_markers);
    addKvRow(kv6, "unmapped_tokens", res.unmapped_tokens);
    ch6.appendChild(kv6);
    if (res.idiom_delta) {{
      const idbox = el("div", "idiom-box");
      idbox.appendChild(el("div", "", "IdiomDelta (Literal vs Reified)"));
      addKvRow(idbox, "literal_op_ids", res.idiom_delta.literal_op_ids);
      addKvRow(idbox, "extra_conditions", res.idiom_delta.extra_conditions);
      addKvRow(idbox, "dropped_structure", res.idiom_delta.dropped_structure);
      addKvRow(idbox, "added_effects", res.idiom_delta.added_effects);
      addKvRow(idbox, "provenance", res.idiom_delta.provenance);
      ch6.appendChild(idbox);
    }}
    channelsGrid.appendChild(ch6);
  }}

  async function loadScenario(scenarioId) {{
    composerError.textContent = "";
    state.currentScenario = scenarioId;
    state.selectedStepIndex = 0;
    const sc = state.scenarios.find((s, i) => scIdOf(s, i) === scenarioId);
    clearEl(scenarioHighlights);
    if (sc) {{
      scenarioSummary.textContent = (sc.summary_zh || "") + (sc.summary_en ? (" · " + sc.summary_en) : "");
      (sc.expected_highlights || []).forEach(h => {{
        scenarioHighlights.appendChild(el("span", "badge meta", h));
      }});
      const tmap = sc.tokens_by_script || {{}};
      if (tmap[state.currentScript]) {{
        opsInput.value = Array.isArray(tmap[state.currentScript])
          ? tmap[state.currentScript].join(", ")
          : String(tmap[state.currentScript]);
      }}
    }}

    if (STANDALONE && SNAPSHOT.traces && SNAPSHOT.traces[scenarioId]) {{
      state.trace = SNAPSHOT.traces[scenarioId][state.currentScript] || null;
      state.isomorphism = (SNAPSHOT.isomorphisms && SNAPSHOT.isomorphisms[scenarioId]) || null;
      renderPalette();
      renderIsoBadge();
      renderTimeline();
      renderInspector();
      return;
    }}

    try {{
      const [traceRes, isoRes] = await Promise.all([
        fetch("/api/trace", {{
          method: "POST",
          headers: {{ "Content-Type": "application/json" }},
          body: JSON.stringify({{ scenario: scenarioId, script: state.currentScript }})
        }}),
        fetch("/api/isomorphism", {{
          method: "POST",
          headers: {{ "Content-Type": "application/json" }},
          body: JSON.stringify({{ scenario: scenarioId }})
        }})
      ]);
      const traceData = await traceRes.json();
      if (!traceRes.ok) throw new Error(traceData.error || "Trace failed");
      const isoData = await isoRes.json();
      state.trace = traceData;
      state.isomorphism = isoRes.ok ? isoData : null;
    }} catch (err) {{
      composerError.textContent = String(err);
    }}
    renderPalette();
    renderIsoBadge();
    renderTimeline();
    renderInspector();
  }}

  async function runCustomCompose() {{
    composerError.textContent = "";
    const raw = opsInput.value.trim();
    if (!raw) {{
      loadScenario(state.currentScenario);
      return;
    }}
    if (STANDALONE) {{
      composerError.textContent = "Offline snapshot mode: switch preset scenarios or scripts; custom composition requires local server.";
      return;
    }}
    state.selectedStepIndex = 0;
    try {{
      const [traceRes, isoRes] = await Promise.all([
        fetch("/api/trace", {{
          method: "POST",
          headers: {{ "Content-Type": "application/json" }},
          body: JSON.stringify({{ ops: raw, script: state.currentScript }})
        }}),
        fetch("/api/isomorphism", {{
          method: "POST",
          headers: {{ "Content-Type": "application/json" }},
          body: JSON.stringify({{ ops: raw, script: state.currentScript }})
        }})
      ]);
      const traceData = await traceRes.json();
      if (!traceRes.ok) throw new Error(traceData.error || "Custom trace failed");
      const isoData = await isoRes.json();
      state.trace = traceData;
      state.isomorphism = isoRes.ok ? isoData : null;
    }} catch (err) {{
      composerError.textContent = String(err);
    }}
    renderPalette();
    renderIsoBadge();
    renderTimeline();
    renderInspector();
  }}

  async function submitReify() {{
    reifyFeedback.className = "feedback-box";
    reifyFeedback.textContent = "";
    if (STANDALONE) {{
      reifyFeedback.className = "feedback-box err";
      reifyFeedback.textContent = "Offline snapshot mode: live GrowingOperatorSet mutation requires local server.";
      return;
    }}
    const payload = {{
      op_id: document.getElementById("reifyId").value.trim(),
      zh: document.getElementById("reifyZh").value.trim(),
      en: document.getElementById("reifyEn").value.trim(),
      sym: document.getElementById("reifySym").value.trim(),
      literal: document.getElementById("reifyLiteral").value.trim(),
      stratum: document.getElementById("reifyStratum").value,
      extra: document.getElementById("reifyExtra").value.trim(),
      dropped: document.getElementById("reifyDropped").value.trim(),
      added: document.getElementById("reifyAdded").value.trim(),
      lean_anchors: document.getElementById("reifyAnchors").value.trim(),
      provenance: document.getElementById("reifyProv").value.trim() || "web_ui:reify"
    }};
    try {{
      const res = await fetch("/api/reify", {{
        method: "POST",
        headers: {{ "Content-Type": "application/json" }},
        body: JSON.stringify(payload)
      }});
      const data = await res.json();
      if (!res.ok) {{
        reifyFeedback.className = "feedback-box err";
        reifyFeedback.textContent = "[" + (data.error_code || "REJECTED") + "] " + (data.error || "Reify rejected");
        return;
      }}
      if (Array.isArray(data.operators)) state.operators = data.operators;
      renderPalette();
      reifyFeedback.className = "feedback-box ok";
      reifyFeedback.textContent = "Registered operator '" + payload.op_id + "' [" + payload.stratum + "] (" + (data.overall_certification || "NEVER_CERTIFIED_BY_FINITE_LOGS") + ").";
      const token = payload[state.currentScript] || payload.zh || payload.op_id;
      opsInput.value = opsInput.value.trim() ? (opsInput.value.trim() + ", " + token) : token;
    }} catch (err) {{
      reifyFeedback.className = "feedback-box err";
      reifyFeedback.textContent = String(err);
    }}
  }}

  function fillReifyForm(vals) {{
    document.getElementById("reifyId").value = vals.op_id;
    document.getElementById("reifyZh").value = vals.zh;
    document.getElementById("reifyEn").value = vals.en;
    document.getElementById("reifySym").value = vals.sym;
    document.getElementById("reifyLiteral").value = vals.literal;
    document.getElementById("reifyStratum").value = vals.stratum;
    document.getElementById("reifyExtra").value = vals.extra;
    document.getElementById("reifyDropped").value = vals.dropped;
    document.getElementById("reifyAdded").value = vals.added;
    document.getElementById("reifyAnchors").value = vals.anchors || "";
  }}

  document.querySelectorAll("[data-script]").forEach(btn => {{
    btn.addEventListener("click", () => {{
      state.currentScript = btn.getAttribute("data-script");
      document.querySelectorAll("[data-script]").forEach(b => b.classList.toggle("active", b === btn));
      loadScenario(state.currentScenario);
    }});
  }});

  scenarioSelect.addEventListener("change", () => loadScenario(scenarioSelect.value));
  document.getElementById("composeBtn").addEventListener("click", runCustomCompose);
  document.getElementById("resetScenarioBtn").addEventListener("click", () => loadScenario(state.currentScenario));
  document.getElementById("toggleReifyBtn").addEventListener("click", () => reifyDrawer.classList.toggle("open"));
  document.getElementById("closeReifyBtn").addEventListener("click", () => reifyDrawer.classList.remove("open"));
  document.getElementById("submitReifyBtn").addEventListener("click", submitReify);

  document.getElementById("presetDongxiBtn").addEventListener("click", () => fillReifyForm({{
    op_id: "idiom_dongxi_custom", zh: "东西_custom", en: "thing_object_custom", sym: "IDIOM[E-W->OBJ2]",
    literal: "东, 西", stratum: "S2", extra: "material_binding, non_directional",
    dropped: "east_axis, west_axis", added: "object_reification"
  }}));
  document.getElementById("presetFengliuBtn").addEventListener("click", () => fillReifyForm({{
    op_id: "idiom_fengliu_custom", zh: "风流_custom", en: "poetic_grace_custom", sym: "IDIOM[W-F->GRACE2]",
    literal: "风, 流", stratum: "S2", extra: "aesthetic_character_frame",
    dropped: "air_velocity, fluid_motion", added: "disposition_attr"
  }}));
  document.getElementById("presetChumaiBtn").addEventListener("click", () => fillReifyForm({{
    op_id: "idiom_chumai_custom", zh: "出卖_custom", en: "betray_sell_out_custom", sym: "IDIOM[EX-SELL->BETRAY2]",
    literal: "出, 卖", stratum: "S2", extra: "trust_breach_relation",
    dropped: "physical_exit, market_transfer", added: "trust_commitment_break"
  }}));
  document.getElementById("presetS1FailBtn").addEventListener("click", () => fillReifyForm({{
    op_id: "op_coarsen_catch_only", zh: "只看渔获量", en: "view_catch_only", sym: "Π[catch]",
    literal: "观, 略", stratum: "S1", extra: "overwrite_test",
    dropped: "none", added: "mutation_attempt"
  }}));
  document.getElementById("presetFw2FailBtn").addEventListener("click", () => fillReifyForm({{
    op_id: "normative_smuggle", zh: "应保生", en: "ought_preserve", sym: "S3[ANCHORED]",
    literal: "保, 生", stratum: "S3", extra: "normative_claim",
    dropped: "none", added: "smuggled_anchor", anchors: "Becoming.Kernel.FakeAnchor"
  }}));

  renderScenarioSelect();
  document.querySelectorAll("[data-script]").forEach(b => b.classList.toggle("active", b.getAttribute("data-script") === state.currentScript));
  if (state.currentScenario) {{
    loadScenario(state.currentScenario);
  }} else {{
    renderPalette();
    renderIsoBadge();
    renderTimeline();
    renderInspector();
  }}
}})();
</script>
</body>
</html>
"""


def make_handler(session: MicroscopeSession | None = None) -> type[BaseHTTPRequestHandler]:
    """Create a configured HTTP request handler class."""
    active_session = session if session is not None else MicroscopeSession()

    def _render_live_html() -> bytes:
        snap = active_session.build_offline_snapshot()
        return build_html_page(snap, standalone=False).encode("utf-8")

    class MicroscopeHandler(BaseHTTPRequestHandler):
        def log_message(self, format: str, *args: Any) -> None:  # noqa: A002
            return

        def _send_json(self, status: int, obj: Mapping[str, Any]) -> None:
            body = json.dumps(to_json_safe(obj), ensure_ascii=False).encode("utf-8")
            self.send_response(status)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(body)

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
                data = json.loads(raw.decode("utf-8"))
            except (UnicodeDecodeError, json.JSONDecodeError):
                self._send_json(400, {"error": "Invalid JSON body"})
                return None
            if not isinstance(data, dict):
                self._send_json(400, {"error": "JSON body must be an object"})
                return None
            return data

        def do_GET(self) -> None:  # noqa: N802
            path = urllib.parse.urlparse(self.path).path
            if path in ("/", "/index.html"):
                html_bytes = _render_live_html()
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
                        "service": "thought_microscope",
                        "overall_certification": CERTIFICATION_FIREWALL,
                        "normative_stance": NORMATIVE_FIREWALL,
                        "scripts": list(VALID_SCRIPTS),
                    },
                )
                return
            if path == "/api/scenarios":
                self._send_json(
                    200,
                    {
                        "scenarios": active_session.list_scenarios(),
                        "operators": active_session.list_operators(),
                        "overall_certification": CERTIFICATION_FIREWALL,
                        "normative_stance": NORMATIVE_FIREWALL,
                    },
                )
                return
            self._send_json(404, {"error": "Not found"})

        def do_POST(self) -> None:  # noqa: N802
            path = urllib.parse.urlparse(self.path).path
            if path not in ("/api/trace", "/api/isomorphism", "/api/reify"):
                self._send_json(404, {"error": "Not found"})
                return

            data = self._read_json_body()
            if data is None:
                return

            try:
                if path == "/api/trace":
                    scenario = data.get("scenario")
                    ops = data.get("ops")
                    script = str(data.get("script", "zh"))
                    variant = data.get("variant")
                    result = active_session.run_trace(
                        scenario=str(scenario) if scenario else None,
                        ops=ops,
                        script=script,
                        variant=str(variant) if variant else None,
                    )
                    self._send_json(200, result)
                    return

                if path == "/api/isomorphism":
                    scenario = data.get("scenario")
                    ops = data.get("ops")
                    script = data.get("script")
                    report = active_session.check_isomorphism(
                        scenario=str(scenario) if scenario else None,
                        ops=ops,
                        script=str(script) if script else None,
                    )
                    self._send_json(200, report)
                    return

                if path == "/api/reify":
                    op_id = str(data.get("op_id", "")).strip()
                    zh = str(data.get("zh", "")).strip()
                    en = str(data.get("en", "")).strip()
                    sym = str(data.get("sym", "")).strip()
                    if not op_id or not (zh or en or sym):
                        self._send_json(
                            400,
                            {
                                "error": "op_id and at least one script skin (zh/en/sym) are required",
                                "error_code": "E_VALIDATION",
                            },
                        )
                        return
                    literal_seq = parse_csv_items(
                        data.get("literal_sequence", data.get("literal"))
                    )
                    extra = parse_csv_items(
                        data.get("extra_conditions", data.get("extra"))
                    )
                    dropped = parse_csv_items(
                        data.get("dropped_structure", data.get("dropped"))
                    )
                    added = parse_csv_items(
                        data.get("added_effects", data.get("added"))
                    )
                    anchors = parse_csv_items(data.get("lean_anchors"))
                    stratum = str(data.get("stratum", "S2")).strip() or "S2"
                    provenance = str(data.get("provenance", "web_ui:reify")).strip() or "web_ui:reify"
                    cluster = str(data.get("cluster", "合")).strip() or "合"
                    result = active_session.reify_operator(
                        op_id=op_id,
                        zh=zh or op_id,
                        en=en or op_id,
                        sym=sym or op_id,
                        literal_sequence=literal_seq,
                        extra_conditions=extra,
                        dropped_structure=dropped,
                        added_effects=added,
                        stratum=stratum,
                        provenance=provenance,
                        lean_anchors=anchors,
                        cluster=cluster,
                    )
                    self._send_json(200, result)
                    return
            except (MicroscopeError, ValueError, KeyError) as exc:
                err_code = _extract_error_code(exc)
                self._send_json(
                    400,
                    {
                        "error": str(exc),
                        "error_code": err_code,
                        "overall_certification": CERTIFICATION_FIREWALL,
                        "normative_stance": NORMATIVE_FIREWALL,
                    },
                )

    return MicroscopeHandler


def create_server(
    host: str = "127.0.0.1",
    port: int = 8765,
    *,
    session: MicroscopeSession | None = None,
) -> ThreadingHTTPServer:
    """Create a strictly loopback-bound HTTP server for Thought Microscope."""
    bind_host = validate_loopback_host(host)
    handler = make_handler(session=session)
    return ThreadingHTTPServer((bind_host, int(port)), handler)


def serve_forever(
    host: str = "127.0.0.1",
    port: int = 8765,
    *,
    session: MicroscopeSession | None = None,
) -> None:
    """Run the local Thought Microscope web server until interrupted."""
    server = create_server(host=host, port=port, session=session)
    actual_host, actual_port = server.server_address[:2]
    print(f"Thought Microscope (思微镜) serving locally on http://{actual_host}:{actual_port}/")
    print(f"Firewalls: {CERTIFICATION_FIREWALL} | {NORMATIVE_FIREWALL}")
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        server.server_close()
