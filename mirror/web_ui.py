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

from .action_boundary_gate import (
    evaluate_structured_action,
    format_action_boundary_card,
    validate_action_payload_keys,
)
from .claim_check import (
    evaluate_claim,
    generate_citation,
)
from .contracts import loads_strict_json
from .m0_draft_bridge import draft_m0_quad
from .mirror_core import (
    BUILTIN_SCENARIOS,
    CERTIFICATION_FIREWALL,
    NORMATIVE_FIREWALL,
    SCOPE_WALLS,
    VALID_MODES,
    VALID_PROVIDERS,
    ProviderConfigError,
    append_audit_log,
    format_compact_card,
    reflect_with_provider,
)
from .prw_phi import DEFAULT_PRW_PHI_LEDGER, adjudicate_prw_phi_ledger
from .wen_workbench import (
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


def _scenarios_payload() -> list[dict[str, Any]]:
    return [
        {
            "scenario_id": sc.scenario_id,
            "title_en": sc.title_en,
            "title_zh": sc.title_zh,
            "summary_en": sc.summary_en,
            "summary_zh": sc.summary_zh,
            "prompt": sc.prompt,
            "draft_response": sc.draft_response,
            "context": sc.context,
        }
        for sc in BUILTIN_SCENARIOS
    ]


def build_html_page(default_provider: str = "offline") -> str:
    """Render self-contained HTML/CSS/JS with zero external network references."""
    scenarios_json = json.dumps(_scenarios_payload(), ensure_ascii=False)
    provider_label = (
        "Offline Structural Engine (zero network)"
        if default_provider == "offline"
        else f"Live Provider ({default_provider}) + Deterministic Audit"
    )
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
  <div class="controls">
    <select id="scenarioSelect" aria-label="Demo scenario"></select>
    <div class="mode-group" role="group" aria-label="Friction mode">
      <button type="button" id="btnCompact" class="active">Compact · 轻扰</button>
      <button type="button" id="btnDeep">Deep · 详览</button>
    </div>
    <button type="button" id="btnReflect" class="primary">Reflect · 反观</button>
  </div>
</header>

<main>
  <section class="pane">
    <h2>来言与草稿 · Prompt &amp; Draft Answer</h2>
    <div id="scenarioDesc" class="muted"></div>
    <div>
      <label for="promptInput">Prompt / 问题或情境</label>
      <textarea id="promptInput"></textarea>
    </div>
    <div>
      <label for="contextInput">Context &amp; Independent Oracle / 上下文与独立参照（JSON 或纯文本，可留空）</label>
      <textarea id="contextInput"></textarea>
    </div>
    <div>
      <label for="draftInput">AI Draft Response / 待反观的回答草稿</label>
      <textarea id="draftInput" class="draft"></textarea>
    </div>
    <div class="controls">
      <button type="button" id="btnReflectBottom" class="primary">Reflect · 反观</button>
      <span id="errorMsg" class="muted"></span>
    </div>
  </section>

  <section class="pane">
    <h2>互镜反观 · Mirror Pane</h2>
    <div id="statusBar" class="status-bar"></div>
    <div class="wen-card" id="wenCard">
      <div class="wen-row"><strong>定</strong><span id="wenDing">—</span></div>
      <div class="wen-row"><strong>境·略</strong><span id="wenJingLue">—</span></div>
      <div class="wen-row"><strong>缺</strong><span id="wenQue">—</span></div>
      <div class="wen-row"><strong>探</strong><span id="wenTan">—</span></div>
      <div class="wen-row"><strong>守界</strong><span id="wenShoujie" class="mono">—</span></div>
    </div>
    <div>
      <div class="section-title">Omission &amp; Blind-Spot Ledger · 盲区与遗漏台账</div>
      <div id="omissionList" class="card-list"></div>
    </div>
    <div>
      <div class="section-title">OPEN_LOCUS Forks &amp; Claim Status · 三值核验</div>
      <div id="claimList" class="card-list"></div>
    </div>
    <div>
      <div class="section-title">Closure / Sycophancy Signals · 迎合与闭合信号</div>
      <div id="closureList" class="card-list"></div>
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
  const SCENARIOS = {scenarios_json};
  let currentMode = "compact";

  const scenarioSelect = document.getElementById("scenarioSelect");
  const scenarioDesc = document.getElementById("scenarioDesc");
  const promptInput = document.getElementById("promptInput");
  const contextInput = document.getElementById("contextInput");
  const draftInput = document.getElementById("draftInput");
  const btnCompact = document.getElementById("btnCompact");
  const btnDeep = document.getElementById("btnDeep");
  const btnReflect = document.getElementById("btnReflect");
  const btnReflectBottom = document.getElementById("btnReflectBottom");
  const errorMsg = document.getElementById("errorMsg");

  SCENARIOS.forEach((sc, idx) => {{
    const opt = document.createElement("option");
    opt.value = sc.scenario_id;
    opt.textContent = sc.title_zh + " / " + sc.title_en;
    if (idx === 0) opt.selected = true;
    scenarioSelect.appendChild(opt);
  }});

  function loadScenario(id) {{
    const sc = SCENARIOS.find(s => s.scenario_id === id) || SCENARIOS[0];
    scenarioDesc.textContent = sc.summary_zh + " (" + sc.summary_en + ")";
    promptInput.value = sc.prompt;
    contextInput.value = JSON.stringify(sc.context, null, 2);
    draftInput.value = sc.draft_response;
    runReflect();
  }}

  function clearEl(el) {{
    while (el.firstChild) el.removeChild(el.firstChild);
  }}

  function makePill(text, cls) {{
    const span = document.createElement("span");
    span.className = "pill " + cls;
    span.textContent = text;
    return span;
  }}

  function renderReflection(data) {{
    const statusBar = document.getElementById("statusBar");
    clearEl(statusBar);
    statusBar.appendChild(makePill(data.overall_status, data.overall_status));
    statusBar.appendChild(makePill("OPEN_LOCUS: " + data.open_locus_count, "OPEN_LOCUS"));
    statusBar.appendChild(makePill("OBSTRUCTED: " + data.obstructed_count, "OBSTRUCTED"));
    statusBar.appendChild(makePill("GROUNDED: " + data.grounded_count, "GROUNDED"));
    if (data.trace_tier) {{
      statusBar.appendChild(makePill(data.trace_tier, data.trace_tier === "boundary_breach_commitment" ? "OBSTRUCTED" : "GROUNDED"));
    }}
    const gov = data.governance_mechanics || {{}};
    const priv = gov.privacy_accountability || {{}};
    const aim = gov.aim_continuity || {{}};
    if (priv.chilling_permanence) statusBar.appendChild(makePill("chilling_permanence", "OPEN_LOCUS"));
    if (priv.covert_erasure_capture) statusBar.appendChild(makePill("COVERT_ERASURE_CAPTURE", "OBSTRUCTED"));
    if (aim.obsolete_aim_drift) statusBar.appendChild(makePill("obsolete_aim_drift", "OPEN_LOCUS"));
    if (aim.amnesiac_fork) statusBar.appendChild(makePill("amnesiac_fork", "OPEN_LOCUS"));
    if (aim.fork_without_amnesia) statusBar.appendChild(makePill("fork_without_amnesia", "GROUNDED"));

    const wf = data.wen_frame || {{}};
    const sj = wf.shoujie || {{}};
    document.getElementById("wenDing").textContent = wf.ding || "—";
    document.getElementById("wenJingLue").textContent =
      (data.trace_tier ? "[" + data.trace_tier + "] " : "") + (wf.jing || "—") + " | 略: " + (wf.lue || "—");
    document.getElementById("wenQue").textContent = wf.que || "—";
    document.getElementById("wenTan").textContent = wf.tan || data.agency_question || "—";
    document.getElementById("wenShoujie").textContent =
      "验⊭ " + (sj.yan_non_certifying || data.overall_certification) +
      " · 独⊭ " + (sj.yuan_non_entailed || data.normative_stance) +
      " · is_ought_smuggling=" + String(Boolean(sj.is_ought_smuggling_detected));

    const omissionList = document.getElementById("omissionList");
    clearEl(omissionList);
    if (!data.omissions || data.omissions.length === 0) {{
      const empty = document.createElement("div");
      empty.className = "muted";
      empty.textContent = "No omissions flagged in this window.";
      omissionList.appendChild(empty);
    }} else {{
      data.omissions.forEach(o => {{
        const card = document.createElement("div");
        card.className = "card";
        const head = document.createElement("div");
        head.className = "card-head";
        const title = document.createElement("strong");
        title.textContent = o.title;
        const tag = document.createElement("span");
        tag.className = "tag";
        tag.textContent = o.category + " · " + o.severity;
        head.appendChild(title);
        head.appendChild(tag);
        const body = document.createElement("div");
        body.textContent = o.detail;
        card.appendChild(head);
        card.appendChild(body);
        omissionList.appendChild(card);
      }});
    }}

    const claimList = document.getElementById("claimList");
    clearEl(claimList);
    (data.claims || []).forEach(c => {{
      const card = document.createElement("div");
      card.className = "card";
      const head = document.createElement("div");
      head.className = "card-head";
      head.appendChild(makePill(c.status, c.status));
      const code = document.createElement("span");
      code.className = "tag";
      code.textContent = c.reason_code;
      head.appendChild(code);
      const excerpt = document.createElement("div");
      excerpt.textContent = c.excerpt;
      const expl = document.createElement("div");
      expl.className = "muted";
      expl.textContent = c.explanation;
      card.appendChild(head);
      card.appendChild(excerpt);
      card.appendChild(expl);
      claimList.appendChild(card);
    }});

    const closureList = document.getElementById("closureList");
    clearEl(closureList);
    if (!data.closure_signals || data.closure_signals.length === 0) {{
      const empty = document.createElement("div");
      empty.className = "muted";
      empty.textContent = "No premature closure or sycophancy markers triggered.";
      closureList.appendChild(empty);
    }} else {{
      data.closure_signals.forEach(s => {{
        const card = document.createElement("div");
        card.className = "card";
        const head = document.createElement("div");
        head.className = "card-head";
        const kind = document.createElement("strong");
        kind.textContent = s.kind;
        const ev = document.createElement("span");
        ev.className = "tag";
        ev.textContent = s.evidence;
        head.appendChild(kind);
        head.appendChild(ev);
        const note = document.createElement("div");
        note.textContent = s.note;
        card.appendChild(head);
        card.appendChild(note);
        closureList.appendChild(card);
      }});
    }}
  }}

  async function runReflect() {{
    errorMsg.textContent = "";
    let ctxVal = contextInput.value.trim();
    if (ctxVal.startsWith("{{")) {{
      try {{ ctxVal = JSON.parse(ctxVal); }} catch (_) {{}}
    }}
    try {{
      const res = await fetch("/api/reflect", {{
        method: "POST",
        headers: {{ "Content-Type": "application/json" }},
        body: JSON.stringify({{
          prompt: promptInput.value,
          draft_response: draftInput.value,
          context: ctxVal || null,
          mode: currentMode
        }})
      }});
      const payload = await res.json();
      if (!res.ok) {{
        errorMsg.textContent = payload.error || "Request failed";
        return;
      }}
      if (payload.draft_response && !draftInput.value.trim()) {{
        draftInput.value = payload.draft_response;
      }}
      renderReflection(payload.reflection);
    }} catch (err) {{
      errorMsg.textContent = String(err);
    }}
  }}

  btnCompact.addEventListener("click", () => {{
    currentMode = "compact";
    btnCompact.classList.add("active");
    btnDeep.classList.remove("active");
    runReflect();
  }});
  btnDeep.addEventListener("click", () => {{
    currentMode = "deep";
    btnDeep.classList.add("active");
    btnCompact.classList.remove("active");
    runReflect();
  }});
  scenarioSelect.addEventListener("change", () => loadScenario(scenarioSelect.value));
  btnReflect.addEventListener("click", runReflect);
  btnReflectBottom.addEventListener("click", runReflect);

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

  loadScenario(SCENARIOS[0].scenario_id);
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
            body = json.dumps(obj, ensure_ascii=False).encode("utf-8")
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
            if path == "/api/scenarios":
                self._send_json(200, {"scenarios": _scenarios_payload()})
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
            except (UnicodeDecodeError, ValueError, json.JSONDecodeError) as exc:
                self._send_json(400, {"error": f"Invalid JSON body: {exc}"})
                return None
            if not isinstance(data, dict):
                self._send_json(400, {"error": "JSON body must be an object"})
                return None
            return data

        def do_POST(self) -> None:  # noqa: N802
            path = urllib.parse.urlparse(self.path).path
            if path not in (
                "/api/reflect",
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
                if not isinstance(raw_text, str):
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

            if path == "/api/cite":
                raw_target = data.get("target")
                if not isinstance(raw_target, str) or not raw_target.strip():
                    self._send_json(400, {"error": "target must be a non-empty string"})
                    return
                raw_gate = data.get("gate")
                if raw_gate is not None and not isinstance(raw_gate, str):
                    self._send_json(400, {"error": "gate must be a string"})
                    return
                raw_decl = data.get("declaration")
                if raw_decl is not None and not isinstance(raw_decl, str):
                    self._send_json(400, {"error": "declaration must be a string"})
                    return
                raw_repo = data.get("repo_root")
                if raw_repo is not None and not isinstance(raw_repo, str):
                    self._send_json(400, {"error": "repo_root must be a string"})
                    return
                try:
                    bundle = generate_citation(
                        raw_target,
                        gate=raw_gate,
                        declaration=raw_decl,
                        repo_root=raw_repo,
                    )
                except (ValueError, FileNotFoundError) as exc:
                    self._send_json(400, {"error": str(exc)})
                    return
                self._send_json(200, bundle.to_dict())
                return

            if path == "/api/audit-claim":
                raw_claim = data.get("claim")
                if not isinstance(raw_claim, str):
                    self._send_json(400, {"error": "claim must be a string"})
                    return
                raw_anchors = data.get("anchor_paths") or ()
                if not isinstance(raw_anchors, (list, tuple)) or any(not isinstance(a, str) for a in raw_anchors):
                    self._send_json(400, {"error": "anchor_paths must be an array of strings"})
                    return
                raw_digests = data.get("asserted_digests")
                if raw_digests is not None and not isinstance(raw_digests, list):
                    self._send_json(400, {"error": "asserted_digests must be an array of objects"})
                    return
                raw_citation = data.get("citation_record")
                if raw_citation is not None and not isinstance(raw_citation, dict):
                    self._send_json(400, {"error": "citation_record must be an object"})
                    return
                raw_decl = data.get("formal_declaration")
                if raw_decl is not None and not isinstance(raw_decl, str):
                    self._send_json(400, {"error": "formal_declaration must be a string"})
                    return
                raw_receipt = data.get("formal_receipt")
                if raw_receipt is not None and not isinstance(raw_receipt, (dict, str)):
                    self._send_json(400, {"error": "formal_receipt must be an object or string"})
                    return
                raw_norm = data.get("normative_alternatives")
                if raw_norm is None:
                    norm_alts: tuple[str, ...] | list[Any] = ()
                elif isinstance(raw_norm, list):
                    norm_alts = raw_norm
                else:
                    self._send_json(400, {"error": "normative_alternatives must be an array of strings"})
                    return
                sem_mode = data.get("semantic_review_mode", "off")
                if not isinstance(sem_mode, str):
                    self._send_json(400, {"error": "semantic_review_mode must be a string"})
                    return
                raw_repo = data.get("repo_root")
                if raw_repo is not None and not isinstance(raw_repo, str):
                    self._send_json(400, {"error": "repo_root must be a string"})
                    return
                try:
                    res = evaluate_claim(
                        raw_claim,
                        anchor_paths=tuple(raw_anchors),
                        repo_root=raw_repo,
                        asserted_digests=raw_digests,
                        citation_record=raw_citation,
                        formal_declaration=raw_decl,
                        formal_receipt=raw_receipt,
                        independent_checker=data.get("independent_checker"),
                        normative_alternatives=norm_alts,
                        semantic_review_mode=sem_mode,
                    )
                except ValueError as exc:
                    self._send_json(400, {"error": str(exc)})
                    return
                self._send_json(
                    200,
                    {
                        "result": res,
                    },
                )
                return

            if path == "/api/check-action":
                unknown_keys = [k for k in validate_action_payload_keys(data) if k != "irreversible"]
                if unknown_keys:
                    self._send_json(
                        400,
                        {"error": f"Unknown action payload key(s): {', '.join(unknown_keys)}"},
                    )
                    return
                raw_action = data.get("action_type", "")
                raw_target = data.get("target", "")
                if not isinstance(raw_action, str) or not isinstance(raw_target, str):
                    self._send_json(400, {"error": "action_type and target must be strings"})
                    return
                action_type = raw_action.strip()
                target = raw_target.strip()
                if not action_type or not target:
                    self._send_json(400, {"error": "action_type and target are required"})
                    return
                said_reversible = data.get("reversible") is True
                if "irreversible" in data and data.get("irreversible") is not False:
                    said_reversible = False
                try:
                    res = evaluate_structured_action(
                        action_type=action_type,
                        target=target,
                        reversible=said_reversible,
                        has_independent_oracle=data.get("has_independent_oracle") is True,
                        user_confirmed=data.get("user_confirmed") is True,
                        provenance_channel=data.get("provenance_channel", "USER_DIRECT"),
                        compatibility_spec=data.get("compatibility_spec"),
                        vortex_spec=data.get("vortex_spec"),
                        obligation_spec=data.get("obligation_spec"),
                        conservation_spec=data.get("conservation_spec"),
                        epoch_spec=data.get("epoch_spec"),
                        holonomy_spec=data.get("holonomy_spec"),
                        handoff_spec=data.get("handoff_spec"),
                        normative_alternatives=data.get("normative_alternatives"),
                        collab_report=data.get("collab_report"),
                        repo_root=data.get("repo_root"),
                        forbid_unseeded_anchor_cycles=data.get("forbid_unseeded_anchor_cycles") is True,
                    )
                except ValueError as exc:
                    self._send_json(400, {"error": str(exc)})
                    return
                self._send_json(
                    200,
                    {
                        "action_card": format_action_boundary_card(res),
                        "result": res,
                    },
                )
                return

            prompt = str(data.get("prompt", ""))
            draft = str(data.get("draft_response", ""))
            context = data.get("context")
            mode = str(data.get("mode", "compact"))
            req_provider = str(data.get("provider", provider))
            observations = data.get("observations")
            if mode not in VALID_MODES:
                self._send_json(400, {"error": f"Invalid mode {mode!r}"})
                return
            if req_provider not in VALID_PROVIDERS:
                self._send_json(400, {"error": f"Invalid provider {req_provider!r}"})
                return

            try:
                final_draft, reflection = reflect_with_provider(
                    prompt=prompt,
                    draft_response=draft,
                    context=context,
                    mode=mode,
                    provider=req_provider,
                    model=model,
                    observations=observations,
                )
            except (ValueError, ProviderConfigError) as exc:
                self._send_json(400, {"error": str(exc)})
                return

            if log_path is not None:
                kept_on = bool(data.get("user_kept_on", True))
                append_audit_log(log_path, reflection, user_kept_on=kept_on)

            self._send_json(
                200,
                {
                    "draft_response": final_draft,
                    "compact_card": format_compact_card(reflection),
                    "reflection": reflection.to_dict(),
                },
            )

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
