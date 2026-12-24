// The offline reader can replay just two complete examples. The live reader
// binds a single declaration by name to the current Op 10 session. Never
// borrow a result or a register from the other reader on failure.
const arities = new Map([['subtractive_gcd', 3], ['step_countdown', 2], ['unbounded_increment', 1]]);
const finishes = {
  Halted: '定（运轨停机得值）',
  FuelExhausted: '缺（程序限燃用尽）',
  SuspendedCheckpoint: '未（预览步数已到）',
};

function frame(tick, registers, status, return_value, branch) {
  const verdict = status === 'Halted' ? `返 = ${return_value}`
    : status === 'FuelExhausted' ? '限燃用尽，返缺'
      : status === 'SuspendedCheckpoint' ? '预览暂停，尚无返回值' : '待步进';
  return { tick, registers, status, return_value, branch, verdict };
}

function offlineReplay(kind, args, budget) {
  const gcd = kind === 'subtractive_gcd';
  let [a, b, fuel] = args, steps = 0;
  const registers = () => gcd
    ? { 甲数: args[0], 乙数: args[1], 限燃: args[2], 左器: a, 右器: b, 余燃: fuel }
    : { 初储: args[0], 定耗: b, 现储: a, 步数: steps };
  const frames = [frame(0, registers(), 'Running', null, '初态')];
  for (let t = 1; t <= budget; t++) {
    if (gcd && a !== b && fuel > 0) {
      fuel--;
      if (a > b) a -= b;
      else b -= a;
    }
    if (gcd ? a === b : a <= b) {
      frames.push(frame(t, registers(), 'Halted', String(gcd ? a : steps), gcd ? '等数，返左器' : '返步数'));
      break;
    }
    if (gcd && !fuel) {
      frames.push(frame(t, registers(), 'FuelExhausted', '缺', '返缺'));
      break;
    }
    if (!gcd) {
      a -= b;
      steps++;
    }
    frames.push(frame(t, registers(), t === budget ? 'SuspendedCheckpoint' : 'Running', null,
      gcd ? '大者减小者' : '现储扣除定耗，步数加一'));
  }
  return { frames, engine: 'JS 原例' };
}

function validState(state, tick) {
  if (state?.tick !== tick || !state.registers || Array.isArray(state.registers)
      || typeof state.registers !== 'object' || !Object.keys(state.registers).length
      || !Object.values(state.registers).every(v => Number.isSafeInteger(v) && v >= 0)
      || typeof state.last_glyph !== 'string') return false;
  switch (state.status) {
    case 'Halted': return typeof state.return_value === 'string' && /^[0-9]+$/u.test(state.return_value);
    case 'FuelExhausted': return state.return_value === '缺';
    case 'Running':
    case 'SuspendedCheckpoint': return state.return_value === null;
    default: return false;
  }
}

function sameFinalState(a, b) {
  return a.status === b.status && a.return_value === b.return_value && a.last_glyph === b.last_glyph
    && a.fuel_remaining === b.fuel_remaining
    && Object.entries(a.registers).every(([name, value]) => b.registers[name] === value);
}

function liveReplay({ callOp, sessionId }, program, args, budget) {
  const binding = { session_id: sessionId, exec_name: program.name };
  const matches = r => r?.ok === true && !r.error && !r.error_code
    && r.session_id === sessionId && r.exec_name === program.name;
  const run = callOp(13, { ...binding, args, fuel_steps: budget });
  if (!matches(run) || run.kind !== program.kind
      || !Number.isInteger(run.ticks_executed) || run.ticks_executed < 1 || run.ticks_executed > budget
      || !validState(run.state, run.ticks_executed) || !Object.hasOwn(finishes, run.state.status)
      || !Number.isInteger(run.checkpoint_stride) || run.checkpoint_stride < 1
      || !Array.isArray(run.checkpoint_ticks) || run.checkpoint_ticks.length !== run.checkpoint_count
      || run.checkpoint_ticks[0] !== 0 || run.checkpoint_ticks.at(-1) > run.ticks_executed
      || run.checkpoint_ticks.some((t, i) => t !== run.checkpoint_stride * i)) {
    return { error: run?.error_code || 'E-EXEC-RUN' };
  }
  // Checkpoints may be sparse. The last checkpoint is not necessarily
  // the final step. Scrub every tick through the exact result of Op 13.
  const frames = [];
  const registers = Object.keys(run.state.registers);
  for (let t = 0; t <= run.ticks_executed; t++) {
    const replay = callOp(12, { ...binding, target_tick: t });
    const state = replay?.state;
    if (!matches(replay) || replay.target_tick !== t || !validState(state, t)
        || Object.keys(state.registers).length !== registers.length
        || registers.some(key => !Object.hasOwn(state.registers, key))
        || (t < run.ticks_executed && state.status !== 'Running')
        || program.params.some((p, i) => state.registers[p] !== args[i])
        || (t === run.ticks_executed && !sameFinalState(state, run.state))) {
      return { error: replay?.error_code || 'E-EXEC-REPLAY' };
    }
    frames.push(frame(t, state.registers, state.status, state.return_value, state.last_glyph));
  }
  return { frames, engine: 'Seed WASM', stride: run.checkpoint_stride, checkpoints: run.checkpoint_ticks };
}

export function withoutExecution(result, code) {
  const error = code || 'E-EXEC-UNSUPPORTED';
  // The first error may describe the unsupported preview while another
  // records a rejected promotion. Always retain Seed's document-level 悖.
  const preserveDiagnostic = result.overall_verdict.startsWith('悖')
    || (result.error_code && !result.error_code.startsWith('E-EXEC-') && !result.overall_verdict.startsWith('定'));
  return {
    ...result, turing_trace: null, execution_error: error,
    overall_verdict: preserveDiagnostic ? result.overall_verdict : `未（无可用运轨 · ${error}）`,
    error_code: result.error_code ?? error,
    error_codes: [...new Set([...result.error_codes, error])],
  };
}

export function withExecution(result, { argA = 48, argB = 18, fuelLimit = 32, maxFuel = 32 } = {}, { live, example }) {
  const names = result.source_analysis.exec_names;
  const programs = live ? live.response.turing_execs : (example ? [example] : []);
  if (!names.length && !programs?.length) return result;
  if (result.error_code || result.overall_verdict.startsWith('悖')) {
    return withoutExecution(result, result.error_code || 'E-EXEC-SESSION');
  }
  if (live && (live.response.ok !== true || live.response.session_id !== live.sessionId || !Array.isArray(programs))) {
    return withoutExecution(result, live.response.error_code || 'E-EXEC-SESSION');
  }
  const program = programs[0];
  if (names.length !== 1 || programs.length !== 1 || program?.kind === 'unsupported') {
    return withoutExecution(result, 'E-EXEC-UNSUPPORTED');
  }
  if (!program?.name || program.name !== names[0] || !arities.has(program.kind) || program.arity !== arities.get(program.kind)
      || !Array.isArray(program.params) || program.params.length !== program.arity
      || !program.params.every(n => typeof n === 'string' && n)) return withoutExecution(result, 'E-EXEC-DESCRIPTOR');
  const args = [argA, argB, fuelLimit].slice(0, program.arity);
  const bound = { ...result, execution_params: [...program.params] };
  const fail = code => withoutExecution(bound, code);
  if (!args.every(a => Number.isSafeInteger(a) && a >= 0 && a <= 999999)
      || !Number.isInteger(maxFuel) || maxFuel < 1 || maxFuel > 4096) return fail('E-EXEC-ARGUMENTS');
  // Only the complete C09 example carries the positive-drain promotion.
  // Seed checks its actual declaration, which may omit the promotion.
  if (!live && program.kind === 'step_countdown' && argB === 0) return fail('E-RANK-PRECONDITION');
  try {
    const trace = live ? liveReplay(live, program, args, maxFuel) : offlineReplay(program.kind, args, maxFuel);
    if (trace.error) return fail(trace.error);
    const status = trace.frames.at(-1).status;
    // A return value cannot establish a theorem in the same file, nor speak for clauses left unread,
    // nor replace another verdict the engine gave the text.
    const engineRefused = live && !result.overall_verdict.startsWith('定');
    const keep = status === 'Halted' && (engineRefused || result.source_analysis.theorem_names.length > 0
      || result.unread_clauses?.length > 0 || result.unchecked_claims?.length > 0);
    return {
      ...bound, turing_trace: { ...trace, name: program.name, kind: program.kind, args, maxFuel },
      overall_verdict: keep ? result.overall_verdict : finishes[status],
    };
  } catch {
    return fail('E-EXEC-CALL');
  }
}
