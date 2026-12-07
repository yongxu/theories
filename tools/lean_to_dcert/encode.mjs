#!/usr/bin/env node
import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, readFileSync, writeFileSync } from 'node:fs';
import path from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '..', '..');
const HOST_PATH = path.join(REPO_ROOT, 'daoli-wasm', 'runtime', 'daoli_host.mjs');

const { createDaoliHost, createNodeModuleLoader, decodeBase64, encodeBase64 } = await import(
  pathToFileURL(HOST_PATH).href
);

const DCERT_MAGIC = Buffer.from('DCERT\x01', 'ascii');
const DCERT_VERSION = 1;
const utf8Encoder = new TextEncoder();
const utf8Decoder = new TextDecoder('utf-8', { fatal: true });

class ByteWriter {
  constructor(initialCap = 4096) {
    this.buf = Buffer.allocUnsafe(initialCap);
    this.len = 0;
  }
  ensure(extra) {
    if (this.len + extra <= this.buf.length) return;
    let next = this.buf.length * 2;
    while (next < this.len + extra) next *= 2;
    const nb = Buffer.allocUnsafe(next);
    this.buf.copy(nb, 0, 0, this.len);
    this.buf = nb;
  }
  u8(v) {
    this.ensure(1);
    this.buf[this.len++] = v & 0xff;
  }
  u32(v) {
    this.ensure(4);
    this.buf.writeUInt32LE(v >>> 0, this.len);
    this.len += 4;
  }
  bytes(b) {
    this.ensure(b.length);
    Buffer.from(b).copy(this.buf, this.len);
    this.len += b.length;
  }
  str(s) {
    const b = utf8Encoder.encode(String(s));
    this.u32(b.length);
    this.bytes(b);
  }
  finishWithSha256() {
    const payload = this.buf.subarray(0, this.len);
    const digest = createHash('sha256').update(payload).digest();
    this.bytes(digest);
    return new Uint8Array(this.buf.subarray(0, this.len));
  }
}

export function stratumToByte(s) {
  switch (s) {
    case 'S1': return 1;
    case 'S2': return 2;
    case 'S3': return 3;
    case 'U': return 4;
    default: throw new Error(`Unknown stratum: ${s}`);
  }
}

export function stratumLe(lhs, rhs) {
  if (lhs === 'U' || rhs === 'U') return lhs === 'U' && rhs === 'U';
  const rank = { S1: 1, S2: 2, S3: 3 };
  return (rank[lhs] ?? 99) <= (rank[rhs] ?? -1);
}

function encodeTaint(w, taint) {
  if (!taint) {
    w.u8(1); // S1
    w.u32(0);
    w.u32(0);
    return;
  }
  const s = typeof taint === 'string' ? taint : (taint.stratum || 'S1');
  const offers = Array.isArray(taint.offers) ? [...new Set(taint.offers)].sort((a, b) => a - b) : [];
  const effVars = Array.isArray(taint.eff_vars) ? [...new Set(taint.eff_vars)].sort((a, b) => a - b) : [];
  w.u8(stratumToByte(s));
  w.u32(offers.length);
  for (const o of offers) w.u32(o);
  w.u32(effVars.length);
  for (const e of effVars) w.u32(e);
}

function encodeLevel(w, root) {
  const stack = [root];
  while (stack.length > 0) {
    const node = stack.pop();
    const tag = node[0];
    if (tag === 'zero') {
      w.u8(0);
    } else if (tag === 'succ') {
      w.u8(1);
      stack.push(node[1]);
    } else if (tag === 'max') {
      w.u8(2);
      stack.push(node[2]);
      stack.push(node[1]);
    } else if (tag === 'imax') {
      w.u8(3);
      stack.push(node[2]);
      stack.push(node[1]);
    } else if (tag === 'param') {
      w.u8(4);
      w.u32(node[1]);
    } else {
      throw new Error(`Unsupported level node: ${JSON.stringify(node)}`);
    }
  }
}

function encodeTerm(w, root, idMap) {
  const stack = [root];
  while (stack.length > 0) {
    const node = stack.pop();
    const tag = node[0];
    if (tag === 'sort') {
      w.u8(0);
      encodeLevel(w, node[1]);
    } else if (tag === 'var') {
      w.u8(1);
      w.u32(node[1]);
    } else if (tag === 'const') {
      const cname = node[1];
      const cid = idMap.get(cname);
      if (cid === undefined) {
        throw new Error(`Missing ConstId in closure for '${cname}'`);
      }
      const lvls = node[2] || [];
      const effs = node[3] || [];
      w.u8(2);
      w.u32(cid);
      w.u32(lvls.length);
      for (const l of lvls) encodeLevel(w, l);
      w.u32(effs.length);
      for (const e of effs) encodeTaint(w, e);
    } else if (tag === 'pi') {
      w.u8(3);
      w.u8(0); // RoleSlot::Any
      encodeTaint(w, node[3] || null);
      encodeTaint(w, node[4] || null);
      stack.push(node[2]); // cod
      stack.push(node[1]); // dom
    } else if (tag === 'lam') {
      w.u8(4);
      w.u8(0); // RoleSlot::Any
      encodeTaint(w, node[3] || null);
      encodeTaint(w, node[4] || null);
      stack.push(node[2]); // body
      stack.push(node[1]); // dom
    } else if (tag === 'app') {
      w.u8(5);
      stack.push(node[2]); // arg
      stack.push(node[1]); // fn
    } else if (tag === 'let') {
      w.u8(6);
      stack.push(node[3]); // body
      stack.push(node[2]); // val
      stack.push(node[1]); // dom
    } else {
      throw new Error(`Unsupported term tag '${tag}': ${JSON.stringify(node).slice(0, 120)}`);
    }
  }
}

function declTaint(decl) {
  if (decl.declared_eff) return decl.declared_eff;
  const s = decl.declared_stratum || 'S1';
  if (s === 'S1') return { stratum: 'S1', offers: [], eff_vars: [] };
  if (s === 'S2') return { stratum: 'S2', offers: decl.offers || [1], eff_vars: [] };
  if (s === 'S3') return { stratum: 'S3', offers: decl.offers || [1], eff_vars: [] };
  if (s === 'U') return { stratum: 'U', offers: [], eff_vars: [] };
  throw new Error(`Unknown declared_stratum: ${s}`);
}

function encodeDecl(w, decl, idMap, placeholderRoot) {
  const kind = decl.kind;
  if (kind === 'def') {
    w.u8(1);
    w.u32(idMap.get(decl.name));
    w.str(decl.name);
    w.u32(decl.level_params || 0);
    w.u32(decl.eff_params || 0);
    encodeTaint(w, declTaint(decl));
    w.u8(decl.totality === 'Partial' ? 1 : 0);
    w.u8(decl.transparent === false ? 0 : 1);
    w.u32((decl.level_constraints || []).length);
    for (const [p, l] of (decl.level_constraints || [])) {
      w.u32(p);
      encodeLevel(w, l);
    }
    encodeTerm(w, decl.ty, idMap);
    if (placeholderRoot) {
      w.u8(0);
      w.u8(0);
    } else {
      encodeTerm(w, decl.val, idMap);
    }
  } else if (kind === 'thm') {
    w.u8(2);
    w.u32(idMap.get(decl.name));
    w.str(decl.name);
    w.u32(decl.level_params || 0);
    w.u32(decl.eff_params || 0);
    encodeTaint(w, declTaint(decl));
    w.u8(decl.totality === 'Partial' ? 1 : 0);
    w.u32((decl.level_constraints || []).length);
    for (const [p, l] of (decl.level_constraints || [])) {
      w.u32(p);
      encodeLevel(w, l);
    }
    encodeTerm(w, decl.ty, idMap);
    if (placeholderRoot) {
      w.u8(0);
      w.u8(0);
    } else {
      encodeTerm(w, decl.val, idMap);
    }
  } else if (kind === 'ind') {
    w.u8(3);
    w.u32(idMap.get(decl.name));
    w.str(decl.name);
    w.u32(decl.level_params || 0);
    w.u32(decl.eff_params || 0);
    encodeTaint(w, declTaint(decl));
    w.u32(decl.num_params || 0);
    w.u32(decl.mutual_count || 1);
    w.u32(idMap.get(decl.rec_name));
    w.str(decl.rec_name);
    w.u32((decl.level_constraints || []).length);
    for (const [p, l] of (decl.level_constraints || [])) {
      w.u32(p);
      encodeLevel(w, l);
    }
    encodeTerm(w, decl.ty, idMap);
    const ctors = decl.ctors || [];
    w.u32(ctors.length);
    for (const c of ctors) {
      w.u32(idMap.get(c.name));
      w.str(c.name);
      encodeTerm(w, c.ty, idMap);
    }
  } else if (kind === 'offer') {
    w.u8(4);
    w.u32(decl.offer_id || idMap.get(decl.name) || 1);
    w.str(decl.name);
    w.str(decl.summary || '');
    w.u8(decl.has_lean_anchors ? 1 : 0);
  } else if (kind === 'reading') {
    w.u8(5);
    w.u32(decl.reading_id || idMap.get(decl.name) || 1);
    w.str(decl.name);
    w.str(decl.summary || '');
  } else {
    throw new Error(`Cannot encode decl '${decl.name}' of kind '${kind}': ${decl.reject_reason || ''}`);
  }
}

export function topoClosure(byName, rootName) {
  const visited = new Set();
  const order = [];
  const stack = [[rootName, false]];
  while (stack.length > 0) {
    const [name, done] = stack.pop();
    if (done) {
      order.push(byName.get(name));
      continue;
    }
    if (visited.has(name)) continue;
    const item = byName.get(name);
    if (!item) {
      throw new Error(`Missing dependency '${name}' in closure of '${rootName}'`);
    }
    if (item.ok === false || item.kind === 'rejected') {
      const err = new Error(item.reject_reason || `Rejected dependency '${name}'`);
      err.reject_bucket = item.reject_bucket || 'other';
      err.reject_decl = name;
      throw err;
    }
    visited.add(name);
    stack.push([name, true]);
    for (const dep of (item.deps || [])) {
      if (!visited.has(dep)) stack.push([dep, false]);
    }
  }
  return order;
}

export function collectTermConsts(term, out = new Set()) {
  const stack = [term];
  while (stack.length > 0) {
    const node = stack.pop();
    if (!Array.isArray(node)) continue;
    const tag = node[0];
    if (tag === 'const') {
      out.add(node[1]);
    } else if (tag === 'pi' || tag === 'lam' || tag === 'app') {
      stack.push(node[1], node[2]);
    } else if (tag === 'let') {
      stack.push(node[1], node[2], node[3]);
    }
  }
  return out;
}

export function buildOwnerMap(byName) {
  const ownerMap = new Map();
  for (const d of byName.values()) {
    ownerMap.set(d.name, d.name);
    if (d.kind === 'ind') {
      for (const c of (d.ctors || [])) ownerMap.set(c.name, d.name);
      if (d.rec_name) ownerMap.set(d.rec_name, d.name);
    }
  }
  return ownerMap;
}

export function tyClosureSet(byName, ownerMap, rootName) {
  const keep = new Set([rootName]);
  const rootDecl = byName.get(rootName);
  if (!rootDecl) return keep;
  const refs = collectTermConsts(rootDecl.ty);
  if (rootDecl.kind === 'ind') {
    for (const c of (rootDecl.ctors || [])) collectTermConsts(c.ty, refs);
  }
  const queue = [];
  for (const r of refs) {
    const owner = ownerMap.get(r) || r;
    if (byName.has(owner) && !keep.has(owner)) {
      keep.add(owner);
      queue.push(owner);
    }
  }
  while (queue.length > 0) {
    const cur = queue.pop();
    const decl = byName.get(cur);
    if (!decl) continue;
    for (const dep of (decl.deps || [])) {
      const owner = ownerMap.get(dep) || dep;
      if (byName.has(owner) && !keep.has(owner)) {
        keep.add(owner);
        queue.push(owner);
      }
    }
  }
  return keep;
}

export function buildDcertBundle(orderedDecls, rootName, goalMode = false, externalIdMap = null) {
  let idMap = externalIdMap;
  if (!idMap) {
    idMap = new Map();
    let nxt = 1;
    for (const d of orderedDecls) {
      idMap.set(d.name, nxt++);
      if (d.kind === 'ind') {
        for (const c of (d.ctors || [])) idMap.set(c.name, nxt++);
        idMap.set(d.rec_name, nxt++);
      }
    }
  }
  const rootId = idMap.get(rootName);
  if (rootId === undefined) throw new Error(`Root '${rootName}' missing from closure`);
  const w = new ByteWriter();
  w.bytes(DCERT_MAGIC);
  w.u32(DCERT_VERSION);
  w.u32(rootId);
  w.u32(orderedDecls.length);
  for (const d of orderedDecls) {
    encodeDecl(w, d, idMap, goalMode && d.name === rootName);
  }
  return { bytes: w.finishWithSha256(), rootId, idMap };
}

export function buildDcertPairFromIndex(
  byName,
  rootName,
  goalSource = 'lean-exported',
  { opaqueNames = null, ownerMap = null } = {}
) {
  const rawClosure = topoClosure(byName, rootName);
  const closure =
    opaqueNames && opaqueNames.size > 0
      ? rawClosure.map((d) =>
          d.kind === 'def' && d.name !== rootName && opaqueNames.has(d.name)
            ? { ...d, transparent: false }
            : d
        )
      : rawClosure;
  const cert = buildDcertBundle(closure, rootName, false);
  const owners = ownerMap || buildOwnerMap(byName);
  const keep = tyClosureSet(byName, owners, rootName);
  const goalDecls = closure.filter((d) => keep.has(d.name));
  const goal = buildDcertBundle(goalDecls, rootName, true, cert.idMap);
  const rootDecl = byName.get(rootName);
  return {
    certBytes: cert.bytes,
    goalBytes: goal.bytes,
    rootId: cert.rootId,
    closureSize: closure.length,
    goalClosureSize: goalDecls.length,
    declaredStratum: rootDecl?.declared_stratum || 'S1',
    goalSource,
    twins: closure.filter((d) => d.twin_applied).map((d) => ({ name: d.name, twin: d.twin_applied })),
  };
}

function termHasVar(t, target = 0) {
  if (!Array.isArray(t)) return false;
  const tag = t[0];
  if (tag === 'var') return t[1] === target;
  if (tag === 'pi' || tag === 'lam') return termHasVar(t[1], target) || termHasVar(t[2], target + 1);
  if (tag === 'app') return termHasVar(t[1], target) || termHasVar(t[2], target);
  if (tag === 'let') {
    return termHasVar(t[1], target) || termHasVar(t[2], target) || termHasVar(t[3], target + 1);
  }
  return false;
}

function shiftTermVars(t, delta, cutoff = 0) {
  if (!Array.isArray(t) || delta === 0) return t;
  const tag = t[0];
  if (tag === 'var') return t[1] >= cutoff ? ['var', t[1] + delta] : t;
  if (tag === 'pi' || tag === 'lam') {
    return [tag, shiftTermVars(t[1], delta, cutoff), shiftTermVars(t[2], delta, cutoff + 1), ...t.slice(3)];
  }
  if (tag === 'app') {
    return ['app', shiftTermVars(t[1], delta, cutoff), shiftTermVars(t[2], delta, cutoff)];
  }
  if (tag === 'let') {
    return [
      'let',
      shiftTermVars(t[1], delta, cutoff),
      shiftTermVars(t[2], delta, cutoff),
      shiftTermVars(t[3], delta, cutoff + 1),
    ];
  }
  return t;
}

export function chunkLargeStructProjections(byName, chunkSz = 11) {
  const ownerMap = buildOwnerMap(byName);
  const candidates = [];
  for (const d of byName.values()) {
    if (
      d.kind === 'ind' &&
      (d.num_params || 0) === 0 &&
      (d.level_params || 0) === 0 &&
      (d.ctors || []).length === 1
    ) {
      candidates.push(d);
    }
  }
  for (const ind of candidates) {
    const structName = ind.name;
    const fields = [];
    let cur = ind.ctors[0].ty;
    while (Array.isArray(cur) && cur[0] === 'pi') {
      fields.push(cur[1]);
      cur = cur[2];
    }
    const n = fields.length;
    let lawStart = n;
    for (let cand = 0; cand < n; cand++) {
      let ok = true;
      for (let j = cand; j < n; j++) {
        for (let v = 0; v < j - cand; v++) {
          if (termHasVar(fields[j], v)) {
            ok = false;
            break;
          }
        }
        if (!ok) break;
      }
      if (ok) {
        lawStart = cand;
        break;
      }
    }
    if (n - lawStart <= 12) continue;
    if (byName.has(`${structName}._tail_0`)) continue;

    const lawIndices = [];
    for (let s = lawStart; s < n; s += chunkSz) {
      lawIndices.push([s, Math.min(n, s + chunkSz)]);
    }
    const firstChunk = `${structName}._tail_0`;
    const firstChunkAllDeps = new Set([structName]);
    for (const dep of (ind.deps || [])) firstChunkAllDeps.add(dep);

    for (let ci = lawIndices.length - 1; ci >= 0; ci--) {
      const [start, end] = lawIndices[ci];
      const chunkName = `${structName}._tail_${ci}`;
      const nextChunkName = ci + 1 < lawIndices.length ? `${structName}._tail_${ci + 1}` : null;
      const delta = lawStart - start + 1;

      let tyBody = ['var', (n - start) + lawStart + 1];
      for (let j = n - 1; j >= start; j--) {
        tyBody = ['pi', shiftTermVars(fields[j], delta, 0), tyBody];
      }
      tyBody = ['pi', ['var', lawStart], tyBody];
      for (let i = lawStart - 1; i >= 0; i--) {
        tyBody = ['pi', fields[i], tyBody];
      }
      const fullTy = ['pi', ['sort', ['param', 0]], tyBody];

      const localCount = end - start;
      let valBody;
      if (!nextChunkName) {
        valBody = ['var', localCount];
      } else {
        valBody = ['const', nextChunkName, [['param', 0]]];
        valBody = ['app', valBody, ['var', localCount + lawStart + 1]];
        for (let i = 0; i < lawStart; i++) {
          valBody = ['app', valBody, ['var', localCount + (lawStart - i)]];
        }
        valBody = ['app', valBody, ['var', localCount]];
      }
      for (let j = end - 1; j >= start; j--) {
        valBody = ['lam', shiftTermVars(fields[j], delta, 0), valBody];
      }
      valBody = ['lam', ['var', lawStart], valBody];
      for (let i = lawStart - 1; i >= 0; i--) {
        valBody = ['lam', fields[i], valBody];
      }
      const fullVal = ['lam', ['sort', ['param', 0]], valBody];

      const refSet = collectTermConsts(fullTy);
      collectTermConsts(fullVal, refSet);
      const depSet = new Set();
      for (const r of refSet) {
        const ow = ownerMap.get(r) || r;
        if (ow !== chunkName) depSet.add(ow);
      }
      if (nextChunkName) depSet.add(nextChunkName);
      for (const dep of depSet) firstChunkAllDeps.add(dep);

      byName.set(chunkName, {
        name: chunkName,
        kind: 'def',
        module: ind.module || 'Becoming',
        is_target: false,
        declared_stratum: 'S1',
        provenance_grades: [],
        axioms: [],
        twin_applied: null,
        ok: true,
        reject_reason: null,
        reject_bucket: null,
        level_params: 1,
        eff_params: 0,
        transparent: true,
        totality: 'Total',
        deps: [...depSet],
        ty: fullTy,
        val: fullVal,
      });
      ownerMap.set(chunkName, chunkName);
    }

    const prefix = `${structName}.`;
    const recName = ind.rec_name || `${structName}.rec`;
    const lawDropBuilt = new Set();
    const ensureLawDrop = (targetCi, ci) => {
      if (ci >= targetCi) return null;
      const dropName = `${structName}._law_drop_${targetCi}_${ci}`;
      if (lawDropBuilt.has(dropName)) return dropName;
      lawDropBuilt.add(dropName);
      const [cStart, cEnd] = lawIndices[ci];
      const cCount = cEnd - cStart;
      const [tStart] = lawIndices[targetCi];
      const nextDrop = ci + 1 < targetCi ? ensureLawDrop(targetCi, ci + 1) : null;

      let kTy = ['var', (n - tStart) + lawStart];
      for (let j = n - 1; j >= tStart; j--) {
        kTy = ['pi', shiftTermVars(fields[j], lawStart - tStart, 0), kTy];
      }

      let tyBody = ['var', (n - cStart) + 1 + lawStart];
      for (let j = n - 1; j >= cStart; j--) {
        tyBody = ['pi', shiftTermVars(fields[j], lawStart - cStart + 1, 0), tyBody];
      }
      tyBody = ['pi', kTy, tyBody];
      for (let i = lawStart - 1; i >= 0; i--) {
        tyBody = ['pi', fields[i], tyBody];
      }
      const fullTy = ['pi', ['sort', ['param', 0]], tyBody];

      let valBody;
      if (!nextDrop) {
        valBody = ['var', cCount];
      } else {
        valBody = ['const', nextDrop, [['param', 0]]];
        valBody = ['app', valBody, ['var', cCount + 1 + lawStart]];
        for (let i = 0; i < lawStart; i++) {
          valBody = ['app', valBody, ['var', cCount + (lawStart - i)]];
        }
        valBody = ['app', valBody, ['var', cCount]];
      }
      for (let j = cEnd - 1; j >= cStart; j--) {
        valBody = ['lam', shiftTermVars(fields[j], lawStart - cStart + 1, 0), valBody];
      }
      valBody = ['lam', kTy, valBody];
      for (let i = lawStart - 1; i >= 0; i--) {
        valBody = ['lam', fields[i], valBody];
      }
      const fullVal = ['lam', ['sort', ['param', 0]], valBody];

      const refSet = collectTermConsts(fullTy);
      collectTermConsts(fullVal, refSet);
      const depSet = new Set();
      for (const r of refSet) {
        const ow = ownerMap.get(r) || r;
        if (ow !== dropName) depSet.add(ow);
      }
      if (nextDrop) depSet.add(nextDrop);

      byName.set(dropName, {
        name: dropName,
        kind: 'def',
        module: ind.module || 'Becoming',
        is_target: false,
        declared_stratum: 'S1',
        provenance_grades: [],
        axioms: [],
        twin_applied: null,
        ok: true,
        reject_reason: null,
        reject_bucket: null,
        level_params: 1,
        eff_params: 0,
        transparent: true,
        totality: 'Total',
        deps: [...depSet],
        ty: fullTy,
        val: fullVal,
      });
      ownerMap.set(dropName, dropName);
      return dropName;
    };

    for (const [dname, d] of byName.entries()) {
      if (d.kind !== 'def' || !dname.startsWith(prefix)) continue;
      if (firstChunkAllDeps.has(dname) || /\._(tail|law_drop)_\d+/.test(dname)) continue;
      if (!Array.isArray(d.val) || d.val[0] !== 'lam') continue;
      const app3 = d.val[2];
      if (!Array.isArray(app3) || app3[0] !== 'app') continue;
      const app2 = app3[1];
      if (!Array.isArray(app2) || app2[0] !== 'app') continue;
      const app1 = app2[1];
      if (!Array.isArray(app1) || app1[0] !== 'app') continue;
      const recC = app1[1];
      if (
        !Array.isArray(recC) ||
        recC[0] !== 'const' ||
        recC[1] !== recName ||
        !Array.isArray(recC[2]) ||
        recC[2].length !== 1
      ) {
        continue;
      }
      const motive = app1[2];
      if (!Array.isArray(motive) || motive[0] !== 'lam') continue;
      let m = app2[2];
      let cnt = 0;
      while (Array.isArray(m) && m[0] === 'lam') {
        m = m[2];
        cnt += 1;
      }
      if (cnt !== n || !Array.isArray(m) || m[0] !== 'var') continue;
      const idx = n - 1 - m[1];
      if (idx < 0 || idx >= n) continue;

      const motiveLvl = recC[2][0];
      const retAtLawStart = shiftTermVars(fields[idx], lawStart - idx, 0);
      let newMinor;
      const extraDeps = new Set();
      if (idx < lawStart) {
        newMinor = ['const', firstChunk, [motiveLvl]];
        newMinor = ['app', newMinor, retAtLawStart];
        for (let i = 0; i < lawStart; i++) {
          newMinor = ['app', newMinor, ['var', lawStart - 1 - i]];
        }
        newMinor = ['app', newMinor, ['var', lawStart - 1 - idx]];
        extraDeps.add(firstChunk);
      } else {
        const targetCi = lawIndices.findIndex(([s, e]) => idx >= s && idx < e);
        const [tStart, tEnd] = lawIndices[targetCi];
        const tCount = tEnd - tStart;
        const nextTail = targetCi + 1 < lawIndices.length ? `${structName}._tail_${targetCi + 1}` : null;
        let kTerm;
        if (!nextTail) {
          kTerm = ['var', tEnd - 1 - idx];
        } else {
          kTerm = ['const', nextTail, [motiveLvl]];
          kTerm = ['app', kTerm, shiftTermVars(retAtLawStart, tCount, 0)];
          for (let i = 0; i < lawStart; i++) {
            kTerm = ['app', kTerm, ['var', tCount + lawStart - 1 - i]];
          }
          kTerm = ['app', kTerm, ['var', tEnd - 1 - idx]];
          extraDeps.add(nextTail);
        }
        for (let j = tEnd - 1; j >= tStart; j--) {
          kTerm = ['lam', shiftTermVars(fields[j], lawStart - tStart, 0), kTerm];
        }
        const dropName = ensureLawDrop(targetCi, 0);
        if (!dropName) {
          newMinor = kTerm;
        } else {
          newMinor = ['const', dropName, [motiveLvl]];
          newMinor = ['app', newMinor, retAtLawStart];
          for (let i = 0; i < lawStart; i++) {
            newMinor = ['app', newMinor, ['var', lawStart - 1 - i]];
          }
          newMinor = ['app', newMinor, kTerm];
          extraDeps.add(dropName);
        }
      }
      for (let i = lawStart - 1; i >= 0; i--) {
        newMinor = ['lam', fields[i], newMinor];
      }
      const newVal = ['lam', d.val[1], ['app', ['app', ['app', recC, motive], newMinor], app3[2]]];
      const refs = collectTermConsts(d.ty);
      collectTermConsts(newVal, refs);
      const newDeps = new Set();
      for (const r of refs) {
        const ow = ownerMap.get(r) || r;
        if (ow !== dname) newDeps.add(ow);
      }
      for (const ed of extraDeps) newDeps.add(ed);
      byName.set(dname, { ...d, val: newVal, deps: [...newDeps] });
    }
  }
}

export function buildDcertPair(dumpJson, rootName, opts = {}) {
  const byName = new Map();
  for (const d of (dumpJson.decls || [])) byName.set(d.name, d);
  chunkLargeStructProjections(byName);
  return buildDcertPairFromIndex(byName, rootName, dumpJson.goal_source || 'lean-exported', opts);
}

const PRIMITIVE_OPACITY_PREFIX_RE =
  /^(Eq|HEq|Nat|Bool|Option|List|Prod|PProd|PLift|PULift|And|Or|Exists|Subtype|Fin|BitVec|Char|String|UInt|Int|Sum|Sigma|PSigma|Decidable|WellFounded|Acc|id|Function)\b/;
const HELPER_OPACITY_TOKEN_RE =
  /(^|\.)(brecOn|below|ibelow|casesOn|recOn|binductionOn|noConfusion|ctorIdx|ctorElim|_f|match_\d+)(\.|$)/;
const SOFT_HELPER_OPACITY_RE = /(^|\.)(_f|_sunfold|match_\d+)(\.|$)/;

function collectOpacityCandidates(byName, closure, ownerMap, rootName) {
  const owners = ownerMap || buildOwnerMap(byName);
  const oneCtorInds = new Set();
  const indCtorRefDefs = new Set();
  for (const d of closure) {
    if (d.kind === 'ind') {
      if ((d.ctors || []).length === 1) oneCtorInds.add(d.name);
      for (const c of (d.ctors || [])) {
        for (const r of collectTermConsts(c.ty)) {
          const ow = owners.get(r) || r;
          indCtorRefDefs.add(ow);
        }
      }
    }
  }
  const structFieldTypeDeps = new Set();
  const structProjDefs = new Set();
  for (const d of closure) {
    if (d.kind !== 'def') continue;
    const isSynthProj = /\._proj_\d+$/.test(d.name);
    const dot = d.name.lastIndexOf('.');
    const parent = dot >= 0 ? d.name.slice(0, dot) : '';
    const isStructProj =
      !isSynthProj &&
      parent &&
      oneCtorInds.has(parent) &&
      (d.deps || []).includes(parent);
    if (isStructProj) structProjDefs.add(d.name);
    if (isSynthProj || isStructProj) {
      const structPrefix = `${parent}.`;
      for (const r of collectTermConsts(d.ty)) {
        const ow = owners.get(r) || r;
        if (parent && ow.startsWith(structPrefix)) structFieldTypeDeps.add(ow);
      }
    }
  }
  const allCands = [];
  const indCands = [];
  const nonProjIndCands = [];
  const softHelperCands = [];
  for (const d of closure) {
    if (d.kind !== 'def' || d.name === rootName || d.transparent === false) continue;
    if (d.module === 'Init' || (d.module && d.module.startsWith('Init.'))) continue;
    if (structFieldTypeDeps.has(d.name)) continue;
    if (/\._(proj|tail|law_drop)_\d+/.test(d.name)) continue;
    if (PRIMITIVE_OPACITY_PREFIX_RE.test(d.name)) continue;
    if (HELPER_OPACITY_TOKEN_RE.test(d.name)) {
      if (SOFT_HELPER_OPACITY_RE.test(d.name)) softHelperCands.push(d.name);
      continue;
    }
    allCands.push(d.name);
    if (indCtorRefDefs.has(d.name)) {
      indCands.push(d.name);
      if (!structProjDefs.has(d.name)) nonProjIndCands.push(d.name);
    }
  }
  return { closure, allCands, indCands, nonProjIndCands, softHelperCands };
}

export async function verifyTargetWithOpacityFallback(
  verifier,
  byName,
  rootName,
  {
    goalSource = 'lean-exported',
    declaredStratum = null,
    budget = {},
    exportLean = false,
    ownerMap = null,
    opaqueHints = null,
  } = {}
) {
  const owners = ownerMap || buildOwnerMap(byName);
  const rootDecl = byName.get(rootName);
  const stratum = declaredStratum ?? (rootDecl?.declared_stratum || 'S1');
  const hasExplicitBudget =
    budget &&
    (budget.max_steps !== undefined ||
      budget.max_level_branches !== undefined ||
      budget.max_traversals !== undefined ||
      budget.max_depth !== undefined ||
      budget.max_alloc_bytes !== undefined);

  const tryOpaque = async (opaqueSet, useBudget = budget) => {
    const pair = buildDcertPairFromIndex(byName, rootName, goalSource, {
      opaqueNames: opaqueSet,
      ownerMap: owners,
    });
    const res = await verifier.verifyDcert(pair.certBytes, pair.goalBytes, {
      declaredStratum: stratum,
      budget: useBudget,
      exportLean,
    });
    return { pair, res, opaqueSet };
  };

  const recordWin = (att) => {
    if (opaqueHints && att.opaqueSet) {
      for (const n of att.opaqueSet) opaqueHints.add(n);
    }
    att.res.opaque_defs_count = att.opaqueSet ? att.opaqueSet.size : 0;
    return { pair: att.pair, res: att.res };
  };

  let seededSafe = null;
  if (opaqueHints && opaqueHints.size > 0) {
    const rawClosure = topoClosure(byName, rootName);
    const hintList = rawClosure
      .filter((d) => d.kind === 'def' && d.name !== rootName && opaqueHints.has(d.name))
      .map((d) => d.name);
    if (hintList.length > 0) {
      const hintAtt = await tryOpaque(new Set(hintList));
      if (hintAtt.res.ok) return recordWin(hintAtt);
      if (hintAtt.res.code === 'E-LIMIT:MEMORY_BUDGET') {
        seededSafe = new Set(hintList);
      }
    }
  }

  const fastPair = buildDcertPairFromIndex(byName, rootName, goalSource, { ownerMap: owners });
  const fastRes = await verifier.verifyDcert(fastPair.certBytes, fastPair.goalBytes, {
    declaredStratum: stratum,
    budget,
    exportLean,
  });
  if (fastRes.ok || fastRes.code !== 'E-LIMIT:MEMORY_BUDGET') {
    return { pair: fastPair, res: fastRes };
  }

  const rawClosure = topoClosure(byName, rootName);
  const { allCands, indCands, nonProjIndCands, softHelperCands } = collectOpacityCandidates(
    byName,
    rawClosure,
    owners,
    rootName
  );
  if (allCands.length === 0 && softHelperCands.length === 0) {
    return { pair: fastPair, res: fastRes };
  }

  const probeBudget = hasExplicitBudget ? budget : (verifier.info?.ceilings || budget);

  const purgePoisonedSafe = async (safeSet) => {
    if (safeSet.size === 0) return null;
    const baseAtt = await tryOpaque(safeSet, probeBudget);
    if (baseAtt.res.ok) return baseAtt;
    if (baseAtt.res.code !== 'E-KERNEL-TYPE-MISMATCH') return null;
    const items = Array.from(safeSet);
    safeSet.clear();
    const keepSafe = async (slice) => {
      if (slice.length === 0) return null;
      const cand = new Set(safeSet);
      for (const x of slice) cand.add(x);
      const att = await tryOpaque(cand, probeBudget);
      if (att.res.ok) return att;
      if (att.res.code !== 'E-KERNEL-TYPE-MISMATCH') {
        for (const x of slice) safeSet.add(x);
        return null;
      }
      if (slice.length === 1) return null;
      const mid = slice.length >> 1;
      const lw = await keepSafe(slice.slice(0, mid));
      if (lw) return lw;
      return await keepSafe(slice.slice(mid));
    };
    return await keepSafe(items);
  };

  const filterSafe = async (list, baseSafe, cap = 24) => {
    let probes = 0;
    const run = async (slice) => {
      if (slice.length === 0 || probes >= cap) return null;
      const cand = new Set(baseSafe);
      for (const x of slice) cand.add(x);
      probes += 1;
      const att = await tryOpaque(cand, probeBudget);
      if (att.res.ok) return att;
      if (att.res.code !== 'E-KERNEL-TYPE-MISMATCH') {
        for (const x of slice) baseSafe.add(x);
        return null;
      }
      if (baseSafe.size > 0) {
        const purgedWin = await purgePoisonedSafe(baseSafe);
        if (purgedWin) return purgedWin;
        // Re-test slice with purged baseSafe if baseSafe shrank
        const cand2 = new Set(baseSafe);
        for (const x of slice) cand2.add(x);
        if (cand2.size < cand.size) {
          probes += 1;
          const att2 = await tryOpaque(cand2, probeBudget);
          if (att2.res.ok) return att2;
          if (att2.res.code !== 'E-KERNEL-TYPE-MISMATCH') {
            for (const x of slice) baseSafe.add(x);
            return null;
          }
        }
      }
      if (slice.length === 1) return null;
      const mid = slice.length >> 1;
      const leftWin = await run(slice.slice(0, mid));
      if (leftWin) return leftWin;
      return await run(slice.slice(mid));
    };
    return await run(list);
  };

  const nonProjSet = new Set(nonProjIndCands);
  const indSet = new Set(indCands);
  const projIndCands = indCands.filter((x) => !nonProjSet.has(x));
  const restCands = allCands.filter((x) => !indSet.has(x));
  const stages = [
    [nonProjIndCands, Math.min(48, Math.max(24, nonProjIndCands.length * 2))],
    [projIndCands, Math.min(64, Math.max(32, projIndCands.length * 2))],
    [restCands, Math.min(96, Math.max(48, restCands.length * 2))],
    [softHelperCands, Math.min(48, Math.max(24, softHelperCands.length * 2))],
  ];
  const safe = seededSafe || new Set();
  for (const [list, cap] of stages) {
    const todo = list.filter((x) => !safe.has(x));
    if (todo.length === 0) continue;
    const win = await filterSafe(todo, safe, cap);
    if (win) return recordWin(win);
  }
  return { pair: fastPair, res: fastRes };
}

function resolveCommonDirKernelWasm() {
  try {
    const raw = execFileSync('git', ['-C', REPO_ROOT, 'rev-parse', '--git-common-dir'], {
      encoding: 'utf8',
      stdio: ['ignore', 'pipe', 'ignore'],
    }).trim();
    if (!raw) return null;
    const gitCommon = path.isAbsolute(raw) ? raw : path.resolve(REPO_ROOT, raw);
    const mainRoot = path.dirname(gitCommon);
    const candidates = [
      path.join(mainRoot, 'daoli-wasm', 'target', 'wasm32-unknown-unknown', 'release', 'daoli_kernel_wasm.wasm'),
      path.join(mainRoot, 'daoli-wasm', 'web', 'dist', 'daoli_kernel_wasm.wasm'),
    ];
    for (const c of candidates) {
      if (existsSync(c)) return c;
    }
  } catch {
    return null;
  }
  return null;
}

export class KernelVerifier {
  constructor(host, info) {
    this.host = host;
    this.info = info;
  }

  static async create() {
    const baseLoader = await createNodeModuleLoader();
    const loadModule = async (req) => {
      try {
        return await baseLoader(req);
      } catch (err) {
        if (!req.wasm_path && (req.module === 'kernel' || req.module === 'daoli_kernel_wasm')) {
          const fallback = resolveCommonDirKernelWasm();
          if (fallback) {
            return await baseLoader({ ...req, wasm_path: fallback });
          }
        }
        throw err;
      }
    };
    const host = createDaoliHost({ loadModule });
    const resp = await host.handleRequest({ action: 'invoke', module: 'kernel', op: 4 });
    if (!resp.ok) throw new Error(`daoli-kernel op 4 failed: ${JSON.stringify(resp)}`);
    const info = JSON.parse(utf8Decoder.decode(decodeBase64(resp.result_b64)));
    return new KernelVerifier(host, info);
  }

  clampBudget(budget = {}) {
    const c = this.info.ceilings;
    const clamp = (val, ceil, def) => {
      if (val === undefined || val === null) return def;
      const n = Number(val) >>> 0;
      return n === 0 ? def : Math.min(n, ceil);
    };
    return {
      maxSteps: clamp(budget.max_steps, c.max_steps, c.max_steps),
      maxBranches: clamp(budget.max_level_branches, c.max_level_branches, c.max_level_branches),
      maxTraversals: clamp(budget.max_traversals, c.max_traversals, c.max_traversals),
      maxDepth: clamp(budget.max_depth, c.max_depth, c.max_depth),
      maxAllocBytes: clamp(budget.max_alloc_bytes, c.max_alloc_bytes, c.max_alloc_bytes),
    };
  }

  fastBudget() {
    const c = this.info.ceilings;
    return {
      maxSteps: Math.min(5_000_000, c.max_steps),
      maxBranches: Math.min(1_048_576, c.max_level_branches),
      maxTraversals: Math.min(25_000_000, c.max_traversals),
      maxDepth: c.max_depth,
      maxAllocBytes: Math.min(134_217_728, c.max_alloc_bytes),
    };
  }

  async invokeOp5(certBytes, goalBytes, b) {
    const frame = Buffer.allocUnsafe(20 + 4 + certBytes.length + 4 + goalBytes.length);
    let off = 0;
    frame.writeUInt32LE(b.maxSteps, off); off += 4;
    frame.writeUInt32LE(b.maxBranches, off); off += 4;
    frame.writeUInt32LE(b.maxTraversals, off); off += 4;
    frame.writeUInt32LE(b.maxDepth, off); off += 4;
    frame.writeUInt32LE(b.maxAllocBytes, off); off += 4;
    frame.writeUInt32LE(certBytes.length, off); off += 4;
    Buffer.from(certBytes).copy(frame, off); off += certBytes.length;
    frame.writeUInt32LE(goalBytes.length, off); off += 4;
    Buffer.from(goalBytes).copy(frame, off);

    const resp = await this.host.handleRequest({
      action: 'invoke',
      module: 'kernel',
      op: 5,
      data: encodeBase64(frame),
    });
    if (!resp.ok) {
      return {
        ok: false,
        code: resp.error?.code || 'E-WASM-EMPTY',
        detail: resp.error?.message || 'WASM invocation failed',
      };
    }
    return JSON.parse(utf8Decoder.decode(decodeBase64(resp.result_b64)));
  }

  async verifyDcert(certBytes, goalBytes, { declaredStratum = 'S1', budget = {}, exportLean = false } = {}) {
    const hasExplicitBudget =
      budget &&
      (budget.max_steps !== undefined ||
        budget.max_level_branches !== undefined ||
        budget.max_traversals !== undefined ||
        budget.max_depth !== undefined ||
        budget.max_alloc_bytes !== undefined);

    let b = hasExplicitBudget ? this.clampBudget(budget) : this.fastBudget();
    let parsed = await this.invokeOp5(certBytes, goalBytes, b);
    let escalated = false;

    if (
      !parsed.ok &&
      !hasExplicitBudget &&
      typeof parsed.code === 'string' &&
      parsed.code.startsWith('E-LIMIT:') &&
      parsed.code !== 'E-LIMIT:DEPTH'
    ) {
      b = this.clampBudget({});
      parsed = await this.invokeOp5(certBytes, goalBytes, b);
      escalated = true;
    }

    if (!parsed.ok) {
      if (escalated) parsed.budget_escalated = true;
      return parsed;
    }
    if (escalated) parsed.budget_escalated = true;

    if (declaredStratum && !stratumLe(parsed.stratum, declaredStratum)) {
      return {
        ok: false,
        code: 'E-FW2-TAINT-DROP',
        detail: `Kernel stratum ${parsed.stratum} exceeds declared stratum ${declaredStratum}`,
        kernel_stratum: parsed.stratum,
        declared_stratum: declaredStratum,
      };
    }

    if (exportLean) {
      const exp = await this.exportLean4(certBytes, b);
      if (!exp.ok) return exp;
      parsed.lean4 = exp.lean4;
      parsed.export_sha256 = exp.sha256;
    }
    return parsed;
  }

  async exportLean4(certBytes, clampedBudget = null) {
    const b = clampedBudget || this.clampBudget({});
    const frame = Buffer.allocUnsafe(20 + 4 + certBytes.length);
    let off = 0;
    frame.writeUInt32LE(b.maxSteps, off); off += 4;
    frame.writeUInt32LE(b.maxBranches, off); off += 4;
    frame.writeUInt32LE(b.maxTraversals, off); off += 4;
    frame.writeUInt32LE(b.maxDepth, off); off += 4;
    frame.writeUInt32LE(b.maxAllocBytes, off); off += 4;
    frame.writeUInt32LE(certBytes.length, off); off += 4;
    Buffer.from(certBytes).copy(frame, off);

    const resp = await this.host.handleRequest({
      action: 'invoke',
      module: 'kernel',
      op: 6,
      data: encodeBase64(frame),
    });
    if (!resp.ok) {
      return {
        ok: false,
        code: resp.error?.code || 'E-WASM-EMPTY',
        detail: resp.error?.message || 'WASM op 6 failed',
      };
    }
    return JSON.parse(utf8Decoder.decode(decodeBase64(resp.result_b64)));
  }
}

export function classifyKernelFailure(code, detail = '') {
  const s = `${code}:${detail}`;
  if (s.includes('LimitDepth') || s.includes('E-LIMIT:DEPTH')) return 'nat_depth';
  if (s.includes('E-LIMIT:')) return 'budget';
  if (s.includes('TypeMismatch')) return 'other';
  return 'other';
}

function parseCliArgs(argv) {
  const opts = {
    dumpPath: null,
    target: null,
    allTargets: false,
    outCert: null,
    outGoal: null,
    outLean: null,
    verifyDcert: null,
    verifyGoal: null,
    exportLean: false,
    declaredStratum: 'S1',
    server: false,
    budget: {},
  };
  for (let i = 0; i < argv.length; i += 1) {
    const a = argv[i];
    if (a === '--dump') opts.dumpPath = argv[++i];
    else if (a === '--target') opts.target = argv[++i];
    else if (a === '--all-targets') opts.allTargets = true;
    else if (a === '--out-cert') opts.outCert = argv[++i];
    else if (a === '--out-goal') opts.outGoal = argv[++i];
    else if (a === '--out-lean') { opts.outLean = argv[++i]; opts.exportLean = true; }
    else if (a === '--export-lean') opts.exportLean = true;
    else if (a === '--declared-stratum') opts.declaredStratum = argv[++i];
    else if (a === '--server') opts.server = true;
    else if (a === '--max-steps') opts.budget.max_steps = Number(argv[++i]);
    else if (a === '--max-branches') opts.budget.max_level_branches = Number(argv[++i]);
    else if (a === '--max-traversals') opts.budget.max_traversals = Number(argv[++i]);
    else if (a === '--max-depth') opts.budget.max_depth = Number(argv[++i]);
    else if (a === '--max-alloc') opts.budget.max_alloc_bytes = Number(argv[++i]);
    else if (a === '--verify-dcert') {
      opts.verifyDcert = argv[++i];
      opts.verifyGoal = argv[++i];
    }
  }
  return opts;
}

async function runCli(argv) {
  const opts = parseCliArgs(argv);
  const verifier = await KernelVerifier.create();

  if (opts.server) {
    let buf = Buffer.alloc(0);
    let q = Promise.resolve();
    let cachedByName = null;
    let cachedOwnerMap = null;
    let cachedOpaqueHints = new Set();
    let cachedGoalSource = 'lean-exported';
    const handleLine = (line) => {
      const s = line.toString('utf8').trim();
      if (!s) return;
      q = q.then(async () => {
        let out;
        try {
          const req = JSON.parse(s);
          if (req.action === 'info') {
            out = { ok: true, info: verifier.info };
          } else if (req.action === 'set_dump') {
            const dump = req.dump || {};
            cachedByName = new Map();
            for (const d of (dump.decls || [])) cachedByName.set(d.name, d);
            chunkLargeStructProjections(cachedByName);
            cachedOwnerMap = buildOwnerMap(cachedByName);
            cachedOpaqueHints = new Set();
            cachedGoalSource = dump.goal_source || 'lean-exported';
            out = { ok: true, count: cachedByName.size };
          } else if (req.action === 'verify_target') {
            if (!cachedByName) throw new Error('set_dump must precede verify_target');
            const { pair, res } = await verifyTargetWithOpacityFallback(verifier, cachedByName, req.target, {
              goalSource: cachedGoalSource,
              declaredStratum: req.declared_stratum,
              budget: req.budget || {},
              exportLean: Boolean(req.export_lean),
              ownerMap: cachedOwnerMap,
              opaqueHints: cachedOpaqueHints,
            });
            out = {
              ...res,
              target: req.target,
              goal_source: pair.goalSource,
              closure_size: pair.closureSize,
              cert_len: pair.certBytes.length,
              goal_len: pair.goalBytes.length,
              twins: pair.twins,
            };
          } else if (req.action === 'verify_dcert') {
            const certBytes = decodeBase64(req.cert_b64);
            const goalBytes = decodeBase64(req.goal_b64);
            out = await verifier.verifyDcert(certBytes, goalBytes, {
              declaredStratum: req.declared_stratum || 'S1',
              budget: req.budget || {},
              exportLean: Boolean(req.export_lean),
            });
          } else if (req.action === 'verify_dump_target') {
            const dump = req.dump || {};
            const byName = new Map();
            for (const d of (dump.decls || [])) byName.set(d.name, d);
            chunkLargeStructProjections(byName);
            const { pair, res } = await verifyTargetWithOpacityFallback(verifier, byName, req.target, {
              goalSource: dump.goal_source || 'lean-exported',
              declaredStratum: req.declared_stratum,
              budget: req.budget || {},
              exportLean: Boolean(req.export_lean),
            });
            out = {
              ...res,
              target: req.target,
              goal_source: pair.goalSource,
              closure_size: pair.closureSize,
              cert_len: pair.certBytes.length,
              goal_len: pair.goalBytes.length,
              twins: pair.twins,
            };
          } else {
            out = { ok: false, code: 'E-HOST-REQUEST', detail: `Unknown action ${req.action}` };
          }
        } catch (err) {
          out = {
            ok: false,
            code: err.code || 'E-ENCODE-ERROR',
            detail: String(err?.message ?? err),
            reject_bucket: err.reject_bucket || null,
          };
        }
        process.stdout.write(`${JSON.stringify(out)}\n`);
      });
    };
    await new Promise((resolve, reject) => {
      process.stdin.on('data', (chunk) => {
        buf = buf.length ? Buffer.concat([buf, chunk]) : chunk;
        let idx;
        while ((idx = buf.indexOf(0x0a)) !== -1) {
          const line = buf.subarray(0, idx);
          buf = buf.subarray(idx + 1);
          handleLine(line);
        }
      });
      process.stdin.on('end', () => {
        if (buf.length) handleLine(buf);
        q.then(resolve, reject);
      });
      process.stdin.on('error', reject);
    });
    return;
  }

  if (opts.verifyDcert) {
    const certBytes = new Uint8Array(readFileSync(opts.verifyDcert));
    const goalBytes = new Uint8Array(readFileSync(opts.verifyGoal));
    const res = await verifier.verifyDcert(certBytes, goalBytes, {
      declaredStratum: opts.declaredStratum,
      budget: opts.budget,
      exportLean: opts.exportLean,
    });
    if (res.ok && opts.outLean && res.lean4) {
      writeFileSync(opts.outLean, res.lean4, 'utf8');
    }
    process.stdout.write(`${JSON.stringify(res)}\n`);
    if (!res.ok) process.exitCode = 1;
    return;
  }

  if (!opts.dumpPath) {
    throw new Error('Specify --dump <file>, --verify-dcert <cert> <goal>, or --server');
  }
  const dumpJson = JSON.parse(readFileSync(opts.dumpPath, 'utf8'));
  const targets = opts.allTargets
    ? (dumpJson.targets || [])
    : [opts.target || (dumpJson.targets && dumpJson.targets[0])];
  if (!targets.length || !targets[0]) throw new Error('No target specified or found in dump');

  const byName = new Map();
  for (const d of (dumpJson.decls || [])) byName.set(d.name, d);
  chunkLargeStructProjections(byName);
  const ownerMap = buildOwnerMap(byName);
  const opaqueHints = new Set();
  const goalSource = dumpJson.goal_source || 'lean-exported';
  const results = [];
  for (const t of targets) {
    try {
      const { pair, res } = await verifyTargetWithOpacityFallback(verifier, byName, t, {
        goalSource,
        declaredStratum: opts.declaredStratum || null,
        budget: opts.budget,
        exportLean: opts.exportLean,
        ownerMap,
        opaqueHints,
      });
      if (opts.outCert && targets.length === 1) writeFileSync(opts.outCert, pair.certBytes);
      if (opts.outGoal && targets.length === 1) writeFileSync(opts.outGoal, pair.goalBytes);
      if (res.ok && opts.outLean && targets.length === 1 && res.lean4) {
        writeFileSync(opts.outLean, res.lean4, 'utf8');
      }
      results.push({
        target: t,
        goal_source: pair.goalSource,
        closure_size: pair.closureSize,
        cert_len: pair.certBytes.length,
        goal_len: pair.goalBytes.length,
        twins: pair.twins,
        ...res,
      });
    } catch (err) {
      results.push({
        target: t,
        ok: false,
        code: 'E-ENCODE-REJECTED',
        detail: String(err?.message ?? err),
        reject_bucket: err.reject_bucket || 'other',
      });
    }
  }
  const output = targets.length === 1 ? results[0] : { ok: results.every((r) => r.ok), results };
  process.stdout.write(`${JSON.stringify(output)}\n`);
  if (targets.length === 1 && !results[0].ok) process.exitCode = 1;
}

const invokedPath = process.argv[1] ? pathToFileURL(path.resolve(process.argv[1])).href : '';
if (import.meta.url === invokedPath) {
  runCli(process.argv.slice(2)).catch((err) => {
    process.stderr.write(`${err?.message ?? String(err)}\n`);
    process.exitCode = 1;
  });
}
