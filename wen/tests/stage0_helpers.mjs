import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
export function load(name){const bytes=readFileSync(new URL(`../target/wasm32-unknown-unknown/release/${name}.wasm`,import.meta.url));assert.ok(WebAssembly.validate(bytes));const mod=new WebAssembly.Module(bytes);assert.deepEqual(WebAssembly.Module.imports(mod),[]);const e=new WebAssembly.Instance(mod).exports;assert.equal(e.daoli_invoke(1,e.memory.buffer.byteLength-1,2),0n);return {bytes,e,call(op,input=''){e.daoli_reset();const b=typeof input==='string'?new TextEncoder().encode(input):input;const p=e.daoli_alloc(b.length)>>>0;new Uint8Array(e.memory.buffer,p,b.length).set(b);const r=BigInt.asUintN(64,e.daoli_invoke(op,p,b.length));return new Uint8Array(e.memory.buffer,Number(r>>32n),Number(r&0xffffffffn)).slice();}}}
export const compiler=()=>load('daoli_stage0_wasm');
export function compile(c,source,profile=1){const b=c.call(profile,source);if(b[0]!==0)throw new Error(new TextDecoder().decode(b));try {return {bytes:b,e:new WebAssembly.Instance(new WebAssembly.Module(b)).exports};}catch(e){throw new Error(e.message+' source: '+source.slice(0,250));}}

export function checkCapturedBinder(stage0) {
  const source = readFileSync(new URL('./fixtures/captured_binder.json', import.meta.url), 'utf8');
  const audit = JSON.parse(new TextDecoder().decode(stage0.call(3, source)));
  const expected = {stratum: 'S2', offers: [17], eff_vars: [2]};
  const main = audit.functions.find(f => f.name === 'main');
  assert.deepEqual(main.anf_eff, expected);
  assert.deepEqual(main.nodes.find(n => n.op.startsWith('Closure(')).anf_eff, expected);
  assert.deepEqual(audit.functions.find(f => f.captures === 1).anf_eff, expected);
}
