// Stage 0 accepts one executable text module. Keep name resolution inside 文.
import {readFileSync} from 'node:fs';

const files = ['syntax', 'lexer', 'parser', 'taint_anf', 'runtime', 'wasm_emit', 'main'];

export function bundle() {
  return files.map(name => readFileSync(new URL(`./${name}.wen`, import.meta.url), 'utf8')).join('\n');
}
