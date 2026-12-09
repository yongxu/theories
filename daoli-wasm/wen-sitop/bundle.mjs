import { readFileSync } from 'node:fs';

const files = [
  'json_io',
  'op_model',
  'op_syntax',
  'op_norm',
  'op_abduce',
  'op_eval',
  'op_compare',
  'main',
];

export function bundle() {
  return files
    .map((name) => readFileSync(new URL(`./${name}.wen`, import.meta.url), 'utf8'))
    .join('\n');
}
