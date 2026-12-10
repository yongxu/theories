import { readFileSync } from 'node:fs';

const files = [
  'sha256',
  'taint',
  'level',
  'term',
  'dcert',
  'env',
  'check',
  'lean_export',
  'main',
];

export function bundle() {
  return files
    .map((name) => readFileSync(new URL(`./${name}.wen`, import.meta.url), 'utf8'))
    .join('\n');
}
