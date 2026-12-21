#!/usr/bin/env node
// 0 = supported on the supplied rows with visible conditions and no dropped IDs.
// 1 = revisit the claim or its binding. 2 = input or file error. No action is authorized.
import {linkSync, mkdtempSync, readFileSync, rmSync, writeFileSync} from 'node:fs';
import {dirname, join, resolve} from 'node:path';
import {parseArgs} from 'node:util';
import {prepareUse} from '../web/use_review.mjs';

const usage = '用法为 --review 清单.json --evidence 单句.json [--out 新文件.json]，每项只写一次。';
const read = path => new TextDecoder('utf-8', {fatal: true}).decode(readFileSync(path));

function publish(path, text) {
  // Publish a complete claim only. An existing destination, including an input file, wins.
  const dest = resolve(path);
  const dir = mkdtempSync(join(dirname(dest), '.wen-review-'));
  try {
    const stage = join(dir, 'claim.json');
    writeFileSync(stage, text);
    linkSync(stage, dest);
  } finally {
    rmSync(dir, {recursive: true, force: true});
  }
}

function describe({record, rule, report}, source) {
  const {sentence, meaning} = record;
  const {question, observer, scope, visible, columns, actions} = record.bundle.current;
  const {kind, counterexamples, unresolved, support} = report;
  return {source, sentence, meaning, question, observer, scope, columns, visible, actions,
    rule, kind, counterexamples, unresolved, support};
}

function main() {
  const {values, tokens} = parseArgs({
    options: {review: {type: 'string'}, evidence: {type: 'string'}, out: {type: 'string'}},
    tokens: true,
  });
  const {review, evidence, out} = values;
  if (!review || !evidence || out === '' || tokens.length !== Object.keys(values).length) {
    throw new Error(usage);
  }
  const {disposition, blockers, oldList, original, candidate, replay, replayText, added, lost, hidden, omitted, pastGaps,
    contextChanged, factsChanged, sentenceChanged, visibilityChanged} = prepareUse(read(review), read(evidence));
  // A two-table export would silently erase the only copy of earlier missing rows.
  const writable = replay && !pastGaps.length;
  if (out && writable) publish(out, replayText);
  console.log(JSON.stringify({
    scope: '按两份文件的现表复核原话，另查同语境历稿中消失的行。时序由调用人指定，不验证材料新旧、身份或授权。',
    disposition, blockers, checkRows: oldList.checkRows,
    original: describe(original, 'review.current'),
    candidate: describe(candidate, 'evidence.current'),
    replay: replay && describe(replay, 'evidence.current'),
    contextChanged, factsChanged, sentenceChanged, visibilityChanged,
    added, lost, hidden, omitted, pastGaps, out: out && writable ? out : null,
  }, null, 2));
  return blockers.length ? 1 : 0;
}

try {
  process.exitCode = main();
} catch (error) {
  const detail = error.code?.startsWith('ERR_PARSE_ARGS_') ? usage
    : error.code === 'EEXIST' ? '输出文件已存在，请换一个新路径。' : error.message;
  console.error(JSON.stringify({error: detail}));
  process.exitCode = 2;
}
