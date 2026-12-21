#!/usr/bin/env node
// Default: compare the shipped claim with a fresh Lean run, including the old
// table. --claim and --unsigned-claim instead print an importable wen-claim-v1.
import {spawnSync} from 'node:child_process';
import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {isDeepStrictEqual} from 'node:util';
import {assessClaim} from '../web/claim_logic.mjs';
import {parseClaimRecord, resolveClaim, serializeClaim} from '../web/claim_record.mjs';
import {parseJson} from '../web/reading.mjs';

function runLean() {
  const driver = fileURLToPath(new URL('vote_rows.py', import.meta.url));
  const run = spawnSync('python3', ['-B', driver], {encoding: 'utf8', stdio: ['ignore', 'pipe', 'inherit']});
  if (run.error) throw run.error;
  if (run.status !== 0) throw new Error('未能从 VoteHandoff 复算来票。');
  const rows = parseJson(run.stdout);
  if (!Array.isArray(rows) || rows.length !== 4 || rows.some(r =>
    !['oldB', 'sendB', 'released', 'signed', 'unsigned'].every(k => typeof r?.[k] === 'boolean'))) {
    throw new Error('需要两席各两种选择的四行布尔值。');
  }
  // serializeClaim also rejects duplicate row IDs, so the four pairs are distinct.
  return rows.map(row => ({...row, id: (row.oldB ? 'b' : 'a') + (row.sendB ? '_send' : '_wait')}));
}

function handoff(rows, signature) {
  const current = {
    question: '能解除刹车并重新授权吗？',
    observer: '只看乙现在是否送票的计票人',
    scope: '两席须两票。窗口开放，状态干净，没有未决异议。先收一票，随后甲固定送票，乙可送或不送。'
      + (signature ? '另有人签名。' : '无人签名。')
      + '不送会保留旧票。旧表只列甲先投，现表补入乙先投。',
    columns: [{id: 'old', label: '乙先前已投'}, {id: 'send', label: '乙现在送票'}],
    visible: ['send'],
    rows: rows.map(r => ({
      id: r.id,
      label: (r.oldB ? '乙' : '甲') + '先投，乙现在' + (r.sendB ? '送票' : '不送'),
      values: {old: r.oldB, send: r.sendB},
      answer: signature ? r.signed : r.unsigned,
    })),
  };
  const before = {...current, rows: current.rows.filter(r => !r.values.old)};
  return serializeClaim({
    schema: 'wen-claim-v1',
    bundle: {schema: 'dao-reading-v1', before, current},
    sentence: '只有「乙现在送票」，才「两步成功」。',
    meaning: '两步成功',
  });
}

function check(text) {
  const record = parseClaimRecord(text);
  const {before, current} = record.bundle;
  function result(table, sentence) {
    const {kind, counterexamples, support} = assessClaim(table, resolveClaim({...record, sentence}));
    return {sentence, kind, counterexamples, support};
  }
  return {
    before: result(before, record.sentence),
    current: result(current, record.sentence),
    converse: result(current, '只要「乙现在送票」，就「两步成功」。'),
  };
}

function main(args) {
  if (args.length && (args.length !== 1 || !['--claim', '--unsigned-claim'].includes(args[0]))) {
    throw new Error('可选 --claim 或 --unsigned-claim，导出一份表。');
  }
  const rows = runLean();
  const signed = handoff(rows, true);
  const unsigned = handoff(rows, false);
  if (args.length) return parseJson(args[0] === '--claim' ? signed : unsigned);
  const saved = readFileSync(new URL('../web/revision-vote.json', import.meta.url), 'utf8');
  if (!isDeepStrictEqual(parseClaimRecord(saved), parseClaimRecord(signed))) {
    throw new Error('页面样例与本次重放不一致。请用 --claim 导出并核对变化。');
  }
  return {
    scope: '只比较同一会期、同一旧票下乙现在送或不送。签名另计。这里的收票入口没有撤票动作。',
    rows, signed: check(saved), unsigned: check(unsigned),
  };
}

try {
  console.log(JSON.stringify(main(process.argv.slice(2)), null, 2));
} catch (error) {
  console.error(error.message);
  process.exitCode = 1;
}
