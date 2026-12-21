#!/usr/bin/env node
// Replay one claim against the current table. Only its Boolean projection reaches Lean.
import {createHash} from 'node:crypto';
import {fileURLToPath} from 'node:url';
import {spawnSync} from 'node:child_process';
import {linkSync, mkdtempSync, readFileSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {dirname, join, resolve} from 'node:path';
import {isDeepStrictEqual, parseArgs} from 'node:util';
import {assessClaim} from '../web/claim_logic.mjs';
import {parseClaimRecord, projectClaim, resolveClaim} from '../web/claim_record.mjs';
import {emitClaim} from '../web/claim_wenz.mjs';
import {parseJson} from '../web/reading.mjs';

const usage = '每项参数只写一次。用法为 --input-json 文件 [--wenz-out 新文件] [--lean] [--wen]。';

function inTemp(parent, run) {
  const dir = mkdtempSync(join(parent, '.wen-claim-'));
  try {
    return run(dir);
  } finally {
    rmSync(dir, {recursive: true, force: true});
  }
}

function checkLean(job, {kind, counterexamples, support}) {
  inTemp(resolve(tmpdir()), dir => {
    const src = join(dir, 'src.json'), dest = join(dir, 'dest.json');
    writeFileSync(src, JSON.stringify(job));
    const check = spawnSync('lean', ['--run', '../wen/proofs/ClaimReplay.lean', src, dest], {
      cwd: new URL('../../formal/', import.meta.url), encoding: 'utf8',
      env: {...process.env, LEAN_NUM_THREADS: '1'},
    });
    if (check.status !== 0) {
      throw new Error('Lean 重放失败。' + (check.error?.message || check.stderr || check.stdout || check.signal));
    }
    const actual = parseJson(readFileSync(dest, 'utf8'));
    if (!isDeepStrictEqual(actual, {kind, counterexamples, support})) {
      throw new Error('Lean 与 JS 的判定、反例或支持行不一致。');
    }
  });
}

// Admission checks the entire generated unit, including rows after the
// requested item. Link that check to the bytes also offered for export.
function checkWen(source) {
  return inTemp(resolve(tmpdir()), dir => {
    const file = join(dir, 'claim.wenz');
    writeFileSync(file, source);
    const binary = fileURLToPath(new URL('../target/debug/wen_m0', import.meta.url));
    const check = spawnSync(binary, ['explain', '--wenz', file, '--item', '行1判定', '--split', '0', '--json'],
      {encoding: 'utf8'});
    if (check.error?.code === 'ENOENT') throw new Error('请先编译本工作树的 wen_m0。');
    if (check.status !== 0) throw new Error('《文》核验失败。' + (check.error?.message || check.stderr || check.signal));
    const receipt = parseJson(check.stdout);
    const digest = createHash('sha256').update(source).digest('hex');
    if (receipt.source?.sha256_hex !== digest || receipt.unit_id !== '逐行核查' || receipt.item !== '行1判定'
        || receipt.wall_bits !== 0 || !/^[0-9a-f]{64}$/.test(receipt.root_hex)) {
      throw new Error('核验结果与本次生成的源码不符。请核对 wen_m0 版本。');
    }
    return {sourceSha256: digest, root: receipt.root_hex};
  });
}

function main() {
  const {values, tokens} = parseArgs({
    options: {'input-json': {type: 'string'}, 'wenz-out': {type: 'string'}, lean: {type: 'boolean'}, wen: {type: 'boolean'}},
    tokens: true,
  });
  const {'input-json': input, 'wenz-out': wenzOut = null, lean = false, wen = false} = values;
  if (!input || wenzOut === '' || tokens.length !== Object.keys(values).length) {
    throw new Error(usage);
  }

  const text = new TextDecoder('utf-8', {fatal: true}).decode(readFileSync(input));
  const record = parseClaimRecord(text);
  const table = record.bundle.current;
  const rule = resolveClaim(record);
  const result = assessClaim(table, rule);
  if (lean) checkLean(projectClaim(table, rule), result);
  const generated = wen || wenzOut ? emitClaim(table, rule) : null;
  if (generated && !isDeepStrictEqual(generated.counterexamples, result.counterexamples)) {
    throw new Error('生成的《文》与 JS 的反例不一致。');
  }
  const wenUnit = wen ? checkWen(generated.source) : null;
  if (wenzOut) {
    // Publish only a complete file. A hard link fails if the target already exists.
    inTemp(dirname(resolve(wenzOut)), dir => {
      const stage = join(dir, 'claim.wenz');
      writeFileSync(stage, generated.source);
      linkSync(stage, wenzOut);
    });
  }
  const {question, observer, scope, columns, visible, actions} = table;
  console.log(JSON.stringify({
    scope: '只重算现表中的这句话。'
      + (lean ? 'Lean 复核了所选条件和结果的布尔投影。' : '本次未用 Lean。')
      + (wen ? '《文》核验了生成单元中的逐行证明。' : '本次未用《文》核。')
      + '原意、选列和表外事实仍待人核对。',
    sentence: record.sentence, meaning: record.meaning,
    current: {question, observer, scope, columns, visible, actions},
    rule, result, leanChecked: lean, wenUnit, wenzOut,
  }, null, 2));
}

try {
  main();
} catch (error) {
  const detail = {
    EEXIST: '输出路径已存在，请改用新文件。',
    ENOENT: '找不到文件或目录。' + error.path,
    ERR_ENCODING_INVALID_ENCODED_DATA: '请用 UTF-8 保存输入文件。',
  }[error.code];
  console.error('重放失败。' + (error.code?.startsWith('ERR_PARSE_ARGS_') ? usage : detail || error.message));
  process.exitCode = 1;
}
