// Same real handlers, simulated controls and captured Blob downloads at each historical revision.
// Requires a local checkout with all four commits. Never replace the working tree's web files.
import {execFileSync} from 'node:child_process';
import {mkdtempSync, mkdirSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {fileURLToPath} from 'node:url';

const root = fileURLToPath(new URL('../../../', import.meta.url));
const git = (...args) => execFileSync('git', args, {cwd: root, maxBuffer: 8 * 1024 ** 2});
const fixture = git('show', '782fb5134b:wen/tests/test_revision_replacement.mjs')
  .toString().split('// At b208cd78fa')[0];

// Append the same cases to the original desk fixture. A successful save also downloads
// a file, so inspect the actual list(s) before asking for the history.
const cases = `
for (const kind of ['ready', 'early', 'open', 'withdraw', 'failure', 'newVotes']) {
  test(kind, async t => {
    const {$, select, vote, saved, downloads} = await desk(t);
    const pending = select();
    if (kind === 'withdraw') await vote('乙撤回');
    if (kind === 'open' && !$('open').disabled) {
      $('open').onclick();
      $('file').files = [new File([replacement], 'other.json')];
      await $('file').onchange(); // desk declines the request to leave
    }
    const generate = async () => {
      if (!$('execute').disabled) await $('execute').onclick();
    };
    if (kind === 'withdraw' || kind === 'failure') await pending.fail();
    else {
      if (kind === 'early' || kind === 'open') await generate();
      await pending.finish();
    }
    if (kind === 'newVotes') {
      await vote('甲同意');
      await vote('丙同意');
    }
    if (kind !== 'early' && kind !== 'open') await generate();

    const lists = [];
    for (const file of downloads) {
      const {list} = JSON.parse(await file.text());
      lists.push([list.version, list.actors.join('')]);
    }
    const {consent} = review(await saved());
    const actual = [consent.version, consent.active.join(''), lists];
    console.log(kind, JSON.stringify(actual));
    const issued = kind === 'failure' || kind === 'early' && revision === 0
      || kind === 'open' && revision <= 1;
    const expected = issued ? [2, '甲乙', [[2, '甲乙']]]
      : kind === 'withdraw' ? [2, '甲', []]
      : kind === 'newVotes' ? [3, '甲丙', [[3, '甲丙']]] : [3, '', []];
    assert.deepEqual(actual, expected);
  });
}
`;

for (const [revision, hash] of ['e3a900a720', 'a90b29ef7a', 'fe87763531', '782fb5134b'].entries()) {
  const dir = mkdtempSync(join(tmpdir(), 'two-readers-'));
  try {
    console.log(hash);
    execFileSync('tar', ['-xf', '-', '-C', dir], {input: git('archive', hash, 'wen/web')});
    mkdirSync(join(dir, 'wen/tests'));
    const file = join(dir, 'wen/tests/handoff.mjs');
    writeFileSync(file, fixture + '\nconst revision = ' + revision + ';\n' + cases);
    execFileSync(process.execPath, ['--no-maglev', '--test', '--test-reporter=spec', file],
      {cwd: dir, stdio: 'inherit'});
  } finally {
    rmSync(dir, {recursive: true, force: true});
  }
}
