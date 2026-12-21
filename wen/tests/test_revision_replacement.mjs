import assert from 'node:assert/strict';
import {resolveObjectURL} from 'node:buffer';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {serializeClaim} from '../web/claim_record.mjs';
import {inspectClaim, reviseClaim} from '../web/revision_claims.mjs';
import {begin, change, handoff, issueReview, receive, review} from '../web/revision_session.mjs';

const pickup = readFileSync(new URL('../web/reading-pickup.json', import.meta.url), 'utf8');
const sentence = '只要「码有效」且「已到站」且「柜机可用」，就「现在能取件」。';
const bundle = JSON.parse(pickup);
const down = bundle.current.rows.find(r => r.id === 'down');
down.values.ready = down.answer = true;
down.label = '柜机恢复';
const replacement = serializeClaim({schema: 'wen-claim-v1', bundle, sentence, meaning: '现在能取件'});

// Mount the page handlers, retaining just the controls, seat buttons and downloaded blobs.
const twoSeats = readFileSync(new URL('../web/revision-vote.json', import.meta.url), 'utf8');
async function page(t, example = 'pickup') {
  const downloads = [];
  const node = () => ({
    children: [], dataset: {}, value: '',
    append(...xs) {
      for (const x of xs) {
        if (typeof x === 'string') this.textContent = (this.textContent ?? '') + x;
        else this.children.push(x);
      }
    },
    prepend(x) { this.children.unshift(x); },
    replaceChildren(...xs) { this.children = xs; },
    setAttribute(k, v) { this[k] = v; },
    querySelectorAll() { return this.children.flatMap(row => row.children).filter(b => b.dataset.positive === 'true'); },
    click() { if (this.download) downloads.push(resolveObjectURL(this.href)); },
    reset() {}, scrollIntoView() {}, focus() {}, after(child) { this.following = child; },
  });
  const controls = {};
  const $ = id => controls[id] ??= node();
  $('reflection-form').elements = {namedItem: key => $('note-' + key)};
  globalThis.document = {createElement: node, getElementById: $, querySelectorAll: () => []};
  globalThis.location = {search: '?example=' + example};
  globalThis.window = {addEventListener() {}, scrollTo() {}, confirm: () => false};
  t.after(() => { delete globalThis.document; delete globalThis.location; delete globalThis.window; });
  t.mock.method(globalThis, 'fetch', async url => new Response(url === 'reading-pickup.json' ? pickup : twoSeats));
  t.mock.method(globalThis, 'FormData', function () { this.get = () => '接受'; });
  t.mock.method(globalThis, 'setTimeout', fn => fn()); // Revoke URLs after capture, without a 30 s timer.
  await import('../web/revision.mjs?case=' + encodeURIComponent(t.name));
  await new Promise(resolve => setImmediate(resolve));
  $('action').value = '通知取件';
  $('quorum').value = '2';
  return {$, downloads};
}

async function desk(t) {
  const {$, downloads} = await page(t);
  await $('start').onsubmit({preventDefault() {}});
  $('revision').value = sentence;
  $('revision').oninput();
  await $('revise').onclick();
  const vote = async label => {
    const b = $('seats').children.flatMap(row => row.children).find(b => b['aria-label'] === label);
    assert.ok(b && !b.disabled, label);
    await b.onclick();
  };
  await vote('甲同意');
  await vote('乙同意');
  assert.equal($('execute').disabled, false);

  function select(text = replacement) {
    const gate = Promise.withResolvers();
    const file = new File([text], 'material.json');
    const read = file.text.bind(file);
    file.text = () => gate.promise.then(read);
    $('replacement').files = [file];
    const done = $('replacement').onchange();
    return {finish() { gate.resolve(); return done; }, fail() { gate.reject(new Error('读取失败')); return done; }};
  }
  async function saved() {
    await $('save').onclick();
    return receive(await downloads.at(-1).text()).history.at(-1);
  }
  return {$, vote, select, saved, downloads};
}

// At b208cd78fa the second order downloaded v2 (甲乙), then rejected the
// replacement with “页面已变动，请重新打开文件。” The first reached v3 with no votes.
for (const readFirst of [true, false]) {
  test(readFirst ? '先读完新材料，再尝试生成' : '选好同一文件，尝试生成后才读完', async t => {
    const {$, select, saved, downloads} = await desk(t);
    const pending = select();
    if (readFirst) await pending.finish();
    if (!$('execute').disabled) await $('execute').onclick();
    if (!readFirst) await pending.finish();
    const error = $('error').hidden ? null : $('error').textContent;
    const count = downloads.length;
    const {consent, list} = review(await saved());
    assert.deepEqual({count, error, version: consent.version, actors: list?.actors ?? null, active: consent.active},
      {count: 0, error: null, version: 3, actors: null, active: []});
  });
}

test('读取中直接调生成入口也不能执行，仍可撤回，换稿后须重新足票', async t => {
  const {$, select, vote, downloads, saved} = await desk(t);
  const pending = select();
  assert.equal($('execute').disabled, true);
  await $('execute').onclick();
  assert.equal(downloads.length, 0);
  assert.match($('error').textContent, /正在读取/);
  await vote('乙撤回');
  await pending.finish();
  const round = await saved();
  assert.deepEqual(round.events.slice(-2), [
    {type: 'withdraw', actor: '乙', version: 2, seq: 2}, {type: 'reconsider', version: 3},
  ]);
  assert.deepEqual(review(round).consent.active, []);
  await vote('甲同意');
  assert.equal($('execute').disabled, true);
  await vote('丙同意');
  assert.equal($('execute').disabled, false);
  await $('execute').onclick();
  const {list} = JSON.parse(await downloads.at(-1).text());
  assert.equal(list.version, 3);
  assert.deepEqual(list.actors, ['甲', '丙']);
  assert.deepEqual(list.checkRows, ['pickup', 'down']);
});

test('读失败按最新票数恢复，文件内容不合法也不锁住原稿', async t => {
  const {$, select, vote, saved} = await desk(t);
  const pending = select();
  await vote('乙撤回');
  await pending.fail();
  assert.equal($('error').textContent, '读取失败');
  assert.equal($('execute').disabled, true);
  assert.deepEqual(review(await saved()).consent.active, ['甲']);
  await vote('乙重新同意');
  await select('{}').finish();
  assert.equal($('error').hidden, false);
  assert.equal($('execute').disabled, false);
  assert.equal(review(await saved()).consent.version, 2);
});

test('只认最后选的文件，旧读取不能提前解锁、覆盖新稿或报迟到的错', async t => {
  const {$, select, vote, saved} = await desk(t);
  const first = select(), slow = select(), failed = select(), last = select();
  await first.finish();
  assert.equal($('execute').disabled, true);
  await last.finish();
  await vote('甲同意');
  await vote('乙同意');
  await slow.finish();
  await failed.fail();
  assert.equal($('error').hidden, true);
  assert.equal($('execute').disabled, false);
  const {consent} = review(await saved());
  assert.equal(consent.version, 3);
  assert.deepEqual(consent.active, ['甲', '乙']);
});

test('手动保存另一稿后，迟到的文件不覆盖新稿', async t => {
  const {$, select, saved} = await desk(t);
  const slow = select();
  const manual = '只要「码有效」且「已到站」，就「现在能取件」。';
  $('revision').value = manual;
  $('revision').oninput();
  await $('revise').onclick();
  await slow.finish();
  const {consent, current} = review(await saved());
  assert.equal(consent.version, 3);
  assert.equal(current.record.sentence, manual);
  assert.equal(current.report.kind, 'refuted');
});

test('普通打开不能打断待决复核，换人后可再次打开文件', async t => {
  const {$, select, saved} = await desk(t);
  const pending = select();
  $('file').files = [new File([replacement], 'other.json')];
  await $('file').onchange();
  assert.equal($('execute').disabled, true);
  assert.equal($('open').disabled, true);
  await pending.finish();
  assert.equal($('open').disabled, false);
  assert.equal(review(await saved()).consent.version, 3);

  const slow = select();
  assert.equal($('open').disabled, true);
  assert.equal($('next').disabled, false);
  await $('next').onclick();
  await slow.finish();
  assert.equal($('open').disabled, false);
  assert.equal($('start').hidden, false);
});

test('读取新材料时不把自述移到另一稿，仍可撤回', async t => {
  const {$, select, vote, saved} = await desk(t);
  const note = {reason: '柜机可能停用', kept: '要有码', next: '先问柜机状态', reopen: '有人代取'};
  for (const [key, value] of Object.entries(note)) $('note-' + key).value = value;
  $('reflection-form').oninput();
  assert.ok($('execute').disabled && $('replace').disabled);
  await request($, '丙暂缓');
  assert.match(words($('trail')), /丙暂缓生成（当时本稿尚无已保存自述）/);
  await vote('乙撤回');
  assert.equal($('note-next').value, note.next);
  await $('reflection-form').onsubmit({preventDefault() {}});
  await vote('乙重新同意');
  const pending = select();
  assert.ok($('reflection-fields').disabled && $('execute').disabled);
  await vote('乙撤回');
  await pending.finish();
  assert.equal($('reflection-fields').disabled, false);
  assert.equal($('note-next').value, '');
  const {versions, events} = await saved();
  assert.deepEqual(versions[1].reflection, note);
  assert.ok(!Object.hasOwn(versions[2], 'reflection'));
  assert.equal(events.find(e => e.type === 'pause').reflectionCount, 0);
  assert.equal(events.at(-2).type, 'withdraw');
});

const nodes = root => [root, ...root.children.flatMap(nodes)];
const words = root => nodes(root).map(n => n.textContent).join(' ');
const checks = root => nodes(root).filter(n => n.textContent === '复核「下一步」这句话');

test('末稿本身能存、复制到下一轮却超限时，保留原轮并能另取单句', async t => {
  const {$, saved, downloads} = await desk(t);
  const large = JSON.parse(pickup);
  for (const table of [large.before, large.current]) {
    const row = table.rows[1];
    table.rows = Array.from({length: 128}, (_, i) => ({...row, id: 'r' + i, label: '🌿'.repeat(500)}));
  }
  const input = serializeClaim({schema: 'wen-claim-v1', bundle: large, sentence, meaning: '现在能取件'});
  window.confirm = () => true;
  async function open(text) {
    $('file').files = [new File([text], 'large.json')];
    await $('file').onchange();
  }
  await open(input);
  $('action').value = '先问清楚';
  await $('start').onsubmit({preventDefault() {}});
  for (const next of ['先别走', sentence]) {
    for (const key of ['next', 'kept', 'reason', 'reopen']) $('note-' + key).value = next;
    await $('reflection-form').onsubmit({preventDefault() {}});
    assert.equal($('error').hidden, true, $('error').textContent);
  }
  await request($, '丙暂缓');
  await $('next').onclick();
  assert.match($('error').textContent, /本轮已保留/);
  assert.equal($('single').hidden, false);
  assert.equal((await saved()).first.action, '先问清楚');
  const archive = await downloads.at(-1).text();
  await open(archive);
  assert.equal($('capacity').hidden, false);
  assert.equal($('commit').disabled, true);
  assert.equal($('save').disabled, true);
  assert.deepEqual($('trail').children, []);
  $('action').value = '另开一轮';
  await $('start').onsubmit({preventDefault() {}, submitter: $('fresh-inspect')});
  assert.equal($('separate').hidden, true);
  assert.deepEqual($('separate-trail').children, []);
  await $('skip').onclick();
  assert.equal($('prior').hidden, false);
  assert.equal($('separate').hidden, false);
  assert.match(words($('trail')), /本包未记原暂缓时的自述次数/);
  $('separate').open = true;
  $('separate').ontoggle();
  const prior = $('separate-trail');
  assert.match(words(prior), /先别走/);
  assert.equal(checks(prior).length, 2);
  checks(prior)[0].onclick();
  assert.match(words(prior), /保留原文，未作判定/);
  checks(prior)[1].onclick();
  assert.match(words(prior), /写下时 · 表内成立/);
  await $('prior').onclick();
  assert.equal(await downloads.at(-1).text(), archive);
  const fresh = await saved();
  assert.equal(receive(await downloads.at(-1).text()).history.length, 1);
  assert.doesNotMatch(await downloads.at(-1).text(), /先别走/);
  assert.equal(fresh.first.action, '另开一轮');
  assert.deepEqual(review(fresh).consent.paused, ['丙']);
  // Now that the latest draft fits twice, leaving could silently drop the
  // earlier separate record. Cancelling the switch must keep it retrievable.
  $('replacement').files = [new File([replacement], 'small.json')];
  await $('replacement').onchange();
  let asked = '';
  window.confirm = message => { asked = message; return false; };
  await $('next').onclick();
  assert.match(asked, /另存前轮记录/);
  assert.equal($('prior').hidden, false);
  await $('prior').onclick();
  assert.equal(await downloads.at(-1).text(), archive);
  window.confirm = () => true;
  await $('next').onclick();
  assert.equal($('start').hidden, false);
  assert.equal($('separate').hidden, true);
  assert.deepEqual(prior.children, []);
});

test('取件交接先独查，按需复核前次自述。删掉反例行会改变判定，但要提醒缺行', async t => {
  const {$, downloads} = await page(t, 'handoff');
  await $('start').onsubmit({preventDefault() {}, submitter: $('inspect')});
  assert.deepEqual($('trail').children, []);
  $('basis').value = '码有效只是一项必要条件';
  $('intention').value = '核对取件条件';
  await $('inquiry').onsubmit({preventDefault() {}});
  assert.equal($('error').hidden, true, $('error').textContent);
  const trail = $('trail');
  assert.equal(checks(trail).length, 2);
  await $('save').onclick();
  const original = await downloads.pop().text();
  assert.deepEqual(review(receive(original).history.at(-1)).consent.active, []);
  assert.deepEqual(review(receive(original).history.at(-1)).consent.paused, ['丙']);
  checks(trail)[0].onclick();
  assert.match(words(trail), /写下时 · 有反例.*先发码，件未到.*\[early\].*当前已保存稿 · 有反例/);
  nodes(trail).find(n => n.textContent === '另存这句话和当时的材料').onclick();
  assert.deepEqual(inspectClaim(await downloads.pop().text()).report.counterexamples, ['early']);
  checks(trail)[1].onclick();
  assert.match(words(trail), /写下时 · 表内成立.*当时看不见「已到站」、「柜机可用」/);
  await $('save').onclick();
  assert.equal(await downloads.pop().text(), original);

  const drafts = nodes(trail).filter(n => n.textContent === '放入编辑框，暂不保存');
  assert.equal(drafts.length, 2);
  await drafts[1].onclick();
  assert.equal($('revision').value, sentence);
  assert.equal($('save').disabled, true);
  await drafts[0].onclick();
  assert.match($('error').textContent, /先保存/);
  assert.equal($('revision').value, sentence);
  await $('revise').onclick();
  await $('save').onclick();
  const saved = receive(await downloads.pop().text()).history.at(-1);
  assert.equal(saved.versions.length, 2);
  assert.equal(review(saved).current.record.sentence, sentence);
  assert.deepEqual(review(saved).consent.paused, ['丙']);
  assert.deepEqual(review(saved).consent.active, []);

  const shorter = JSON.parse(pickup);
  shorter.current.rows = shorter.current.rows.filter(r => r.id !== 'early');
  const text = serializeClaim({schema: 'wen-claim-v1', bundle: shorter, sentence, meaning: '现在能取件'});
  $('replacement').files = [new File([text], 'short.json')];
  await $('replacement').onchange();
  checks(trail)[0].onclick();
  assert.match(words(trail), /写下时 · 有反例.*当前已保存稿 · 表内成立.*现表缺少旧反例的行号 early/);
  $('replacement').files = [new File([twoSeats], 'other.json')];
  await $('replacement').onchange();
  await $('continue-matter').onclick();
  checks(trail)[0].onclick();
  assert.match(words(trail), /语境、条件或结果有变/);
  assert.doesNotMatch(words(trail), /当前已保存稿 ·/);
  assert.doesNotMatch(words(trail), /放入编辑框/);
});

test('取件交接只调换补写和暂缓的次序。旧包同文，新包能查到暂缓时的那一句', async t => {
  const {$, downloads} = await page(t, 'handoff');
  window.confirm = () => true;
  async function inspect(packet, expected) {
    if (packet) {
      $('file').files = [new File([packet], 'pickup.json')];
      await $('file').onchange();
    }
    $('action').value = '核对取件条件';
    await $('start').onsubmit({preventDefault() {}, submitter: $('inspect')});
    assert.equal($('inquiry').hidden, false);
    assert.deepEqual($('trail').children, []);
    assert.ok($('past').hidden && $('approval').hidden);
    await $('skip').onclick();
    assert.equal($('error').hidden, true, $('error').textContent);
    assert.match(words($('trail')), expected);
    await $('save').onclick();
    const {history, paused} = receive(await downloads.pop().text());
    assert.deepEqual(paused, ['丙']);
    assert.deepEqual(review(history[1]).consent.active, []);
    return handoff([history[0]]);
  }

  // Use the page's own pickupHandoff as the source of both drafts and both notes.
  const original = await inspect(null, /丙暂缓生成（当时最新为本稿留存自述第 1 份）/);
  const [{first, versions, events}] = receive(original).history;
  let r = begin(JSON.stringify(versions[0].claim), first.decision, first.action, events[0].quorum);
  r = change(r, {type: 'reconsider', text: JSON.stringify(versions[1].claim)});
  for (const actor of ['甲', '乙']) r = change(r, {type: 'endorse', actor});
  r = change(r, {type: 'reflect', reflection: versions[1].earlierReflections[0]});
  const pause = x => change(x, {type: 'pause', actor: '丙'});
  const complete = x => change(x, {type: 'reflect', reflection: versions[1].reflection});
  const early = complete(pause(r)), late = pause(complete(r));
  assert.equal(handoff([early]), original);
  assert.notEqual(handoff([late]), original);
  assert.equal(await inspect(handoff([late]), /丙暂缓生成（当时最新为本稿留存自述第 2 份）/), handoff([late]));

  function atPause(packet) {
    const {history: [round], text} = receive(packet);
    const {reflectionCount} = round.events.find(e => e.type === 'pause');
    const {earlierReflections, reflection} = round.versions[1];
    const current = [...earlierReflections, reflection][reflectionCount - 1];
    return inspectClaim(reviseClaim(text, current.next)).report;
  }
  function legacy(packet) {
    const {schema, list} = JSON.parse(packet);
    assert.equal(schema, 'wen-review-v6');
    const {history} = receive(packet);
    delete history[0].events.find(e => e.type === 'pause').reflectionCount;
    return JSON.stringify({schema: 'wen-review-v5', list, rounds: history});
  }
  const old = legacy(original);
  assert.equal(await inspect(old, /丙暂缓生成（当时自述次数未知）/), old);
  const [unmarked] = receive(old).history;
  const again = pause(change(unmarked, {type: 'resume', actor: '丙'}));
  const [mixed] = receive(handoff([again])).history;
  assert.deepEqual(mixed.events.slice(0, unmarked.events.length), unmarked.events);
  assert.equal(mixed.events.at(-1).reflectionCount, 2);
  const resume = x => change(x, {type: 'resume', actor: '丙'});
  const issue = x => issueReview([resume(x)]).text;
  // This question is specific to the pause. Moving the second note
  // across the release instead leaves even the new packet unchanged.
  assert.equal(issue(early), issueReview([complete(resume(pause(r)))]).text);
  for (const [a, b] of [[original, handoff([late])], [issue(early), issue(late)]]) {
    assert.equal(legacy(a), legacy(b));
    assert.deepEqual(atPause(a).counterexamples, ['early']);
    assert.equal(atPause(b).kind, 'holds');
    assert.deepEqual(review(receive(a).history[0]).list, review(receive(b).history[0]).list);
  }
});

test('待核行被删也须说明，不能将缩表当成补齐证据', async t => {
  const {$, downloads} = await page(t, 'handoff');
  await $('start').onsubmit({preventDefault() {}});
  await $('save').onclick();
  const old = JSON.parse(await downloads.pop().text());
  for (const round of old.rounds) {
    for (const {claim} of round.versions) {
      claim.bundle.current.rows.find(r => r.id === 'early').answer = null;
    }
  }
  window.confirm = () => true;
  $('file').files = [new File([JSON.stringify(old)], 'unknown.json')];
  await $('file').onchange();
  $('action').value = '查证';
  await $('start').onsubmit({preventDefault() {}});
  const shorter = JSON.parse(pickup);
  shorter.current.rows = shorter.current.rows.filter(r => r.id !== 'early');
  const text = serializeClaim({schema: 'wen-claim-v1', bundle: shorter, sentence, meaning: '现在能取件'});
  $('replacement').files = [new File([text], 'short.json')];
  await $('replacement').onchange();
  checks($('trail'))[0].onclick();
  assert.match(words($('trail')), /写下时 · 待核.*当前已保存稿 · 表内成立.*现表缺少旧待核项的行号 early/);
});

test('先自查只展开所选行，记录捆在首稿，换人前清空判断与比较表', async t => {
  const {$, downloads} = await page(t);
  await $('start').onsubmit({preventDefault() {}, submitter: $('inspect')});
  const rows = $('evidence').children.slice(1);
  rows[3].children.at(-1).children[0].onclick();
  assert.equal(rows.filter(row => row.following).length, 1);
  assert.equal(rows[3].following.className, 'opened');
  assert.ok(rows.every(row => row.className !== 'counter'));
  assert.equal(rows[3].children[0].textContent, '第 4 行');
  assert.ok($('result').hidden && $('editing').hidden && $('past').hidden && $('limits').hidden);
  assert.equal($('save').disabled, true);
  $('basis').value = '柜机能用，件还没到。';
  $('intention').value = '先等到站';
  await $('inquiry').onsubmit({preventDefault() {}});
  assert.equal($('limits').hidden, false);
  assert.equal($('result').hidden, false);
  await $('save').onclick();
  const record = receive(await downloads.at(-1).text()).history[0];
  assert.deepEqual(record.first.inquiry, {
    opened: ['early'], response: {decision: '接受', reason: '柜机能用，件还没到。', action: '先等到站'},
  });
  await $('next').onclick();
  assert.equal($('firstWords').textContent, '');
  for (const id of ['limits', 'result', 'trail', 'suggestions']) assert.deepEqual($(id).children, []);
  assert.ok($('start').hidden === false && $('past').hidden);
});

test('同问换表后不再套用旧票不可撤回的示例说明，换人也不恢复', async t => {
  const {$, downloads} = await page(t, 'vote');
  const begin = () => $('start').onsubmit({preventDefault() {}});
  const replace = async text => {
    $('replacement').files = [new File([text], 'other.json')];
    await $('replacement').onchange();
  };
  assert.equal($('note').textContent, '');
  await begin();
  await replace('{}');
  assert.match($('note').textContent, /旧票不可撤回/);
  const claim = JSON.parse(twoSeats);
  claim.bundle.current.scope = claim.binding.scope = '乙不送会撤回旧票。';
  claim.bundle.current.rows.find(r => r.id === 'b_wait').answer = false;
  await replace(JSON.stringify(claim));
  assert.equal($('error').hidden, true);
  assert.equal($('note').textContent, '');
  await $('save').onclick();
  assert.equal(review(receive(await downloads.at(-1).text()).history[0]).current.report.kind, 'holds');
  await $('next').onclick();
  assert.equal($('note').textContent, '');
  await begin();
  assert.equal($('note').textContent, '');
});

async function request($, label) {
  const button = $('pauses').children.find(b => b.textContent === label);
  assert.ok(button && !button.disabled, label);
  await button.onclick();
  assert.equal($('error').hidden, true, $('error').textContent);
}

// SECOND-READER, same failed replacement and same two live votes. Look at
// what was actually downloaded, not just whether the button was enabled.
for (const wait of [false, true]) {
  test(wait ? '读失败，乙明确暂缓，甲乙足票也不能生成' : '读失败，只试读，仍可生成甲乙的原稿', async t => {
    const {$, select, downloads} = await desk(t);
    const pending = select();
    if (wait) await request($, '乙暂缓');
    await pending.fail();
    assert.equal($('execute').disabled, wait);
    await $('execute').onclick();
    if (wait) {
      assert.match($('error').textContent, /暂缓/);
      assert.equal(downloads.length, 0);
      await request($, '乙解除');
      assert.equal(downloads.length, 0);
      await $('execute').onclick();
    }
    assert.equal(downloads.length, 1);
    const {history: [round]} = receive(await downloads[0].text());
    const {list} = review(round);
    assert.equal(list.version, 2);
    assert.deepEqual(list.actors, ['甲', '乙']);
    assert.match($('seat-rule').textContent, /不能追改/);
    assert.equal($('pause-panel').hidden, true);
    assert.deepEqual(round.events.slice(4).map(e => e.type), wait ? ['pause', 'resume', 'execute'] : ['execute']);
  });
}

test('撤回后甲丙足票，乙另有暂缓。原封不动重交第 2 稿不能代替乙解除', async t => {
  const {$, vote, select, downloads, saved} = await desk(t);
  await $('single').onclick();
  const same = await downloads.pop().text();
  await vote('乙撤回');
  await vote('丙同意');
  assert.equal($('execute').disabled, false);
  await request($, '乙暂缓');
  await select(same).finish();
  assert.equal($('error').hidden, true);
  const {consent} = review(await saved());
  assert.equal(consent.version, 3);
  assert.deepEqual(consent.active, []);
  assert.deepEqual(consent.paused, ['乙']);
  await vote('甲同意');
  await vote('丙同意');
  assert.equal($('execute').disabled, true);
  await request($, '乙解除');
  await $('execute').onclick();
  const {list} = JSON.parse(await downloads.at(-1).text());
  assert.deepEqual([list.version, list.actors], [3, ['甲', '丙']]);
});

test('有未保存的文字时仍能暂缓、撤票。换人自查完才显示暂缓，不继承票', async t => {
  const {$, vote, downloads, saved} = await desk(t);
  $('revision').value = '待核';
  $('revision').oninput();
  await request($, '乙暂缓');
  await vote('乙撤回');
  assert.equal($('revision').value, '待核');
  await $('undo').onclick();
  await $('next').onclick();
  $('action').value = '重新确认';
  await $('start').onsubmit({preventDefault() {}, submitter: $('inspect')});
  assert.ok($('past').hidden && $('approval').hidden);
  assert.deepEqual($('pauses').children, []);
  assert.equal($('pause-panel').open, false);
  assert.equal($('execute').textContent, '生成并下载复核清单');
  assert.equal($('result').className, '');
  window.confirm = () => true;
  await $('skip').onclick();
  assert.match($('status').textContent, /乙已暂缓/);
  const {consent} = review(await saved());
  assert.deepEqual(consent.active, []);
  assert.deepEqual(consent.paused, ['乙']);
  await vote('甲同意');
  await vote('丙同意');
  await request($, '甲暂缓');
  await request($, '甲解除');
  assert.equal($('execute').disabled, true);
  await request($, '乙解除');
  await $('execute').onclick();
  const record = receive(await downloads.at(-1).text());
  assert.deepEqual(record.paused, []);
  assert.deepEqual(review(record.history[1]).list.actors, ['甲', '丙']);
});

test('只差一条乙暂缓。收到旧副本的人仍能靠甲丙生成，收到新副本的人须等', async t => {
  const {$, vote, saved, downloads} = await desk(t);
  const earlier = await saved();
  const oldFile = await downloads.pop().text();
  await request($, '乙暂缓');
  const later = await saved();
  const newFile = await downloads.pop().text();
  assert.deepEqual(later, {...earlier,
    events: [...earlier.events, {type: 'pause', actor: '乙', version: 2, reflectionCount: 0}]});
  assert.match(words($('trail')), /乙暂缓生成（当时本稿尚无已保存自述）/);
  window.confirm = () => true;
  for (const [text, wait] of [[oldFile, false], [newFile, true]]) {
    $('file').files = [new File([text], 'review.json')];
    await $('file').onchange();
    $('action').value = '重新核对';
    await $('start').onsubmit({preventDefault() {}});
    await vote('甲同意');
    await vote('丙同意');
    assert.equal($('execute').disabled, wait);
    await $('execute').onclick();
    if (wait) assert.equal(downloads.length, 0);
    else assert.deepEqual(JSON.parse(await downloads.pop().text()).list.actors, ['甲', '丙']);
  }
});

test('暂缓时跨题换料先保留原状。确认延续后改稿清票，仍等乙解除', async t => {
  const {$, select, saved, vote} = await desk(t);
  await request($, '乙暂缓');
  const before = await saved();
  const other = reviseClaim(twoSeats, '只要「乙现在送票」，就「两步成功」。');
  assert.throws(() => change(before, {type: 'reconsider', text: other}), /同一件事/);
  await select(other).finish();
  assert.equal($('matter').hidden, false);
  assert.match($('matter-diff').textContent, /原问/);
  assert.match($('matter-new').textContent, /解除刹车/);
  assert.equal($('execute').disabled, true);
  await $('next').onclick();
  assert.match($('error').textContent, /同一件事/);
  await $('keep-matter').onclick();
  assert.equal($('matter').hidden, true);
  assert.deepEqual(await saved(), before);
  await select(other).finish();
  await vote('乙撤回');
  await $('continue-matter').onclick();
  assert.equal($('error').hidden, true, $('error').textContent);
  assert.equal($('matter-new').textContent, '');
  const latest = await saved();
  assert.equal(latest.events.at(-2).type, 'withdraw');
  const {consent} = review(latest);
  assert.deepEqual([consent.version, consent.active, consent.paused], [3, [], ['乙']]);
  await vote('甲同意');
  await vote('丙同意');
  assert.equal($('execute').disabled, true);
  await request($, '乙解除');
  assert.equal($('execute').disabled, false);
});

test('另开独立事项带走原包，原件上的乙暂缓仍有效，新事项从初判开始', async t => {
  const {$, select, downloads, saved} = await desk(t);
  await request($, '乙暂缓');
  const original = await saved();
  const originalText = await downloads.pop().text();
  await select(twoSeats).finish();
  await $('separate-matter').onclick();
  assert.equal(await downloads.pop().text(), originalText);
  assert.equal($('start').hidden, false);
  assert.equal($('rules').open, false);
  assert.equal($('rule-projection').textContent, '');
  assert.equal($('matter-new').textContent, '');
  assert.deepEqual($('trail').children, []);
  $('action').value = '另核表决';
  await $('start').onsubmit({preventDefault() {}});
  assert.equal($('prior').hidden, false);
  assert.equal($('separate').hidden, true);
  assert.deepEqual($('separate-trail').children, []);
  await $('prior').onclick();
  assert.equal(await downloads.pop().text(), originalText);
  assert.deepEqual(review(original).consent.paused, ['乙']);
  const fresh = await saved();
  const {consent} = review(fresh);
  assert.deepEqual([consent.version, consent.active, consent.paused], [1, [], []]);
  assert.equal(receive(await downloads.pop().text()).history.length, 1);
});

test('只解一席从同一份已存状态复算，不解除也不改变票数', async t => {
  const {$, vote, downloads, saved} = await desk(t);
  await request($, '丙暂缓');
  const before = await saved();
  assert.match($('rule-projection').textContent, /现在.*等丙解除。\n只由丙解除后.*规则许可/);
  await $('proof').onclick();
  const source = await downloads.pop().text();
  assert.match(source, /当下判定 .*非/);
  assert.match(source, /仅解丙判定 .*真立/);
  assert.deepEqual(await saved(), before);
  await vote('乙撤回');
  assert.match($('rule-projection').textContent, /只由丙解除后.*还差 1 票/);
  await request($, '甲暂缓');
  assert.match($('rule-projection').textContent, /只由丙解除后.*等甲解除/);
  await $('proof').onclick();
  assert.match(await downloads.pop().text(), /仅解丙判定 .*非/);
});

test('足票后起草时不许诺立即可发，同稿早先写漏的条件仍可复查', async t => {
  const {$, saved} = await desk(t);
  $('revision').value = '先等一等';
  $('revision').oninput();
  assert.match($('status').textContent, /未保存/);
  assert.equal($('execute').disabled, true);
  await $('undo').onclick();
  for (const key of ['reason', 'kept', 'reopen']) $('note-' + key).value = '待核';
  for (const text of ['先查柜机', '先查到站和柜机']) {
    $('note-next').value = text;
    $('reflection-form').oninput();
    assert.match($('status').textContent, /未保存/);
    assert.equal($('execute').disabled, true);
    await $('reflection-form').onsubmit({preventDefault() {}});
    assert.equal($('error').hidden, true, $('error').textContent);
    assert.equal($('execute').disabled, false);
  }
  assert.ok(words($('trail')).includes('先查柜机'));
  assert.ok(words($('trail')).includes('先查到站和柜机'));
  assert.equal((await saved()).versions.at(-1).earlierReflections.length, 1);
});
