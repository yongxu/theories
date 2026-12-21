import assert from 'node:assert/strict';
import test from 'node:test';
import {mountBuilder} from '../web/claim_builder.mjs';

// Exercise the component's input and handoff logic without a browser dependency.
function mount(table = null, draft = null) {
  const nodes = [], used = [];
  const doc = {
    createElement(tag) {
      const node = {tag, children: [], append(...items) { this.children.push(...items); },
        setAttribute(key, value) { this[key] = value; }};
      nodes.push(node);
      return node;
    },
  };
  const host = {ownerDocument: doc, replaceChildren(panel) { this.panel = panel; }};
  mountBuilder(host, {table, draft, use: next => used.push(next)});
  const all = tag => nodes.filter(n => n.tag === tag);
  const radios = all('input').filter(n => n.type === 'radio');
  const fill = all('button')[0];
  assert.equal(fill.type, 'button');
  assert.equal(host.panel.tag, 'details');
  assert.deepEqual(used, []);
  return {
    all, radios, fill, used, preview: all('p')[0],
    boxes: all('input').filter(n => n.type === 'checkbox'),
    update: host.panel.oninput,
    choose(mode) {
      for (const radio of radios) radio.checked = radio.value === mode;
      host.panel.oninput();
    },
  };
}

test('新建时不代选方向，先预览，再交回原句和含义', () => {
  const ui = mount();
  const [lines, result] = ui.all('textarea');
  lines.value = '书在馆\n借书证有效';
  result.value = '今天能借到';
  ui.update();
  assert.ok(ui.fill.disabled);
  assert.match(ui.preview.textContent, /方向/);
  ui.choose('onlyIf');
  assert.equal(ui.preview.textContent, '只有「书在馆」且「借书证有效」，才「今天能借到」。');
  ui.choose('if');
  assert.equal(ui.fill.disabled, false);
  assert.deepEqual(ui.used, []);
  ui.fill.onclick();
  assert.deepEqual(ui.used, [{sentence: '只要「书在馆」且「借书证有效」，就「今天能借到」。', meaning: '今天能借到'}]);
});

test('改坏条件后撤掉旧预览，空行、重复和引号都不会静默漏掉', () => {
  const ui = mount(null, {sentence: '只要「水位高」，就「停航」。', meaning: '停航'});
  assert.equal(ui.fill.disabled, false);
  for (const text of ['水位高\n\n有风', '水位高\n水位高', '水位高」且「有风']) {
    ui.all('textarea')[0].value = text;
    ui.update();
    assert.ok(ui.fill.disabled);
    assert.doesNotMatch(ui.preview.textContent, /停航/);
    ui.fill.onclick();
  }
  assert.deepEqual(ui.used, []);
});

const columns = [{id: 'a', label: '有风'}, {id: 'b', label: '水位高'}];
const actions = [{id: 'stop', label: '停航'}, {id: 'go', label: '通航'}];

test('现表保留确认过的顺序，只把新选的条件和行动编号带回编辑器', () => {
  const draft = {sentence: '能选「停航」当且仅当「水位高」且「有风」。', meaning: 'stop'};
  const ui = mount({columns, actions}, draft);
  assert.equal(ui.preview.textContent, draft.sentence);
  ui.boxes.find(box => box.value === 'a').checked = false;
  ui.all('select')[0].value = 'go';
  ui.fill.onclick();
  assert.deepEqual(ui.used, [{sentence: '能选「通航」当且仅当「水位高」。', meaning: 'go'}]);
});

test('重名的列和行动不能靠顺序绑定，其他列仍可用', () => {
  const table = {columns: [...columns, {id: 'c', label: '有风'}], actions: [...actions, {id: 't', label: '停航'}]};
  const ui = mount(table);
  assert.equal(ui.boxes.filter(box => box.disabled).length, 2);
  assert.equal(ui.all('option').filter(o => o.disabled).length, 2);
  ui.boxes.find(box => box.value === 'b').checked = true;
  ui.choose('if');
  assert.ok(ui.fill.disabled);
  ui.all('select')[0].value = 'stop';
  ui.fill.onclick();
  assert.deepEqual(ui.used, []);
  ui.all('select')[0].value = 'go';
  ui.fill.onclick();
  assert.deepEqual(ui.used, [{sentence: '只要「水位高」，就能选「通航」。', meaning: 'go'}]);
});

test('过期、错配、无效或缺列的旧句不预选任何方向', () => {
  const d = {sentence: '只有「有风」，才「停航」。', meaning: '停航'};
  for (const draft of [{...d, stale: true}, {...d, meaning: '通航'}, {...d, sentence: '有风时停航'},
    {...d, sentence: '只有「有风」，才能选「停航」。'}, {...d, sentence: '只有「大风」，才「停航」。'}]) {
    const ui = mount({columns}, draft);
    assert.ok(ui.fill.disabled);
    assert.ok([...ui.boxes, ...ui.radios].every(control => !control.checked));
  }
  const ui = mount({columns}, d);
  ui.fill.onclick();
  assert.deepEqual(ui.used, [d]);
});
