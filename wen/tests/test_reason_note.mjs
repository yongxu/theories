import assert from 'node:assert/strict';
import test from 'node:test';
import {libraryClaim} from '../web/inquiry_plan.mjs';
import {audioClaim} from '../web/method_example.mjs';
import {discover, suppose} from '../web/reason_discovery.mjs';
import {compare, finding, note, skipped} from '../web/reason_note.mjs';
import {serializeClaim,parseClaimRecord} from '../web/claim_record.mjs';

test('交接只据现表重算，展开名字、限内未定和越界反例，试答不入正文', () => {
  const s = libraryClaim(), t = audioClaim(3);
  const report = () => note(s,t,6,'分路','试播示例');
  const first = report();
  assert.match(first,/128 种答法.*6 种.*最短 2 种/);
  assert.match(first,/答是留下 3 种，答否留下 3 种/);
  assert.match(first,/固定「总音量已打开」为是时.*8 种组合/);
  assert.match(first,/照搬会答是，记录却是否/);
  assert.match(first,/「分路」.*4 种能直接用它/);
  assert.match(first,/第 2 种　「分路」且（「总音量已打开」）/);
  suppose(discover(t.bundle.current),false);
  assert.equal(report(),first);
  const reopen = claim => parseClaimRecord(serializeClaim(claim));
  assert.equal(note(reopen(s),reopen(t),6,'分路','试播示例'),first);
  assert.match(note(s,audioClaim(4),6,'分路','试播示例'),/64 种答法.*3 种.*最短 1 种/);
});

test('原表冲突与新表缺项同时保留，另列可推翻的预测', () => {
  const s = audioClaim(2), t = audioClaim(4);
  t.bundle.current.rows[1].answer = null;
  const text = note(s,t,6,'分路','');
  assert.match(text,/未算入「第 2 次试播」/);
  assert.match(text,/第 1 次试播.*第 9 次试播.*相反/);
  assert.match(text,/暂停借用/);
  assert.doesNotMatch(text,/简称为/);
  const table = {columns:[{id:'x', label:'开'}], rows:[
    {id:'a',label:'甲',values:{x:false},answer:false},
    {id:'b',label:'乙',values:{x:true},answer:null}]};
  const r = discover(table);
  assert.match(skipped(table,r),/乙/);
  assert.match(finding(table,suppose(r,true)),/连同这次假设/);
  assert.doesNotMatch(finding(table,suppose(r,false)),/已有记录/);
});

test('原表没有覆盖全部组合时，不凭两个候选的相似说法取名', () => {
  const s = audioClaim(0).bundle.current, t = audioClaim(3).bundle.current;
  const c = compare(s,t,discover(t));
  assert.equal(c.part,null);
  assert.match(c.lines.join(''),/还缺 4 种/);
  assert.match(note(libraryClaim(),audioClaim(3),4,'',''),/在这次的写法和长度内，找不到解释/);
});

test('名字跟着原表，缩短上限或换到冲突阶段也不丢弃、不冒认', () => {
  assert.match(note(libraryClaim(),audioClaim(3),1,'分路',''),/简称为「分路」。本次限内没有解释/);
  assert.match(note(libraryClaim(),audioClaim(2),6,'分路',''),/暂名草稿为「分路」/);
});
