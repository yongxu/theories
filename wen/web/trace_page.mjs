import {el,grid,save} from './page_elements.mjs';
import {parseClaimRecord,serializeClaim} from './claim_record.mjs';
import {schema,maxBytes} from './reading.mjs';
import {labels,truth} from './reason_note.mjs';
import {quote} from './inquiry_note.mjs';
import {readAtom} from './trace_atoms.mjs';
import {conflicts,diagnose,title,extend,asSentence} from './trace_distinction.mjs';
import {formExample,studioExample,runReaders} from './trace_examples.mjs';
import {eventText,parseEvents,rowName,verdict,testResult,exchangeNote,traceNote} from './trace_note.mjs';

const $ = id => document.getElementById(id);
const page = (tag,cls,...children) => {
  const node = el(tag,...children);
  node.className = cls;
  return node;
};
let mode, sample, round, report, generation = 0, dirty = false;
const table = () => sample.claim.bundle.current;
const answer = yes => mode === 'form' ? (yes ? '东馆' : '西馆') :
  mode === 'studio' ? (yes ? '听见' : '没听见') : truth(yes);
const row = i => mode === 'custom' ? rowName(table(),i) : table().rows[i].label;

function sequence(word, at = -2) {
  const path = page('span','steps');
  if (!word.length) path.append('没有事件');
  word.forEach((event,i) => {
    if (i) path.append(el('i','→'));
    path.append(el(i === at || i === at+1 ? 'mark' : 'span',event));
  });
  return path;
}

function original() {
  const t = table(), {pairs} = conflicts(t);
  $('old').replaceChildren();
  if (mode === 'custom') {
    $('old').append(el('strong',sample.claim.sentence),el('p',t.observer + '　' + t.scope));
    $('old').append(page('div','scroll',grid(['编号与情形',...labels(t),'结果'],
      t.rows.map((r,i) => [row(i),...t.columns.map(c => truth(r.values[c.id])), truth(r.answer)]))));
  } else for (const i of pairs[0]) {
    $('old').append(page('div','record',el('small',row(i)),sequence(sample.words[i]),el('strong',answer(t.rows[i].answer))));
  }
  $('constraint').textContent = pairs.length ? row(pairs[0][0]) + '和' + row(pairs[0][1]) +
    '的旧读数完全相同，答案相反。只把旧条件换个写法，分不开它们。' :
    '旧表没有同读异答。若只因找不到短句，不能推断缺了读数。';
}

function proposal() {
  const {probe,candidates} = report;
  const head = $('proposal');
  head.replaceChildren();
  $('options').replaceChildren();
  if (!probe) {
    head.append(el('h2', candidates.length ? '哪些问题还值得问？' : '先停在这里'),el('p',verdict(table(),report)));
    for (const atom of candidates) head.append(el('p',title(atom)));
    return;
  }
  head.append(el('h2','只换第 ' + (probe.at+1) + ' 和第 ' + (probe.at+2) + ' 步，会怎样？'),
    page('div','record',el('small','改' + row(probe.row)),sequence(probe.word,probe.at),el('strong','？')));
  if (mode !== 'form') head.append(el('small','以下预测假定这两步可以单独交换，并且原来的各项读数都不变。请先核实现实中是否做得到。'));
  const votes = probe.votes;
  for (const yes of [false,true]) {
    const side = votes.flatMap((vote,i) => vote.answer === yes ? [i] : []);
    const box = page('section',yes ? 'target' : 'source',
      el('h2','预计' + (mode === 'form' ? '读出' : mode === 'custom' ? '答' : '') + answer(yes)));
    for (const i of side) {
      const atom = candidates[i];
      const short = mode === 'form' ? (atom.kind === 'first' ? '看哪一馆先出现' : '看哪一馆最后出现') : title(atom) + '？答' + truth(readAtom(atom,probe.word));
      box.append(el('p',short + '，这次就和' + row(votes[i].witness) + '同读。'));
    }
    $('options').append(box);
  }
}

function detail() {
  const t = table();
  $('count').textContent = '为什么留下这 ' + report.candidates.length + ' 项？逐一看试过的 ' + report.tests.length + ' 项';
  $('why').hidden = !report.tests.length;
  $('tests').replaceChildren(grid(['新问法','核对结果'],report.tests.map(test => [title(test.atom),testResult(t,test)])));
  $('facts').replaceChildren(grid(['情形',...labels(t),'结果之前的经过','结果'],
    t.rows.map((r,i) => [row(i),...t.columns.map(c => truth(r.values[c.id])),
      sample.words[i].map(quote).join(' → ') || '没有事件',truth(r.answer)])));
}

function handoff() {
  const list = report.candidates, choice = $('choice');
  const select = el('select',...list.map((atom,i) => new Option(title(atom),String(i))));
  select.id = 'selected';
  choice.replaceChildren();
  if (list.length) choice.append(el('label', list.length > 1 ? '暂选一项试算　' : '补问这一项　',select));
  const update = () => {
    const index = select.selectedIndex;
    let next;
    $('save').hidden = !list.length;
    $('meaning').textContent = !list.length ? '当前没有可以单独补入的条件。' : list.length > 1 ?
      '还有其他问法也能分开旧冲突。这里只把选中这一项写成新列。' :
      '这一项能分开已知冲突。原句是否成立，仍要回到原句核对。';
    if (list.length) {
      try { next = extend(sample.claim,sample.words,list[index]); }
      catch (error) { $('meaning').textContent = error.message; }
    }
    $('sentence').replaceChildren();
    if (next) {
      const {proposal,reverse,result,alone} = asSentence(next,list[index]);
      const good = result.kind === 'holds';
      $('sentence').append(el('small','另试一句。只凭新条件能判结果吗？' + (reverse ? '这句把新列取反，补列单句仍用原方向。' : '')),
        el('div',proposal.sentence),
        el('p',good ? '这句话在本表逐行成立，换了材料仍需核对。' :
          '反例见' + row(table().rows.findIndex(v => v.id === result.counterexamples[0])) + '。' + row(alone[0]) + '和' + row(alone[1]) + '在这一项上相同，结果却相反。单看这一项仍不够。'));
      if (good) {
        const button = el('button','另存这句新判断');
        button.id = 'save-sentence';
        button.onclick = () => save(serializeClaim(proposal),'proposed.json');
        $('sentence').append(button);
      }
    }
    $('save').disabled = !next;
    $('save').onclick = next ? () => save(serializeClaim(next),'extended.json') : null;
    $('text').onclick = () => save(traceNote(sample,next ? index : -1,$('intro').textContent +
      (round ? '\n' + round.summary : '')),'checks.txt');
  };
  select.onchange = update;
  update();
  $('original').onclick = () => save(serializeClaim(sample.claim),'original.json');
}

// The two form readers or the later studio record are independent inputs.
// Never turn a vote or a hypothetical exchange into an observed answer.
function reveal() {
  const {probe,candidates} = report;
  const host = $('outcome');
  const trial = exchangeNote(table(),report);
  if (mode === 'studio') {
    const later = studioExample(true);
    const r = diagnose(later.claim.bundle.current,later.words);
    const lines = candidates.map(atom => {
      const check = r.tests.find(t => title(t.atom) === title(atom));
      return title(atom) + '　' + testResult(later.claim.bundle.current,check) + '。';
    });
    const summary = '第十次改选了备用轨，和上面建议的换法不同。这里另用第十次的旧结果与构造的动作记录核对。';
    host.replaceChildren(el('h2','第十次，牌子又举起来了'),el('p',summary),...lines.map(line => el('p',line)));
    finish(later,{summary:trial + '\n' + summary + '\n' + lines.join('\n')});
    return;
  }
  const runs = runReaders(probe,candidates);
  const summary = [trial,'两份起始表单和一次对调以外，另查长度二至六、两馆都出现的全部 111 种填法。'];
  const cards = runs.map(({label,answer:yes,results},i) => {
    const text = label + '，读出' + answer(yes);
    const card = page('section',i ? 'target' : 'source',el('h2',text));
    summary.push(text + '。');
    results.forEach((result,j) => {
      const line = title(candidates[j]) + '　' + result.right + ' 对，' + result.wrong + ' 错，' + result.unknown + ' 未定。';
      summary.push(line);
      card.append(el('p',(candidates[j].kind === 'first' ? '看首次' : '看末次') + '　' +
        result.right + ' 对，' + result.wrong + ' 错，' + result.unknown + ' 未定'));
      if (result.firstError) {
        const {word,expected,actual} = result.firstError;
        card.append(el('small','例如 ' + word.join(' → ') + '。这项预计' + answer(expected) + '，本机读出' + answer(actual) + '。'));
      }
    });
    return card;
  });
  const choose = el('select',...runs.map(({label},i) => new Option(label,String(i))));
  choose.id = 'reader';
  host.replaceChildren(el('h2','同一张表，两个程序怎么读？'),el('p',summary[1]),page('div','pair',...cards),
    el('details',el('summary','本机实际跑了哪两行？'),
      el('p','把每一项都按原顺序放进名为“馆”的查询参数 params。只在本机内存中读，不发送请求。'),
      el('pre',"params.get('馆')\nnew Map(params).get('馆')")),
    el('label','选一种读法，接着核对　',choose));
  choose.onchange = () => {
    const run = runs[choose.selectedIndex];
    finish(run.sample,{summary:summary.join('\n') + '\n本次选用' + run.label + '。'});
  };
  choose.onchange();
}

function finish(next, observation) {
  round = observation;
  sample = next;
  report = diagnose(table(),sample.words);
  $('action').hidden = true;
  $('after').replaceChildren(el('small','以上是追加前的预测和这次核对。下面把新记录也算进去。'), el('strong',verdict(table(),report)), ...report.candidates.map(atom => el('p',title(atom))));
  detail();
  handoff();
}

function analyze() {
  round = null;
  report = diagnose(table(),sample.words);
  $('outcome').replaceChildren();
  $('after').replaceChildren();
  proposal();
  detail();
  handoff();
  $('action').hidden = mode === 'custom' || !report.probe;
  $('run').textContent = mode === 'studio' ? '另看旧例的第十次' : '让本机分别读一次';
  $('hint').textContent = mode === 'studio' ? '第十次是事后构造的另一件事。' : '实际运行两种读法，全程留在本机。';
  $('work').hidden = false;
}

function start(kind,input) {
  generation++;
  mode = kind;
  sample = input;
  dirty = false;
  const custom = mode === 'custom', studio = mode === 'studio';
  $('headline').textContent = custom ? '原来的条件，漏掉了什么？' : studio ? '同样的读数，为什么没听见？' : '两馆都填过，怎么读出了不同的馆？';
  $('intro').textContent = custom ? '只从你给的事前记录里找一项能分开冲突的新条件。不能凭这张表证明它是原因。' :
    studio ? '旧表只记主轨和备用轨有没有声、选了哪一轨。这里给九次试播另编了推杆和牌子的动作，用来检验两种都说得通的解释。' :
    '一张表可以多次填“馆”。旧表只记填没填过东馆、西馆。下面两份填过的馆完全相同，本机的两种读法在每份上都同答。';
  for (const id of ['form','studio','open']) $(id).setAttribute('aria-pressed',String(id === (custom ? 'open' : mode)));
  for (const box of document.querySelectorAll('details')) box.open = false;
  for (const id of ['error','invalid']) $(id).replaceChildren();
  $('edit').hidden = !custom;
  $('adapt').hidden = custom;
  $('work').hidden = true;
  original();
  if (!custom) analyze();
  else {
    $('events').value = eventText(table());
    $('edit').hidden = !conflicts(table()).pairs.length;
  }
}
const leave = () => !dirty || window.confirm('换材料会清空手填记录。要保留时请先复制或下载正文。继续吗？');
$('form').onclick = () => { if (leave()) start('form',formExample()); };
$('studio').onclick = () => { if (leave()) start('studio',studioExample()); };
$('run').onclick = () => {
  reveal();
  $('outcome').scrollIntoView({block:'nearest'});
};
$('adapt').onclick = () => {
  const copy = structuredClone(sample);
  start('custom',copy);
  $('intro').textContent = '沿用示例的旧读数和答案，下面的经过可以改写。改后的判断只适用于这份试想。';
  $('events').value = eventText(table(),copy.words);
  $('events').focus();
};
$('open').onclick = () => $('file').click();
$('file').onchange = async () => {
  const file = $('file').files[0];
  $('file').value = '';
  if (!file) return;
  const job = ++generation;
  try {
    if (file.size > maxBytes) throw new Error('文件不能超过 1 MiB。');
    const text = new TextDecoder('utf-8',{fatal:true}).decode(await file.arrayBuffer());
    if (generation !== job) return;
    const claim = parseClaimRecord(text);
    if (claim.bundle.schema !== schema || claim.bundle.current.columns.length > 3) throw new Error('请用一至三列旧条件的真假表单句。');
    const missing = conflicts(claim.bundle.current);
    if (missing.ignored.length) throw new Error('请先补齐以下各行的读数和结果 ' + missing.ignored.join('、') + '。');
    if (leave()) start('custom',{claim});
  } catch (error) {
    if (generation === job) $('error').textContent = '没有更换材料。' + error.message;
  }
};
$('events').oninput = () => {
  generation++;
  dirty = true;
  $('work').hidden = true;
  $('invalid').replaceChildren();
};
$('clear').onclick = () => {
  if (!leave()) return;
  $('events').value = eventText(table());
  $('events').oninput();
  dirty = false;
};
$('find').onclick = () => {
  try {
    sample.words = parseEvents(table(),$('events').value);
    $('invalid').replaceChildren();
    analyze();
  } catch (error) {
    $('work').hidden = true;
    $('invalid').textContent = error.message;
  }
};
window.addEventListener('beforeunload',e => { if (dirty) { e.preventDefault(); e.returnValue = true; } });
if (location.hash === '#studio') start('studio',studioExample());
else start('form',formExample());
