"use strict";
(() => {
  const fields = ["a0","b0","a1","b1","answerKey"];
  const shape = p=>"("+p.join(", ")+")";
  const same = (p,q)=>p[0]===q[0] && p[1]===q[1];
  const diff = (p,q)=>p.map((x,j)=>Math.abs(x-q[j]));
  const distance = (p,q)=>(p[0]-q[0])**2+(p[1]-q[1])**2;
  let row, places, best, currentRule;

  function settings() {
    const {q,actions,letters,i}=row;
    const [a,b,c]=actions;
    const rel=j=>diff(q[6],q[7+j]);
    const av=diff(q[0],q[1+a]), bv=diff(q[3],q[5-b]);
    const takeB=[0,1].map(j=>distance(rel(j),bv)<distance(rel(j),av));
    const list=[];
    for(let k=-14;k<=14;k+=2) {
      for(let offset=-128;offset<=128;offset++) {
        const bit=([x,y])=>17*(x-11)+k*(y-11)>=offset;
        const answer=(left,right)=>Number(bit(left)!==bit(right));
        if(!actions.every((picked,j)=>answer(q[j*3],q[j*3+1+picked])===letters[j])) continue;
        const other=answer(q[3],q[5-b]);
        const [l,r]=takeB.map(use=>use?other:letters[0]);
        const moved=(l===r?i%2:r)!==c;
        const direct=answer(q[6],q[8-c])===1;
        list.push({k,offset,answer,moved,direct,helps:moved && direct,id:(k/2+7)*257+offset+128});
      }
    }
    if(list.length!==row.n || list.filter(h=>h.helps).length!==row.potential)
      throw Error("Reconstructed local outcomes do not match the archived counts");
    return list;
  }

  function guess(rule,h) {
    return Array.isArray(rule) ? h.answer(rule[0],rule[1])===rule[2] : Boolean(rule);
  }

  function oldPair() {
    let score=-1, winner;
    const {q}=row;
    for(let a=0;a<9;a++) for(let b=a+1;b<9;b++) {
      for(const trigger of [0,1]) {
        const rule=[q[a],q[b],trigger];
        const n=places.reduce((t,s)=>t+Number(guess(rule,s)===s.helps),0);
        if(n>score) { score=n; winner=rule; }
      }
    }
    return {score,rule:winner};
  }

  function draw(source="user") {
    const [a,b,c,d]=fields.slice(0,4).map(id=>Number(by(id).value));
    const want=by("answerKey").value;
    const asking=want==="0" || want==="1";
    const rule=asking ? [[a,b],[c,d],Number(want)] : want==="switch";
    fields.slice(0,4).forEach(id=>by(id).disabled=!asking);
    const old = item=>row.q.some(q=>same(q,item));
    const subtitle = {best:"核查者看过所有结果，选出原题里最好的一对。",learned:"这是练习中学到的办法。",user:"",abstain:""};
    let instruction="学习者在练习中找不到判准的题，保留原选法。以下按不改的后果算。";
    if(source!=="abstain") instruction=rule?"B 每次都换题。试试要多作几次无益的改动。":"B 每次都保留。试试会错过几次机会。";
    if(asking) {
      const [x,y,t]=rule;
      const count=Number(!old(x))+Number(!old(y));
      const status= same(x,y)?"两边一样，只能收到 0。" : count===0?"两道都是旧题。":count===1?"这里拼出了一道新题。":"这里拼出了两道新题，超出了练习者的权限。";
      instruction=subtitle[source]+shape(x)+" 与 "+shape(y)+(t?" 有异才改。":" 相同才改。")+status;
    }
    text("prompt",instruction);
    let hit=0, missed=0, falseAlarm=0, wrong;
    for(const world of places) {
      const yes=guess(rule,world);
      if(yes && world.helps) hit++;
      if(yes && !world.helps) falseAlarm++;
      if(!yes && world.helps) missed++;
      if(yes!==world.helps && !wrong) wrong=world;
    }
    const n=places.length, correct=n-missed-falseAlarm;
    by("correct").innerHTML=number(correct)+" <em>/ "+number(n)+" 判对</em>";
    by("bar").innerHTML=[["hit",hit],["miss",missed],["false",falseAlarm]].map(([cls,num])=>
      "<span class='"+cls+"' style='width:"+(100*num/n)+"%'></span>").join("");
    text("failures","改对 "+hit+"　漏改 "+missed+"　白改 "+falseAlarm+"　保留得当 "+(correct-hit));
    text("place","旧题最好可判对 "+number(best.score)+" 处。");
    const coordinates=w=>"（"+w.k+"，"+w.offset+"）";
    let conflict;
    if(wrong && correct>0) {
      // Prefer an error with two indistinguishable causes to a merely inverted answer.
      const other=w=>places.find(v=>v.helps!==w.helps && guess(rule,v)===guess(rule,w));
      conflict=other(wrong);
      if(!conflict) {
        const second=places.find(w=>w.helps!==wrong.helps && guess(rule,w)!==w.helps);
        if(second) { wrong=second; conflict=other(second); }
      }
    }
    const s=wrong || places.find(p=>p.helps) || places[0];
    const proof=wrong?"看一处反例。":"全部判对。看一处该改的情形。";
    const received=asking?"新测得 "+s.answer(rule[0],rule[1])+"，":"";
    const change=guess(rule,s)?"你让 B 改问。":"你让 B 保留。";
    const result=(s.moved?"C 会改选，":"C 仍照旧，")+(s.direct?"换另一题能找到差异。":"即使自己换题也没差异。");
    const twin=conflict?"在 "+coordinates(conflict)+(asking?" 收到的四封信":" 收到的三封信")+"完全相同，却"+(conflict.helps?"该改。":"不该改。"):
      correct===0?"这题反过来读就能全对。":"";
    text("inspect",proof+"斜率和截距为 "+coordinates(s)+"。"+received+change+"如果 B 改问，"+result+twin);
    const direct=places.filter(p=>p.direct).length;
    text("control","若在这些地方都试一次，B 一律改问，C 有 "+number(row.potential)+" 处能查出差异。改由 C 直接换题，有 "+number(direct)+" 处。");
    currentRule=rule;
    fourPlaces(rule);
    const actual=places.find(p=>p.id===row.place);
    const [prior,,cost]=row.bill;
    text("priceNew","原来遇到的那一处，B 改问"+(actual.helps?"会有帮助。":"也没有用。")+
         "这份练习在 "+number(row.trained)+" 处重访，另付 "+number(row.trained*prior+cost)+" 次比较。"+
         (row.seed<615300?"此份参与过设计。":"此份取自后续检验。"));
  }

  // Examiner only. These four rows per example are witnesses, not training data.
  function fourPlaces(rule) {
    const first=row.seed===615301 && row.i===536;
    const second=row.seed===615306 && row.i===1460;
    const block=by("four");
    block.hidden=!first && !second;
    if(block.hidden) return;
    const coords=first?[[-14,79],[-10,-128],[8,-89],[14,-6]]:[[-10,-86],[-10,43],[-2,-128],[6,-61]];
    const flip=by("flipReadings").checked;
    const label=(s,[x,y])=> Number(17*(x-11)+s.k*(y-11)>=s.offset) ^ Number(flip && s.helps);
    let parity=Array(9).fill(0), helps=0;
    const action=yes=>yes?"改":"留";
    block.querySelector("tbody").innerHTML=coords.map(([k,c])=>{
      const s=places.find(p=>p.k===k && p.offset===c);
      const bits=row.q.map(item=>label(s,item));
      parity=parity.map((b,j)=>b^bits[j]);
      helps+=Number(s.helps);
      const select=guess(rule,s);
      const values=bits.join("").match(/.{3}/g).join(" ");
      return "<tr><td>"+k+"，"+c+"</td><td>"+values+"</td><td class='"+(select===s.helps?"":"off")+"'>"+
             action(select)+"</td><td>"+action(s.helps)+"</td></tr>";
    }).join("");
    if(new Set(parity).size!==1 || helps!==1) throw Error("Bad witness");
    text("parity","每一列中，1 都出现"+(parity[0]?"奇":"偶")+"数次。任取两列，读数相异的次数必是偶数，相同也是偶数。可这里恰好只该改一次。");
    const [x,y]=row.result.rule;
    const count=z=>places.reduce((n,s)=>n+label(s,z),0);
    if(places.some(s=>(label(s,x)^label(s,y))!==s.answer(x,y))) throw Error("Reply changed");
    text("ends","练习者所问的两道题，在 "+number(places.length)+" 处各有几次读到 1？"+
         shape(x)+" 有 "+number(count(x))+" 次，"+shape(y)+" 有 "+number(count(y))+" 次。");
    const fixed=first?"练习者拼出了固定参照。":"参照原来就在，拼出的是随处境改变的一端。";
    text("whichEnd",flip?"参照换到了另一端。所有比较、回信和改问的后果都不变。这里放宽了判式，翻转由知道结果的核查者来做。":
      "按原判式，"+fixed+"单看比较回信，能认出哪一端是参照吗？");
  }

  function use(rule,origin) {
    if(rule) [...rule[0],...rule[1],rule[2]].forEach((v,j)=>by(fields[j]).value=String(v));
    else by("answerKey").value="keep";
    draw(rule?origin:"abstain");
  }

  function reset() {
    by("flipReadings").checked=false;
    row=ledger.cases[Number(by("which").value)];
    const {q,actions,letters}=row;
    document.querySelector("#items tbody").innerHTML=["A","B","C"].map((label,j)=>{
      const cells=q.slice(j*3,j*3+3).map((p,k)=>"<td class='"+(actions[j]+1===k?"oldChoice":"")+"'>"+shape(p)+"</td>");
      return "<tr><td>"+label+"</td>"+cells.join("")+"<td>"+letters[j]+"</td></tr>";
    }).join("");
    fields.slice(0,4).forEach((id,k)=>{
      const selector=by(id);
      selector.replaceChildren();
      for(const x of [...new Set(q.map(p=>p[k%2]))].sort((x,y)=>x-y)) selector.add(new Option(x,x));
    });
    places=settings();
    best=oldPair();
    if(row.result.rule) {
      const errors=places.filter(h=>guess(row.result.rule,h)!==h.helps).length;
      if(errors!==row.result.wasted+row.result.missed) throw Error("Inconsistent rule");
    }
    use([q[6],q[8-actions[2]],1],"user");
  }
  ledger.cases.forEach((r,i)=>{
    const kind=r.seed<615300?"发现时的例子":"新的组合";
    by("which").add(new Option(r.seed+" · 第 "+r.i+" 号　"+kind,i));
  });
  by("flipReadings").onchange=()=>fourPlaces(currentRule);
  by("which").onchange=reset;
  by("ordinary").onclick=()=>use(best.rule,"best");
  by("selected").onclick=()=>use(row.result.rule,"learned");
  fields.forEach(id=>by(id).onchange=()=>draw());
  reset();
})();
