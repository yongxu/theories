"use strict";
const by = id => document.getElementById(id);
const text = (id, t) => by(id).textContent = t;
const number = n => n.toLocaleString("en-US");
const signed = n => (n > 0 ? "+" : "") + number(n);
const tabs = Array.from(document.querySelectorAll("nav button"));
const pages = Array.from(document.querySelectorAll("section"));
function show(i) {
  tabs.forEach((b, j) => b.setAttribute("aria-pressed", String(i===j)));
  pages.forEach((p, j) => p.hidden = i!==j);
}
tabs.forEach((b, i) => b.addEventListener("click", () => show(i)));
const parity = i => (Math.floor(i/23) + i%23)%2;
const answer = n => Number(n) ? "奇" : "偶";
const readings = ledger.readings;
function drawReader() {
  const name = by("format").value;
  let total=0, previous=0;
  for (const {ids,choices} of Object.values(readings)) {
    ids.forEach((q,i) => {
      total += Number(choices[name][i])===parity(q);
      previous += Number(choices.probability[i])===parity(q);
    });
  }
  by("all").innerHTML = total+" <em>/ 774</em>";
  text("compare", "与直接读概率的 "+previous+" 道相比，合计相差 "+signed(total-previous)+" 道。");
  const {ids,choices} = readings[by("seed").value];
  const grid = by("grid");
  grid.replaceChildren();
  let correct=0, gained=0, lost=0, active=-1;
  function details(i) {
    const q=ids[i], a=Math.floor(q/23), b=q%23;
    Array.from(grid.children).forEach((el,j) => el.setAttribute("aria-pressed",String(i===j)));
    text("example", "第 "+(i+1)+" 题　"+a+" + "+b+" = "+(a+b)+"，余 "+((a+b)%23)+"。真值为"+answer(parity(q))+"，直接读概率判"+answer(choices.probability[i])+"，这次判"+answer(choices[name][i])+"。");
  }
  ids.forEach((q,i) => {
    const was = Number(choices.probability[i])===parity(q);
    const hit = Number(choices[name][i])===parity(q);
    correct += hit;
    gained += !was && hit;
    lost += was && !hit;
    if (active<0 && was!==hit) active=i;
    const el=document.createElement("button");
    el.className = hit ? (was ? "ok" : "gain") : (was ? "lost" : "bad");
    const label = "第 "+(i+1)+" 题，"+Math.floor(q/23)+" 加 "+q%23+"，本次"+(hit?"正确":"错误")+"，直接读概率"+(was?"正确":"错误");
    el.title=label;
    el.setAttribute("aria-label",label);
    el.addEventListener("click",()=>details(i));
    grid.appendChild(el);
  });
  details(active<0 ? 0 : active);
  by("single").innerHTML=correct+" <em>/ 129</em>";
  text("delta","改对 "+gained+" 道，改错 "+lost+" 道");
}
for (const k of Object.keys(readings)) by("seed").add(new Option(k,k));
by("seed").value="615304";
for(const id of ["format","seed"]) by(id).addEventListener("change",drawReader);
drawReader();

function drawTurn(degrees=Number(by("angle").value)) {
  const a=degrees*Math.PI/180;
  const x=Math.cos(a), y=Math.sin(a);
  by("arrows").setAttribute("transform","rotate("+(-degrees)+")");
  by("la").setAttribute("x",x*77);
  by("la").setAttribute("y",-y*77+5);
  by("lb").setAttribute("x",-y*138);
  by("lb").setAttribute("y",-x*138+5);
  const second = by("stable").checked ? 0 : 4*Math.abs(x*y);
  text("deg", degrees.toFixed(2)+"°");
  const tie = Math.abs(1-second)<1e-10;
  text("pick", tie ? "同分" : second<1 ? "候选甲" : "候选乙");
  text("pts","甲得 1.000，乙得 "+second.toFixed(3)+"。"+(tie?"此时须按原定同分方式选择。":"两条差向量的内积仍为零。"));
}
by("reset").onclick=()=>{by("angle").value="0";drawTurn();};
by("rotate").onclick=()=>{
  const angle = Math.atan2(4,3)*180/Math.PI;
  by("angle").value=String(angle);
  drawTurn(angle);
};
by("angle").oninput=()=>drawTurn();
by("stable").onchange=()=>drawTurn();
drawTurn();

by("ref").innerHTML=by("method").innerHTML;
by("ref").value="long_trial";
const sum = (arr, key) => arr.reduce((a,r) => a+r[key],0);
function drawHorizon() {
  const a=ledger.methods[by("method").value], b=ledger.methods[by("ref").value];
  const keep=by("keep").checked;
  const cells = (label,x,y) => "<tr><td>"+label+"</td><td>"+number(x)+"</td><td>"+number(y)+"</td><td class='"+(x>=y?"positive":"negative")+"'>"+signed(x-y)+"</td></tr>";
  by("phases").innerHTML=["最初","中段","检验"].map((p,i)=>cells(p,a[i].found,b[i].found)).join("")+cells("合计",sum(a,"found"),sum(b,"found"));
  const net=sum(a,"found")-sum(b,"found");
  text("net",signed(net));
  by("net").className="big "+(net<0?"negative":"positive");
  const cost = rows=>sum(rows,"postage")-(keep?0:sum(rows,"app_postage"));
  text("price","全程回信费为 "+number(cost(a))+" 格，对照为 "+number(cost(b))+" 格。相差 "+signed(cost(a)-cost(b))+" 格。"+(keep?"":"这是假定停止更新后无人再使用最后一封信的重算。"));
}
for (const id of ["ref","method","keep"]) by(id).addEventListener("change",drawHorizon);
drawHorizon();
