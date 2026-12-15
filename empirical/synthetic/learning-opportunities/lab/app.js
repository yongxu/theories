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
function navigate() {
  const i=pages.findIndex(p=>"#"+p.id===location.hash);
  show(i<0?0:i);
}
tabs.forEach((b, i) => b.addEventListener("click", () => {
  show(i);
  history.replaceState(null,"","#"+pages[i].id);
}));
window.addEventListener("hashchange",navigate);
navigate();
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

const rules = ["按位置轮换","第一数差大","第一数差小","第二数差大","第二数差小"];
const sites = ["X","Y"];
for (const k of Object.keys(ledger.ceilings)) by("replicate").add(new Option(k,k));
by("replicate").value = "615106";
for (const site of sites) {
  for (const bit of [0,1]) {
    const label = document.createElement("label");
    label.textContent=site+" 地收到 "+bit;
    const select = document.createElement("select");
    select.id=site+bit;
    rules.forEach((r,i)=>select.add(new Option(r,i)));
    label.appendChild(select);
    by("menuControls").appendChild(label);
    select.onchange = drawMenu;
  }
}
const current = ()=>ledger.ceilings[by("replicate").value];
const ix = (a,b)=>Number(a)*5+Number(b);
const value = key=>current().sites[key];
function selectMenu(best=false) {
  for (const site of sites) {
    const {values,policy} = value(site);
    const pos = best ? values.indexOf(Math.max(...values)) : ix(...policy);
    by(site+"0").value=String(Math.floor(pos/5));
    by(site+"1").value=String(pos%5);
  }
  drawMenu();
}
function drawMenu() {
  const {debt,reference} = current();
  const earned = func=>sites.reduce((n,k)=>n+func(value(k),k),0);
  const n=earned(({values},k)=>values[ix(by(k+"0").value,by(k+"1").value)]);
  const total=reference+debt;
  const delta=n-total;
  text("debt","探索时已少得 "+debt+" 次");
  text("surplus",signed(delta));
  by("surplus").className="big "+(delta<0?"negative":"positive");
  text("math","检验期 "+number(n)+" − 照报 "+number(reference)+" − 探索少得 "+debt+" = "+signed(delta)+"。");
  const best=earned(s=>Math.max(...s.values)), free=earned(s=>s.free);
  const table=[["实际所学",earned(s=>s.values[ix(...s.policy)])],["你的选择",n],["事后选表",best],["逐题任选",free]];
  by("upper").innerHTML=table.map(([label,v])=>"<tr><td>"+label+"</td><td>"+number(v)+"</td><td class='"+(v<total?"negative":"positive")+"'>"+signed(v-total)+"</td></tr>").join("");
  const message=free<total ? "逐题任选还差 "+(total-free)+" 次才打平。" : "逐题任选可以反超 "+(free-total)+" 次，但这需要知道未选题的后果。";
  const lead = n===best ? "你已选到两处的最佳表。" : "换成最佳表还能多得 "+(best-n)+" 次。";
  text("capLabel",lead+"用最佳表还差 "+(total-best)+" 次才打平。"+message);
}
by("replicate").onchange=()=>selectMenu();
by("bestMenu").onclick=()=>selectMenu(true);
by("resetMenu").onclick=()=>selectMenu();
selectMenu();
