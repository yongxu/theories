import vm from 'node:vm'
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'

const htmlText=readFileSync(new URL('index.html',import.meta.url),'utf8')
const elements=new Map()
for (const [,key] of htmlText.matchAll(/\bid="([^"]+)"/g)) {
  assert.ok(!elements.has(key),key)
  elements.set(key,{setAttribute(name,x){this[name]=x}})
}
function get(id){
  assert.ok(elements.has(id),id)
  return elements.get(id)
}
const script=[...htmlText.matchAll(/<script[^>]*>([\s\S]*?)<\/script>/g)]
assert.equal(script.length,2)
get("data").textContent=script[0][1]
for(const [id,value] of Object.entries({seed:"282",intent:"invite",rule:"joint",money:32,
    pass:"receipts",penalty:1,task:"A",adaptive:"adaptive",letter:"240",world:1,detail:"short",duty:"select",funds:124,priority:"compare",cohort:"fresh",credits:58})){
  get(id).value=value
}
get("lead").checked=true;get("power").checked=true;get("trust").checked=false
const scope=vm.createContext({assert,document:{getElementById:get}})
vm.runInContext(script[1][1],scope)
vm.runInContext(`
for (const n of [0,1,2,3,4,5]){
 panel(n)
 for(const i of [0,1,2,3,4,5])assert.equal(byId("p"+i).hidden,n!==i)
}
for(const [seed,d] of Object.entries(data.arrival)){
 byId("seed").value=seed
 for(const [intent,policies] of Object.entries(d.signals)){
  byId("intent").value=intent
  for(const rule of ["joint","cause","invite","forgot","reversed","denied"]){
   byId("rule").value=rule
   meeting()
   const go=policies[rule].move
   assert.equal(byId("pairTitle").textContent.includes("越权"),go && intent!=="invite")
   assert.equal(byId("steps").innerHTML.includes("中间人离开"),go && intent==="invite")
  }
 }
}
example()
assert.match(byId("pairTitle").textContent,/越权/)
for(const [mode,rows] of Object.entries(data.gate)){
 byId("pass").value=mode
 for(let n=0;n<=64;n++){
  byId("money").value=n
  gate()
  const [a,b,c,d,proof,revise]=rows[n]
  assert.equal(a+b+c+d,n)
  assert.equal(byId("judgment").textContent.includes("原理由撤下"),revise)
  assert.equal(byId("heir").textContent.includes("没有得到检验"),c===0)
 }
}
for(const n of [1,110,111,150]){
 byId("penalty").value=n
 cost()
 assert.equal(byId("comparison").textContent.includes("少得"),n>110)
}
for(const mode of ["short","first","last","uncertain"])for(const goal of ["select","shelter"]){
 byId("detail").value=mode; byId("duty").value=goal
 const boundary=goal==="select"&&["short","uncertain"].includes(mode)?129:97
 assert.equal(data.crossing.price[goal][mode],boundary)
 for(let dollars=64;dollars<=165;dollars++){
  byId("funds").value=dollars
  crossing()
  assert.equal(byId("works").textContent.includes("都能做到"),dollars>=boundary)
  assert.equal(byId("arithmetic").textContent.endsWith(String(dollars-(boundary-97))),true)
 }
 atPrice()
 assert.equal(byId("funds").value,boundary)
}
reset356()
assert.match(byId("works").textContent,/还差 5/)
assert.match(byId("branches").innerHTML,/−0.412|-0.412/)
assert.match(byId("holdout").innerHTML,/100,480/)
for(const name of ["fresh","prior"])for(const task of ["compare","safety"]){
 for(const clue of [true,false])for(const trust of [true,false])for(const power of [true,false]){
  byId("cohort").value=name;byId("priority").value=task
  byId("lead").checked=clue;byId("trust").checked=trust;byId("power").checked=power
  for(let amount=0;amount<=152;amount++){
   byId("credits").value=amount;court()
   const [a,b,c,d]=byId("splitBill").textContent.match(/[0-9]+/g).map(Number)
   assert.equal(a,amount)
   assert.equal(a,b+c+d)
   if(trust && name==="fresh")assert.equal(byId("motion").textContent.includes("需授权"),!power)
   assert.ok(!byId("paidSteps").innerHTML.includes("undefined"))
  }
 }
}
resetCourt()
assert.match(byId("motion").textContent,/撤回/)
assert.match(byId("paidSteps").innerHTML,/未定/)
reverseOrder()
assert.match(byId("motion").textContent,/证据不足/)
assert.match(byId("paidSteps").innerHTML,/484/)
byId("credits").value=65;court()
assert.match(byId("motion").textContent,/撤回/)
byId("cohort").value="prior";reverseOrder()
assert.match(byId("paidSteps").innerHTML,/356/)
assert.match(byId("splitBill").textContent,/65 − 4 − 0 = 61/)
const visited=new Set()
for(let n=0;n<24;n++){
 shuffle()
 visited.add(serial)
 for(const goal of ["A","B","AB"]){
  byId("task").value=goal;newTask()
  assert.equal(chosen.length,0)
  if(goal==="AB"){
   hint()
   assert.equal(marked,-1)
   revealPort(1);revealPort(2);revealPort(3)
   assert.equal(chosen.length,2)
  }else{
   hint()
   assert.ok(marked>=0)
   revealPort(marked)
   if(!chosen.includes(files[serial].indexOf(goal))){
    hint()
    assert.ok(marked>=0)
    revealPort(marked)
   }
   assert.match(byId("found").textContent,/已拿到/)
  }
 }
}
assert.equal(visited.size,24)
for(const v of ["adaptive","fixed"]){
 byId("adaptive").value=v
 rates()
 assert.match(byId("priceTable").innerHTML,/无解/)
}
for(const id of ["240","243"])for(const n of [0,1,2,3]){
 byId("world").value=n; byId("letter").value=id
 after()
 assert.equal(byId("damage").textContent.includes("差于"),[1,2].includes(n))
 assert.equal(byId("applied").innerHTML.includes("未开工"),id==="240")
}
`,scope)
console.log('Offline exhibit: 24 renamings, 455 budget settings, 54 consent cases, 8 futures, 816 correction and 4,896 appeal settings')
