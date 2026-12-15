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
    pass:"receipts",penalty:1,task:"A",adaptive:"adaptive",letter:"240",world:1})){
  get(id).value=value
}
const scope=vm.createContext({assert,document:{getElementById:get}})
vm.runInContext(script[1][1],scope)
vm.runInContext(`
for (const n of [0,1,2,3]){
 panel(n)
 for(const i of [0,1,2,3])assert.equal(byId("p"+i).hidden,n!==i)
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
console.log('Offline exhibit: 24 renamings, 455 budget settings, 54 consent cases and 8 futures')
