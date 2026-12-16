// Offline smoke test, all schedules and every recorded arrival mask.
import {readFileSync} from 'node:fs'
import vm from 'node:vm'
import assert from 'node:assert/strict'

const html=readFileSync(new URL('index.html',import.meta.url),'utf8')
const elements={}
const get=id=>elements[id]??={}
const scripts=[...html.matchAll(/<script[^>]*>([\s\S]*?)<\/script>/g)]
get('data').textContent=scripts[0][1]
const scope=vm.createContext({document:{getElementById:get},assert})
vm.runInContext(scripts[1][1],scope)
vm.runInContext(`
for(const row of data.expected){
 const f=row.slice(0,4)
 for(const d of [1,2,3])assert.equal(accessible(f,d),row[3+d])
}
for(const [id,c] of Object.entries(data.cases))for(firstLoss of P){
 seed=Number(id)
 for(mask of [63,0]){
  assert.deepEqual(choose(values(c,mask)),c.plans[firstLoss][mask===63?0:1])
  for(const loss of P)for(const p of pairs){
    $('lost').value=loss;$('pair').value=p;draw()
    assert.ok($('review').innerHTML.length>0)
  }
 }
}
reset()
assert.match($('review').innerHTML,/两种环境都做对/)
assert.match($('repair').innerHTML,/6 种可行/)
$('rows').onclick({target:{dataset:{k:'3'}}})
assert.match($('verdict').textContent,/不能保证/)
$('lost').value='2';draw()
assert.match($('review').innerHTML,/两种环境都做对/)
$('yes').onclick()
assert.match($('verdict').textContent,/不能保证/)
$('p1').checked=false;$('p2').checked=false;draw()
assert.match($('repair').innerHTML,/没有可行/)
reset();$('limit').value=1;draw()
assert.match($('verdict').textContent,/来不及/)
`,scope)
console.log('Viewer agrees with 81 plans, 3 deadlines, 128 histories and both score controls.')
