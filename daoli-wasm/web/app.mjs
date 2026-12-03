import {examples,stageExamples,stage0OnlyExamples} from './examples.mjs';
const $=s=>document.querySelector(s);const source=$('#source'),output=$('#output'),status=$('#status');
const descriptions={surface:['One expression, three surfaces','Parse, type-check and print through the live core.','daoli-core.wasm','Check expression'],referee:['A witness, checked independently','Find a finite closure violation, then replay its certificate in the separate kernel.','core + kernel WASM','Find & verify'],monitor:['What observation can refute','Monitor the four FB4 observables, or submit a Target C run/monitor request.','daoli-core.wasm','Run monitor'],stage0:['From 文 to executable WASM','Inspect relevance and taint, then compile, instantiate and execute in the worker.','daoli-stage0.wasm','Compile & run']};
let worker,nextId=0,active='surface',last=null,pending=0,timer,debounce;
const drafts=new Map();
function startWorker(){worker=new Worker(new URL('./worker.mjs',import.meta.url),{type:'module'});worker.onmessage=({data})=>{if(data.id!==pending)return;clearTimeout(timer);pending=0;$('#run').disabled=false;$('#stop').hidden=true;status.dataset.error=String(!data.ok||Boolean(data.result?.error));status.textContent=data.ok&&!data.result?.error?'Complete':'Error';if(!data.ok){output.textContent=data.error;return;}last=data.result;const shown={...last};delete shown.wasm;delete shown.certificate;delete shown.goal;output.textContent=JSON.stringify(shown,null,2);$('#summary').hidden=false;$('#summary').textContent=last.result!==undefined?`Result: ${last.result} · ${last.byteLength.toLocaleString()} bytes · 0 imports`:last.kernel?`${last.verdict} · Independent kernel: ${last.kernel.ok?'ACCEPTED':'REJECTED'}`:last.verdict??(last.ok?'Parsed and checked':last.error?.code??'Checked');$('#downloads').hidden=!(last.wasm||last.lean4||last.certificate);$('#download-wasm').hidden=!last.wasm;$('#download-lean').hidden=!last.lean4;$('#download-cert').hidden=!last.certificate;};worker.onerror=e=>{stop(e.message);};}
function stop(message='Stopped. The worker has been reset.'){worker?.terminate();clearTimeout(timer);pending=0;$('#run').disabled=false;$('#stop').hidden=true;status.textContent=message;startWorker();}
function example(){const value=active==='stage0'?stageExamples[$('#example').value]??examples.stage0:examples[active];return typeof value==='string'?value:JSON.stringify(value,null,2);}
function select(tab){clearTimeout(debounce);if(pending)stop();drafts.set(active,source.value);active=tab;last=null;document.querySelectorAll('[role=tab]').forEach(b=>{const selected=b.dataset.tab===tab;b.setAttribute('aria-selected',selected);b.tabIndex=selected?0:-1;});$('#workbench').setAttribute('aria-labelledby',`tab-${tab}`);const [heading,description,engine,run]=descriptions[tab];$('#heading').textContent=heading;$('#description').textContent=description;$('#engine').textContent=engine;$('#run').textContent=run;$('#compiler-label').hidden=tab!=='stage0';$('#example-label').hidden=tab!=='stage0';if(tab==='stage0')syncCompiler();$('#profile-label').hidden=tab!=='stage0';$('#mode-label').hidden=tab!=='referee';source.value=drafts.get(tab)??example();output.textContent='The result will appear here.';$('#summary').hidden=true;$('#downloads').hidden=true;status.textContent='Ready';}
async function run(){if(pending)return;let input;try{input=active==='stage0'?source.value:JSON.parse(source.value);}catch(e){status.textContent='Input error';status.dataset.error='true';output.textContent=e.message;return;}
 last=null;$('#downloads').hidden=true;$('#summary').hidden=true;status.textContent='Working locally…';status.dataset.error='false';$('#run').disabled=true;$('#stop').hidden=false;pending=++nextId;worker.postMessage({id:pending,tab:active==='referee'?$('#referee-mode').value:active,input,compiler:$('#compiler').value,profile:$('#profile').value});timer=setTimeout(()=>stop('Time budget reached. Worker reset.'),30000);}
for(const n of Object.keys(stageExamples)){const o=document.createElement('option');o.value=n;o.textContent=n;$('#example').append(o);}
document.querySelectorAll('[role=tab]').forEach((b,i,all)=>{b.onclick=()=>select(b.dataset.tab);b.onkeydown=e=>{if(e.key==='ArrowRight'||e.key==='ArrowLeft'){e.preventDefault();const j=(i+(e.key==='ArrowRight'?1:-1)+all.length)%all.length;all[j].focus();select(all[j].dataset.tab);}};});
function syncCompiler(){
 const selfHosted=$('#compiler').value==='stage2';
 $('#engine').textContent=selfHosted?'wen-stage2.wasm':'daoli-stage0.wasm';
 $('#profile').disabled=selfHosted;
 if(selfHosted)$('#profile').value='mvp';
 const picker=$('#example');
 const previous=picker.value;
 for(const option of picker.options)option.disabled=selfHosted&&stage0OnlyExamples.has(option.value);
 if(selfHosted&&stage0OnlyExamples.has(previous)){
  picker.value='Finite closure check';
  if(source.value===stageExamples[previous])source.value=stageExamples[picker.value];
 }
}
$('#compiler').onchange=()=>{
 if(pending)stop();
 syncCompiler();
 last=null;
 $('#downloads').hidden=true;
 $('#summary').hidden=true;
 output.textContent='The result will appear here.';
 status.textContent='Ready';
};
fetch('./dist/manifest.json').then(r=>r.ok?r.json():{}).then(manifest=>{
 $('#compiler option[value="stage2"]').disabled=!manifest['wen-stage2'];
}).catch(()=>{});
$('#run').onclick=run;$('#stop').onclick=()=>stop();$('#reset').onclick=()=>{source.value=example();};$('#example').onchange=()=>{source.value=example();};
$('#referee-mode').onchange=async()=>{source.value=$('#referee-mode').value==='audit'?JSON.stringify(await(await fetch('./audit-example.json')).json(),null,2):JSON.stringify(examples.referee,null,2);};
source.addEventListener('input',()=>{clearTimeout(debounce);if(active==='surface')debounce=setTimeout(run,450);});source.addEventListener('keydown',e=>{if((e.metaKey||e.ctrlKey)&&e.key==='Enter'){e.preventDefault();run();}});
function download(data,name,type){const url=URL.createObjectURL(new Blob([data],{type}));const a=document.createElement('a');a.href=url;a.download=name;a.click();setTimeout(()=>URL.revokeObjectURL(url),1000);}
$('#download-wasm').onclick=()=>last?.wasm&&download(last.wasm,'wen-module.wasm','application/wasm');$('#download-lean').onclick=()=>last?.lean4&&download(last.lean4,'finite_refutation.lean','text/plain');$('#download-cert').onclick=()=>last?.certificate&&download(new Uint8Array(last.certificate),'finite_refutation.dcert','application/octet-stream');
startWorker();source.value=JSON.stringify(examples.surface,null,2);select('surface');
