// One wasm invocation reads the entire source and checks both native editions.
// Browser code carries no second grammar or fallback judgment.
export async function reader(bytes) {
  const {instance:{exports:api}}=await WebAssembly.instantiate(bytes);
  const decoder=new TextDecoder('utf-8',{fatal:true});
  return source=>{
    const input=new TextEncoder().encode(source);
    if(input.length>16384) throw new Error('每篇至多 16 KiB。请分篇核对。');
    api.art_begin();
    for(const b of input) api.art_push_byte(b);
    const n=api.art_verify();
    const fields=decoder.decode(new Uint8Array(api.memory.buffer,api.art_result_ptr(),n)).split('\0');
    if(fields[0]==='error') throw new Error(fields[1]);
    const [status,zh,en,face,root,...lines]=fields;
    if(status!=='ok'||!root||!lines.length||lines.length%3) throw new Error('未取得完整核验结果。');
    const readings=[];
    for(let i=0;i<lines.length;i+=3) readings.push({sentence:Number(lines[i]),title:lines[i+1],detail:lines[i+2]});
    return {source,zh,en,face,root,readings};
  };
}

const marker='; 原文　';
// Include the editable sentences as ordinary native comments. When reopening,
// regenerate and compare the entire operative file, including its proofs.
export function manuscript({source,zh}){
  return source.replace(/\r\n?/g,'\n').split('\n').map(s=>marker+s+'\n').join('')+zh;
}

export function reopen(file,check){
  if(!file.startsWith(marker)) throw new Error('请选有原文的本页换手稿。');
  const rows=file.split('\n');
  let n=0;
  while(rows[n]?.startsWith(marker)) n++;
  const page=check(rows.slice(0,n).map(line=>line.slice(marker.length)).join('\n'));
  if(manuscript(page)!==file) throw new Error('由原文重写的声明或证明与所交原生稿不同。请核对两稿。');
  return page;
}

export function comparison(a,b){
  if(a.face!==b.face) return '两篇的公开内容有别。请对照定义和所问的次序。';
  if(a.root!==b.root) return '公开内容相同，证明或内部内容有别。';
  const result=a.zh===b.zh ? '两篇生成的原生正文逐字相同，含证明。' : '核对后的陈述与证明相同，原生写法有别。';
  return a.source===b.source?result:result+'原文有别，续写前请核对用字和读法。';
}

// Keep the source of the language extensions. A receipt by itself does not
// tell the next reader which words the author chose to bind to the rules.
export function continueBook(page,chapter,check){
  if(!page?.source) throw new Error('请先核对上篇或接入换手稿，再接续篇。');
  if(!chapter.trimStart().startsWith('续篇曰')) throw new Error('新篇请以「续篇曰某。」起笔。');
  const next=check(page.source.trimEnd()+'\n\n'+chapter);
  if(!next.zh.startsWith(page.zh)||!next.face.startsWith(page.face+'\n')||!next.root.startsWith(page.root+'\n')){
    throw new Error('重读后前篇的声明或证明有变，未接入。');
  }
  return next;
}
