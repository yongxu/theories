import {openActions} from './art_letters.mjs';

// A linked book additionally checks the original writers and the actual
// calls back into the new definitions, together in one fresh store.
// Browser code carries no second grammar or fallback judgment.
export async function reader(bytes) {
  const {instance:{exports:api}}=await WebAssembly.instantiate(bytes);
  const decoder=new TextDecoder('utf-8',{fatal:true});
  function run(source,native){
    const input=new TextEncoder().encode(source);
    if(input.length>(native?1048576:16384)) throw new Error(native?'带原稿的联稿超过 1 MiB。':'每篇至多 16 KiB。请分篇核对。');
    api.art_begin();
    for(const b of input) api.art_push_byte(b);
    if(native&&!api.art_check_native) throw new Error('此版本尚不能核验联稿；wen_art 已归档至 wen/history/wen-skin-art-archive/（refs/salvage/wen-skin-art-pre-archive-20261225），请从保留点重建 wen_art.wasm。');
    const n=native?api.art_check_native():api.art_verify();
    const fields=decoder.decode(new Uint8Array(api.memory.buffer,api.art_result_ptr(),n)).split('\0');
    if(fields[0]==='error') throw new Error(fields[1]);
    return fields;
  }
  function check(source){
    const [status,zh,en,face,root,...lines]=run(source,false);
    if(status!=='ok'||!root||!lines.length||lines.length%3) throw new Error('未取得完整核验结果。');
    const readings=[];
    for(let i=0;i<lines.length;i+=3) readings.push({sentence:Number(lines[i]),title:lines[i+1],detail:lines[i+2]});
    return {source,zh,en,face,root,readings};
  }
  check.native=zh=>{
    const [status,en,face,root]=run(zh,true);
    if(status!=='ok'||!root) throw new Error('未取得完整的联稿核验结果。');
    return {zh,en,face,root};
  };
  return check;
}

const marker='; 原文　';
export const linkedHeader='; 回填联稿\n';
// Include the editable sentences as ordinary native comments. When reopening,
// regenerate and compare the entire operative file, including its proofs.
function editable({source,zh}){
  return source.replace(/\r\n?/g,'\n').split('\n').map(s=>marker+s+'\n').join('')+zh;
}

export function manuscript(page){
  return page.link?.zh ?? editable(page);
}

// Keep the existing chapter receipts separate from the two additional
// units. Every edit and continuation must discharge the same obligations.
export function liftBook(original,check,source){
  const origin=original.replace(/\r\n/g,'\n');
  const {text,skipped,bindings,bridge}=openActions(origin);
  const page=check(source??text);
  const body=linkedHeader+origin+editable(page)+bridge;
  let link;
  try {link=check.native(body);}
  catch(e){
    const at=e.message.match(/核回填(笔稿|词态)([一-鿿]+)/u);
    const where=at?'「'+at[2]+'」的'+at[1]:'';
    throw new Error(where+'回填未通过。请按原来的列名次序检查空位和动作。\n'+e.message);
  }
  // An inductive's tag is its ordinal in the enclosing table (elab.rs).
  // The old vocabulary precedes the new units only in this second store.
  if(link.root.split('\n').length!==page.root.split('\n').length+2) throw new Error('联稿篇数有误。');
  return {...page,origin,link,bindings,skipped};
}

export function reopen(file,check){
  const linked=file.startsWith(linkedHeader);
  const at=linked?file.indexOf(marker):0;
  if(at<0||!file.startsWith(marker,at)) throw new Error('请选有原文的本页换手稿。');
  const rows=file.slice(at).split('\n');
  let n=0;
  while(rows[n]?.startsWith(marker)) n++;
  const source=rows.slice(0,n).map(line=>line.slice(marker.length)).join('\n');
  const page=linked?liftBook(file.slice(linkedHeader.length,at),check,source):check(source);
  if(manuscript(page)!==file) throw new Error('由原文重写的声明或证明与所交原生稿不同。请核对两稿。');
  return page;
}

export function comparison(a,b){
  if(a.origin!==b.origin) return '原词表或固定动作的来处有别。请分别核对回填。';
  if(a.link?.face!==b.link?.face||a.link?.root!==b.link?.root) return '两份联稿的声明或证明有别，需连同回填一起对照。';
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
  const source=page.source.trimEnd()+'\n\n'+chapter;
  const next=page.origin?liftBook(page.origin,check,source):check(source);
  if(!next.zh.startsWith(page.zh)||!next.face.startsWith(page.face+'\n')||!next.root.startsWith(page.root+'\n')){
    throw new Error('重读后前篇的声明或证明有变，未接入。');
  }
  if(page.origin){
    // Compare only like contexts, including the final substitution proofs.
    for(const key of ['face','root']){
      const prior=page.link[key].split('\n');
      const added=next.link[key].split('\n');
      if(added.at(-1)!==prior.pop()||prior.some((id,i)=>added[i]!==id)){
        throw new Error('联稿中原词表、前篇或回填证明有变，未接入。');
      }
    }
  }
  return next;
}
