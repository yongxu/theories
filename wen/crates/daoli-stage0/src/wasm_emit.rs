//! Direct deterministic binary emitter. Native CFG dispatch plus heap continuation frames.
//! No WAT compiler, binary template, host import or package dependency.
use alloc::{ vec,vec::Vec };
#[path="nat_emit.rs"] mod nat;
use crate::{ anf::{ AnfModule,Op },Result };
#[derive(Clone,Copy,Debug,Default,PartialEq,Eq)]
pub enum WasmProfile {
    #[default]Mvp,TailCall
}
fn u(out:&mut Vec<u8>,mut n:u32) {
    loop {
        let b=(n&127)as u8;
        n>>=7;
        out.push(b|if n==0 {
            0
        }
        else {
            128
        });
        if n==0 {
            break
        }
    }
}
fn s(out:&mut Vec<u8>,mut n:i64) {
    loop {
        let b=(n&127)as u8;
        n>>=7;
        let done=(n==0&&b&64==0)||(n== -1&&b&64!=0);
        out.push(b|if done {
            0
        }
        else {
            128
        });
        if done {
            break
        }
    }
}
fn name(out:&mut Vec<u8>,n:&str) {
    u(out,n.len()as u32);
    out.extend(n.as_bytes());
}
fn section(out:&mut Vec<u8>,id:u8,b:Vec<u8>) {
    out.push(id);
    u(out,b.len()as u32);
    out.extend(b)
}
#[derive(Default)]
struct Code(Vec<u8>);
impl Code {
    fn op(&mut self,b:u8)->&mut Self {
        self.0.push(b);
        self
    }
    fn imm(&mut self,n:u32)->&mut Self {
        u(&mut self.0,n);
        self
    }
    fn i(&mut self,n:u32)->&mut Self {
        self.op(0x41);
        s(&mut self.0,n as i32 as i64);
        self
    }
    fn j(&mut self,n:i64)->&mut Self {
        self.op(0x42);
        s(&mut self.0,n);
        self
    }
    fn get(&mut self,n:u32)->&mut Self {
        self.op(0x20).imm(n)
    }
    fn set(&mut self,n:u32)->&mut Self {
        self.op(0x21).imm(n)
    }
    fn tee(&mut self,n:u32)->&mut Self {
        self.op(0x22).imm(n)
    }
    fn gg(&mut self,n:u32)->&mut Self {
        self.op(0x23).imm(n)
    }
    fn gs(&mut self,n:u32)->&mut Self {
        self.op(0x24).imm(n)
    }
    fn call(&mut self,n:u32)->&mut Self {
        self.op(0x10).imm(n)
    }
    fn br(&mut self,n:u32)->&mut Self {
        self.op(0x0c).imm(n)
    }
    fn br_if(&mut self,n:u32)->&mut Self {
        self.op(0x0d).imm(n)
    }
    fn block(&mut self)->&mut Self {
        self.op(2).op(0x40)
    }
    fn loop_(&mut self)->&mut Self {
        self.op(3).op(0x40)
    }
    fn if_(&mut self)->&mut Self {
        self.op(4).op(0x40)
    }
    fn else_(&mut self)->&mut Self {
        self.op(5)
    }
    fn end(&mut self)->&mut Self {
        self.op(11)
    }
    fn ld(&mut self,off:u32)->&mut Self {
        self.op(0x28).imm(2).imm(off)
    }
    fn st(&mut self,off:u32)->&mut Self {
        self.op(0x36).imm(2).imm(off)
    }
    fn ld8(&mut self,off:u32)->&mut Self {
        self.op(0x2d).imm(0).imm(off)
    }
    fn st8(&mut self,off:u32)->&mut Self {
        self.op(0x3a).imm(0).imm(off)
    }
    fn ld64(&mut self,off:u32)->&mut Self {
        self.op(0x29).imm(3).imm(off)
    }
    fn st64(&mut self,off:u32)->&mut Self {
        self.op(0x37).imm(3).imm(off)
    }
    fn r(&mut self,r:u32)->&mut Self {
        self.gg(3).ld(12+r*4)
    }
    fn scalar(&mut self,r:u32)->&mut Self {
        self.r(r).ld64(8)
    }
    fn checked_u32(&mut self, reg:u32)->&mut Self {
        self.scalar(reg).j(u32::MAX as i64).op(0x56).if_().op(0).end();
        self.scalar(reg).op(0xa7)
    }
    fn dest(&mut self,r:u32)->&mut Self {
        self.gg(3).i(12+r*4).op(0x6a)
    }
    fn fail(&mut self)->&mut Self {
        self.i(1).gs(2)
    }
    fn alloc(&mut self,n:u32)->&mut Self {
        self.i(n).i(0).call(0)
    }
    fn ret_zero_if_failed(&mut self)->&mut Self {
        self.gg(2).if_().i(0).op(0x0f).end()
    }
}
struct Func {
    params:Vec<u8>,result:Vec<u8>,locals:Vec<(u32,u8)>,code:Code
}
fn fun(p:&[u8],r:&[u8],locals:u32,code:Code)->Func {
    Func {
        params:p.to_vec(),result:r.to_vec(),locals:if locals==0 {
            vec![]
        }
        else {
            vec![(locals,0x7f)]
        },code
    }
}
fn data_obj(data:&mut Vec<u8>,kind:u32,tag:u32,ptrs:&[u32],raw:&[u8])->Result<u32> {
    while data.len()%8!=0 {
        data.push(0)
    }
    let at=data.len()as u32;
    let words=(8+ptrs.len()*4+raw.len()).div_ceil(4);
    if words>65535||ptrs.len()>65535 {
        return Err("E-LIMIT:OBJECT")
    }
    data.extend(((kind<<28)|(tag<<16)|ptrs.len()as u32).to_le_bytes());
    data.extend(((words as u32)<<16).to_le_bytes());
    for p in ptrs {
        data.extend(p.to_le_bytes())
    }
    data.extend(raw);
    while data.len()<at as usize+words*4 {
        data.push(0)
    }
    Ok(at)
}
fn allocator(sbase:u32)->Func {
    // len, arena; locals old=2,end=3, page=4; wide end=5.
    let mut c=Code::default();
    c.get(1).if_().gg(0).set(2).else_().gg(1).set(2).end();
    c.get(2).op(0xad).get(0).op(0xad).op(0x7c).j(7).op(0x7c).j(-8).op(0x83).tee(5).j(64*1024*1024).op(0x56).if_().fail().i(0).op(0x0f).end();
    c.get(5).op(0xa7).set(3);
    c.get(1).get(3).i(sbase).op(0x4b).op(0x71).if_().fail().i(0).op(0x0f).end();
    c.get(3).i(65535).op(0x6a).i(16).op(0x76).set(4);
    c.get(4).op(0x3f).op(0).op(0x4b).if_();
    c.get(4).op(0x3f).op(0).op(0x6b).op(0x40).op(0).i(u32::MAX).op(0x46).if_().fail().i(0).op(0x0f).end().end();
    c.get(1).if_().get(3).gs(0).else_().get(3).gs(1).end().get(2).end();
    let mut f=fun(&[0x7f,0x7f],&[0x7f],3,c);
    f.locals.push((1,0x7e));
    f
}
fn boxer(small_scalars:u32)->Func {
    let mut c=Code::default();
    // Boxed scalars are immutable. Byte loads and predicates can reuse these
    // canonical objects while mutable byte-string evaluations stay distinct.
    c.get(0).j(255).op(0x58).if_().get(0).op(0xa7).i(4).op(0x74).i(small_scalars).op(0x6a).op(0x0f).end();
    c.alloc(16).set(1).ret_zero_if_failed();
    c.get(1).i(3<<28).st(0).get(1).i(4<<16).st(4).get(1).get(0).st64(8).get(1).end();
    fun(&[0x7e],&[0x7f],1,c)
}
fn bytes_new()->Func {
    let mut c=Code::default();
    c.get(0).i(262128).op(0x4b).if_().fail().i(0).op(0x0f).end();
    c.get(0).i(15).op(0x6a).i(!3).op(0x71).tee(2).i(0).call(0).set(1).ret_zero_if_failed();
    c.get(1).i(4<<28).st(0).get(1).get(2).i(14).op(0x74).st(4).get(1).get(0).st(8);
    c.i(0).set(3).block().loop_().get(3).get(0).op(0x4f).br_if(1).get(1).get(3).op(0x6a).i(0).st8(12).get(3).i(1).op(0x6a).set(3).br(0).end().end().get(1).end();
    fun(&[0x7f],&[0x7f],3,c)
}
fn copy()->Func {
    let mut c=Code::default();
    c.i(0).set(3).block().loop_().get(3).get(2).op(0x4f).br_if(1).get(0).get(3).op(0x6a).get(1).get(3).op(0x6a).ld8(0).st8(0).get(3).i(1).op(0x6a).set(3).br(0).end().end().end();
    fun(&[0x7f,0x7f,0x7f],&[],1,c)
}
// globals 7 map,8 mask,9 queue,10 count,11 source-end. Hash table entries are (source,target).
fn intern(sbase:u32)->Func {
    let mut c=Code::default();
    c.get(0).i(3).op(0x71).i(1).op(0x46).if_().get(0).op(0x0f).end();
    c.get(0).i(sbase).op(0x49).if_().get(0).op(0x0f).end();
    c.get(0).gg(11).op(0x4f).if_().fail().i(0).op(0x0f).end();
    c.get(0).i(3).op(0x76).i(2654435761).op(0x6c).gg(8).op(0x71).set(1);
    c.block().loop_().gg(7).get(1).i(8).op(0x6c).op(0x6a).tee(2).ld(0).tee(3).op(0x45).br_if(1);
    c.get(3).get(0).op(0x46).if_().get(2).ld(4).op(0x0f).end();
    c.get(1).i(1).op(0x6a).gg(8).op(0x71).set(1).br(0).end().end();
    c.get(0).ld(4).i(16).op(0x76).i(4).op(0x6c).tee(4).i(1).call(0).set(5).ret_zero_if_failed();
    c.get(5).get(0).get(4).call(3);
    c.get(2).get(0).st(0).get(2).get(5).st(4);
    c.gg(9).gg(10).i(4).op(0x6c).op(0x6a).get(0).st(0).gg(10).i(1).op(0x6a).gs(10);
    c.get(5).end();
    fun(&[0x7f],&[0x7f],5,c)
}
fn promote(sbase:u32)->Func {
    let mut c=Code::default();
    c.get(0).i(3).op(0x71).i(1).op(0x46).if_().get(0).op(0x0f).end();
    c.get(0).i(sbase).op(0x49).if_().get(0).op(0x0f).end();
    // A leaf has no graph edges. Copy its complete object to Result in one
    // allocation, independent of the amount of temporary Scratch consumed.
    c.get(0).ld(0).i(65535).op(0x71).op(0x45).if_();
    c.get(0).ld(4).i(16).op(0x76).i(4).op(0x6c).tee(4).i(1).call(0).set(6);
    c.gg(2).if_().i(16).op(0x0f).end();
    c.get(6).get(0).get(4).call(3).get(6).op(0x0f).end();
    // locals saved result=1,saved scratch=2,capacity=3,i=4,src=5,dst=6,j=7,root=8,child=9.
    c.gg(0).set(1).gg(1).tee(2).gs(11).i(16).set(3);
    c.block().loop_().get(3).get(2).i(sbase).op(0x6b).i(2).op(0x76).op(0x4f).br_if(1).get(3).i(2).op(0x6c).set(3).br(0).end().end();
    c.get(3).i(12).op(0x6c).i(0).call(0).gs(7);
    c.gg(2).if_().i(16).op(0x0f).end();
    c.get(3).i(1).op(0x6b).gs(8).gg(7).get(3).i(8).op(0x6c).op(0x6a).gs(9).i(0).gs(10);
    c.i(0).set(4).block().loop_().get(4).get(3).op(0x4f).br_if(1).gg(7).get(4).i(8).op(0x6c).op(0x6a).i(0).st(0).get(4).i(1).op(0x6a).set(4).br(0).end().end();
    c.get(0).call(5).set(8).i(0).set(4).block().loop_();
    c.gg(2).br_if(1).get(4).gg(10).op(0x4f).br_if(1);
    c.gg(9).get(4).i(4).op(0x6c).op(0x6a).ld(0).tee(5).call(5).set(6);
    c.i(0).set(7).block().loop_().gg(2).br_if(1).get(7).get(5).ld(0).i(65535).op(0x71).op(0x4f).br_if(1);
    c.get(5).get(7).i(4).op(0x6c).op(0x6a).ld(8).call(5).set(9);
    c.get(6).get(7).i(4).op(0x6c).op(0x6a).get(9).st(8);
    c.get(7).i(1).op(0x6a).set(7).br(0).end().end().get(4).i(1).op(0x6a).set(4).br(0).end().end();
    c.get(2).gs(1).gg(2).if_().get(1).gs(0).i(16).op(0x0f).end().get(8).end();
    fun(&[0x7f],&[0x7f],9,c)
}
fn apply(meta:u32,regs:u32,arg_scratch:u32)->Func {
    let mut c=Code::default();
    let raw=12+regs*4;
    let frame_size=(regs+5)*4;
    // c, argument-register table, argument count, destination, return PC, tail flag.
    c.get(0).ld(0).i(28).op(0x76).tee(6).i(1).op(0x47).get(6).i(2).op(0x47).op(0x71).if_().op(0).end();
    c.get(0).ld(0).i(65535).op(0x71).set(6);
    c.get(0).get(6).i(4).op(0x6c).op(0x6a).ld(8).tee(7).i(16).op(0x6c).i(meta).op(0x6a).set(9);
    c.get(0).get(6).i(4).op(0x6c).op(0x6a).ld(12).set(8);
    c.get(8).get(2).op(0x6a).set(10);
    c.get(9).ld(4).set(19).get(9).ld(8).set(18);
    c.get(10).get(19).op(0x4b).if_().op(0).end();
    c.i(0).set(11).i(0).set(12);
    c.block().loop_().get(12).get(2).op(0x4f).br_if(1);
    c.get(9).ld(12).get(8).op(0x6a).get(12).op(0x6a).ld8(0).get(11).op(0x6a).set(11);
    c.get(12).i(1).op(0x6a).set(12).br(0).end().end();
    // Only partial applications escape. Saturated calls can gather arguments
    // in a shared temporary, including tail calls which overwrite their caller.
    c.get(6).get(11).op(0x6a).set(14);
    c.get(10).get(19).op(0x46).if_().i(arg_scratch).set(13).else_();
    c.get(14).i(4).op(0x6c).i(16).op(0x6a).i(0).call(0).set(13).end();
    c.gg(2).if_().op(0x0f).end();
    c.get(13).get(14).i(2<<28).op(0x72).st(0).get(13).get(14).i(4).op(0x6a).i(16).op(0x74).st(4);
    c.get(13).i(8).op(0x6a).get(0).i(8).op(0x6a).get(6).i(4).op(0x6c).call(3);
    c.get(13).get(14).i(4).op(0x6c).op(0x6a).get(7).st(8).get(13).get(14).i(4).op(0x6c).op(0x6a).get(10).st(12);
    c.get(6).set(14).i(0).set(12);
    c.block().loop_().get(12).get(2).op(0x4f).br_if(1);
    c.get(9).ld(12).get(8).op(0x6a).get(12).op(0x6a).ld8(0).if_();
    c.get(13).get(14).i(4).op(0x6c).op(0x6a).gg(3).get(1).get(12).i(4).op(0x6c).op(0x6a).ld(0).i(4).op(0x6c).op(0x6a).ld(12).st(8);
    c.get(14).i(1).op(0x6a).set(14).end().get(12).i(1).op(0x6a).set(12).br(0).end().end();
    // Unsaturated even if all remaining source parameters are erased: preserve the zero-arg thunk.
    c.get(10).get(19).op(0x49).if_().gg(3).get(3).i(4).op(0x6c).op(0x6a).get(13).st(12).get(4).gs(4).op(0x0f).end();
    c.gg(3).set(20);
    c.get(5).if_().get(20).set(16).else_();
    // Frame pointers never escape into language values. Link returned
    // continuation frames through their former caller slot (offset 8).
    c.gg(15).if_().gg(15).tee(16).ld(8).gs(15).else_();
    c.alloc(frame_size).set(16).gg(2).if_().op(0x0f).end().end();
    c.get(16).i(regs+1).st(0).get(16).i((regs+5)<<16).st(4).get(16).get(20).st(8).get(16).get(4).st(raw).get(16).get(3).st(raw+4).end();
    c.i(0).set(12).get(18).set(14);
    c.block().loop_().get(12).get(19).op(0x4f).br_if(1).i(0).set(15);
    c.get(9).ld(12).get(12).op(0x6a).ld8(0).if_().get(13).get(14).i(4).op(0x6c).op(0x6a).ld(8).set(15).get(14).i(1).op(0x6a).set(14).end();
    c.get(16).get(12).i(4).op(0x6c).op(0x6a).get(15).st(12).get(12).i(1).op(0x6a).set(12).br(0).end().end();
    c.i(0).set(12).block().loop_().get(12).get(18).op(0x4f).br_if(1);
    c.get(16).get(19).get(12).op(0x6a).i(4).op(0x6c).op(0x6a).get(13).get(12).i(4).op(0x6c).op(0x6a).ld(8).st(12);
    c.get(12).i(1).op(0x6a).set(12).br(0).end().end();
    c.get(16).gs(3).get(9).ld(0).gs(4).end();
    fun(&[0x7f;
    6],&[],15,c)
}
fn next(c:&mut Code,pc:u32) {
    c.i(pc).gs(4);
}
fn trap_bounds(c:&mut Code,r:u32,offset:u32) {
    c.r(r).ld(8).get(offset).op(0x4d).if_().op(0).end();
}
fn primitive(c:&mut Code,d:u32,n:&str,a:&[u32])->Result<()> {
    if nat::primitive(c,d,n,a){return Ok(())}
    let small=n.starts_with("i32.");
    let arith=n.strip_prefix("i32.").unwrap_or(n);
    let opcode=match arith {
        "add"=>Some(0x7c),"sub"=>Some(0x7d),"mul"=>Some(0x7e),"div"=>Some(0x80),"rem"=>Some(0x82),"and"=>Some(0x83),"or"=>Some(0x84),"xor"=>Some(0x85),"shl"=>Some(0x86),"shr"=>Some(0x88),"eq"=>Some(0x51),"lt"=>Some(0x54),"le"=>Some(0x58),_=>None
    };
    if let Some(op)=opcode {
        c.dest(d).scalar(a[0]);
        if small {
            c.op(0xa7);
        }
        c.scalar(a[1]);
        if small {
            c.op(0xa7);
        }
        let cmp=matches!(arith,"eq"|"lt"|"le");
        c.op(if small {
            if cmp {
                op-11
            }
            else {
                op-18
            }
        }
        else {
            op
        });
        if cmp||small {
            c.op(0xad);
        }
        c.call(1).st(0);
        return Ok(())
    }
    match n {
        "taint"=> {
            c.dest(d).r(a[1]).st(0);
        },"fin"|"Fin.mk"|"Eq.rec"=> {
            c.dest(d).r(a[0]).st(0);
        }, "False.rec"|"False.elim"=> {
            c.op(0);
        }, "field0"|"field1"=> {
            let slot=if n=="field0" {
                0
            }
            else {
                1
            };
            c.r(a[0]).ld(0).i(65535).op(0x71).i(slot).op(0x4d).if_().op(0).end();
            c.dest(d).r(a[0]).ld(8+slot*4).st(0);
        }, "promote"=> {
            c.dest(d).r(a[0]).call(4).st(0);
        }, "bytes.alloc"=> {
            c.dest(d).scalar(a[0]).op(0xa7).call(2).st(0);
        }, "bytes.len"=> {
            c.dest(d).r(a[0]).ld(8).op(0xad).call(1).st(0);
        }, "vec.new"=> {
            c.scalar(a[0]).op(0xa7).call(2).set(0);
            c.alloc(20).set(1);
            c.gg(2).op(0x45).if_();
            c.get(1).i(1).st(0).get(1).i(5<<16).st(4).get(1).get(0).st(8).get(1).i(0).st(12).dest(d).get(1).st(0).end();
        }, "vec.len"=> {
            c.dest(d).r(a[0]).ld(12).op(0xad).call(1).st(0);
        }, "vec.bytes"=> {
            c.r(a[0]).ld(12).call(2).set(0);
            c.gg(2).op(0x45).if_().get(0).i(12).op(0x6a).r(a[0]).ld(8).i(12).op(0x6a).r(a[0]).ld(12).call(3).dest(d).get(0).st(0).end();
        }, "vec.push"|"vec.append"=> {
            c.r(a[0]).set(0);
            c.get(0).ld(12).set(1);
            if n=="vec.push" {
                c.i(72).scalar(a[1]).op(0xa7).st8(0).i(72).set(4).i(1).set(5);
            }
            else {
                c.r(a[1]).i(12).op(0x6a).set(4).r(a[1]).ld(8).set(5);
            }
            c.get(1).get(5).op(0x6a).set(2);
            c.get(0).ld(8).set(3);
            c.get(2).get(3).ld(8).op(0x4b).if_();
            c.get(3).ld(8).i(2).op(0x6c).set(3);
            c.get(3).get(2).op(0x49).if_().get(2).set(3).end();
            c.get(3).i(262128).op(0x4b).if_().i(262128).set(3).end();
            c.get(2).i(262128).op(0x4b).if_().fail().else_();
            c.get(3).call(2).set(3);
            c.gg(2).op(0x45).if_().get(3).i(12).op(0x6a).get(0).ld(8).i(12).op(0x6a).get(1).call(3);
            // A result builder may never acquire a scratch pointer.
            c.get(0).gg(6).op(0x49).if_().get(3).call(4).set(3).end();
            c.gg(2).op(0x45).if_().get(0).get(3).st(8).end().end().end().end();
            c.gg(2).op(0x45).if_().get(3).i(12).op(0x6a).get(1).op(0x6a).get(4).get(5).call(3).get(0).get(2).st(12).dest(d).get(0).st(0).end();
        }, "bytes.from_buffer"=> {
            c.checked_u32(a[0]).set(0).checked_u32(a[1]).set(1);
            c.get(0).op(0xad).get(1).op(0xad).op(0x7c).op(0x3f).op(0).op(0xad).j(16).op(0x86).op(0x56).if_().op(0).end();
            c.get(1).call(2).set(2);
            c.gg(2).op(0x45).if_().get(2).i(12).op(0x6a).get(0).get(1).call(3).dest(d).get(2).st(0).end();
        }, "bytes.get"=> {
            c.checked_u32(a[1]).set(0);
            trap_bounds(c,a[0],0);
            c.dest(d).r(a[0]).get(0).op(0x6a).ld8(12).op(0xad).call(1).st(0);
        }, "bytes.set"=> {
            c.checked_u32(a[1]).set(0);
            trap_bounds(c,a[0],0);
            c.r(a[0]).gg(6).op(0x49).if_().op(0).end();
            c.r(a[0]).get(0).op(0x6a).scalar(a[2]).op(0xa7).st8(12);
            c.dest(d).r(a[0]).st(0);
        }, "bytes.u32_le"|"bytes.put_u32_le"=> {
            // An offset is a source i64. Check all 64 bits before narrowing,
            // including the four-byte access at the very end of the object.
            c.scalar(a[1]).r(a[0]).ld(8).op(0xad).op(0x56).if_().op(0).end();
            c.scalar(a[1]).op(0xa7).set(0);
            c.get(0).i(4).op(0x6a).r(a[0]).ld(8).op(0x4b).if_().op(0).end();
            if n=="bytes.put_u32_le" {
                c.r(a[0]).gg(6).op(0x49).if_().op(0).end();
                c.r(a[0]).get(0).op(0x6a).scalar(a[2]).op(0xa7).st(12);
                c.dest(d).r(a[0]).st(0);
            } else {
                c.dest(d).r(a[0]).get(0).op(0x6a).ld(12).op(0xad).call(1).st(0);
            }
        }, "bytes.slice"=> {
            c.checked_u32(a[1]).set(0).checked_u32(a[2]).set(1);
            c.get(0).op(0xad).get(1).op(0xad).op(0x7c).r(a[0]).ld(8).op(0xad).op(0x56).if_().op(0).end();
            c.get(1).call(2).set(2);
            c.gg(2).op(0x45).if_().get(2).i(12).op(0x6a).r(a[0]).i(12).op(0x6a).get(0).op(0x6a).get(1).call(3).end();
            c.dest(d).get(2).st(0);
        }, "bytes.concat"=> {
            c.r(a[0]).ld(8).set(0);
            c.r(a[1]).ld(8).set(1);
            c.get(0).get(1).op(0x6a).call(2).set(2);
            c.gg(2).op(0x45).if_();
            c.get(2).i(12).op(0x6a).r(a[0]).i(12).op(0x6a).get(0).call(3);
            c.get(2).get(0).op(0x6a).i(12).op(0x6a);
            c.r(a[1]).i(12).op(0x6a).get(1).call(3);
            c.end().dest(d).get(2).st(0);
        }, "bytes.eq"=> {
            c.i(1).set(0);
            c.r(a[0]).ld(8).r(a[1]).ld(8).op(0x47).if_().i(0).set(0).else_();
            c.i(0).set(1).block().loop_().get(1).r(a[0]).ld(8).op(0x4f).br_if(1);
            c.r(a[0]).get(1).op(0x6a).ld8(12).r(a[1]).get(1).op(0x6a).ld8(12).op(0x47).if_().i(0).set(0).br(2).end();
            c.get(1).i(1).op(0x6a).set(1).br(0).end().end().end();
            c.dest(d).get(0).op(0xad).call(1).st(0);
        }, "bytes.leb128"=> {
            c.scalar(a[0]).set(6).i(10).call(2).set(2).i(0).set(0);
            c.gg(2).op(0x45).if_().block().loop_();
            c.get(6).j(127).op(0x83).op(0xa7).set(1).get(6).j(7).op(0x88).tee(6).j(0).op(0x52).if_().get(1).i(128).op(0x72).set(1).end();
            c.get(2).get(0).op(0x6a).get(1).st8(12).get(0).i(1).op(0x6a).set(0).get(6).j(0).op(0x51).br_if(1).br(0).end().end().get(2).get(0).st(8).end();
            c.dest(d).get(2).st(0);
        },_=>return Err("E-PRIMITIVE:UNSUPPORTED")
    }
    Ok(())
}
pub fn emit(m:&AnfModule,profile:WasmProfile)->Result<Vec<u8>> {
    let regs=m.functions.iter().map(|f|f.registers).max().unwrap_or(0).max(3);
    let raw=12+regs*4;
    let frame_size=(regs+5)*4;
    let mut starts=Vec::new();
    let mut total=0;
    for f in &m.functions {
        starts.push(total);
        total+=f.code.len()as u32;
    }
    if total>100000 {
        return Err("E-LIMIT:CODE")
    }
    let mut data=vec![0;
    16];
    let mut error_raw=Vec::new();
    error_raw.extend((crate::arena::ERROR.len()as u32).to_le_bytes());
    error_raw.extend(crate::arena::ERROR);
    data_obj(&mut data,4,0,&[],&error_raw)?;
    data.resize(80,0);
    let meta=80;
    data.resize(80+m.functions.len()*16,0);
    let small_scalars=data.len() as u32;
    for n in 0..=255u64 {
        data_obj(&mut data,3,0,&[],&n.to_le_bytes())?;
    }
    for(i,f)in m.functions.iter().enumerate() {
        let mask=data.len()as u32;
        data.extend(f.saturation.relevance_mask.iter().map(|&r|r as u8));
        let at=80+i*16;
        for(j,n)in [starts[i],f.params.len()as u32,f.captures as u32,mask].iter().enumerate() {
            data[at+j*4..at+j*4+4].copy_from_slice(&n.to_le_bytes())
        }
    }
    let mut c=Code::default();
    c.loop_();
    c.gg(2).if_().i(16).op(0x0f).end();
    c.gg(4).i(u32::MAX).op(0x46).if_().gg(5).op(0x0f).end();
    c.block();
    for _ in 0..total {
        c.block();
    }
    c.gg(4).op(0x0e).imm(total);
    for i in 0..total {
        c.imm(i);
    }
    c.imm(total);
    let mut pc=0;
    for(fi,f)in m.functions.iter().enumerate() {
        for e in &f.code {
            c.end();
            let target=|l:usize| starts[fi]+f.labels[l]as u32;
            let mut flow=false;
            let mut indirect=false;
            match &e.op {
                Op::Nat(d,limbs)=>{
                let mut raw=(limbs.len()as u32).to_le_bytes().to_vec();for limb in limbs{if *limb>=(1<<30){return Err("E-NAT:LIMB")}raw.extend(limb.to_le_bytes());}
                let p=data_obj(&mut data,3,1,&[],&raw)?;c.dest(*d).i(p).st(0);
            },
            Op::SmallNat(d,n)=>{if *n>=(1<<30){return Err("E-NAT:SMALL-BOUND")}c.dest(*d).i((n<<2)|1).st(0);},
            Op::Int(d,n)=> {
                    let p=data_obj(&mut data,3,0,&[],&n.to_le_bytes())?;
                    c.dest(*d).i(p).st(0);
                }, Op::Bytes(d,b)=> {
                    let mut raw=(b.len()as u32).to_le_bytes().to_vec();
                    raw.extend(b);
                    let p=data_obj(&mut data,4,0,&[],&raw)?;
                    let len=b.len() as u32;
                    c.i(len).call(2).set(0);
                    c.gg(2).op(0x45).if_().get(0).i(12).op(0x6a).i(p+12).i(len).call(3).dest(*d).get(0).st(0).end();
                }, Op::Move(d,r)=> {
                    c.dest(*d).r(*r).st(0);
                }, Op::Ctor(d,tag,rs)=> {
                    if rs.is_empty() {
                        let p=data_obj(&mut data,0,*tag,&[],&[])?;
                        c.dest(*d).i(p).st(0);
                    }
                    else {
                        c.alloc(8+rs.len()as u32*4).set(0);
                        c.gg(2).op(0x45).if_().get(0).i((tag<<16)|rs.len()as u32).st(0).get(0).i(((rs.len()as u32+2)<<16)as u32).st(4);
                        for(i,r)in rs.iter().enumerate() {
                            c.get(0).r(*r).st(8+i as u32*4);
                        }
                        c.dest(*d).get(0).st(0).end();
                    }
                }, Op::Field(d,r,slot)=> {
                    c.dest(*d).r(*r).ld(8+slot*4).st(0);
                }, Op::Closure(d,fid,caps)=> {
                    let mut raw=(*fid as u32).to_le_bytes().to_vec();
                    raw.extend(0u32.to_le_bytes());
                    if caps.is_empty() {
                        let p=data_obj(&mut data,1,0,&[],&raw)?;
                        c.dest(*d).i(p).st(0);
                    }
                    else {
                        c.alloc(16+caps.len()as u32*4).set(0);
                        c.gg(2).op(0x45).if_().get(0).i((1<<28)|caps.len()as u32).st(0).get(0).i((caps.len()as u32+4)<<16).st(4);
                        for(i,r)in caps.iter().enumerate() {
                            c.get(0).r(*r).st(8+i as u32*4);
                        }
                        c.get(0).i(*fid as u32).st(8+caps.len()as u32*4).get(0).i(0).st(12+caps.len()as u32*4).dest(*d).get(0).st(0).end();
                    }
                }, Op::Apply {
                    dst,callee,args,tail
                }
                => {
                    while data.len()%4!=0 {
                        data.push(0)
                    }
                    let p=data.len()as u32;
                    for r in args {
                        data.extend(r.to_le_bytes());
                    }
                    c.r(*callee).i(p).i(args.len()as u32).i(*dst).i(pc+1).i(*tail as u32).call(6);
                    flow=true;
                    indirect=true;
                }, Op::Prim(d,n,args)=>primitive(&mut c,*d,n,args)?, Op::Jump(l)=> {
                    next(&mut c,target(*l));
                    flow=true;
                }, Op::Branch(r,a,b)=> {
                    c.scalar(*r).j(0).op(0x52).if_();
                    next(&mut c,target(*a));
                    c.else_();
                    next(&mut c,target(*b));
                    c.end();
                    flow=true;
                }, Op::Match(r,ls)=> {
                    // One scrutinee register, one native br_table, one typed PC join. Invalid tags trap.
                    c.op(2).op(0x7f).block();
                    for _ in ls {
                        c.block();
                    }
                    c.r(*r).ld(0).i(16).op(0x76).i(4095).op(0x71).op(0x0e).imm(ls.len()as u32);
                    for i in 0..ls.len() {
                        c.imm(i as u32);
                    }
                    c.imm(ls.len()as u32);
                    for(i,l)in ls.iter().enumerate() {
                        c.end().i(target(*l)).br((ls.len()-i)as u32);
                    }
                    c.end().op(0).end().gs(4);
                    flow=true;
                }, Op::Return(r)=> {
                    c.r(*r).gs(5).gg(3).ld(8).tee(0).op(0x45).if_().i(u32::MAX).gs(4).else_();
                    c.get(0).gg(3).ld(raw+4).i(4).op(0x6c).op(0x6a).gg(5).st(12);
                    c.gg(3).ld(raw).gs(4).gg(3).gg(15).st(8).gg(3).gs(15).get(0).gs(3).end();
                    flow=true;
                }
            }
            if !flow {
                next(&mut c,pc+1)
            }
            match profile {
                WasmProfile::Mvp=> {
                    c.br(total-pc);
                },WasmProfile::TailCall=> {
                    if indirect {
                        c.i(0).op(0x13).imm(7).imm(0);
                    }
                    else {
                        c.op(0x12).imm(7);
                    }
                }
            }
            pc+=1;
        }
    }
    c.end().op(0).end().op(0).end();
    let exec=Func {
        params:vec![],result:vec![0x7f],locals:vec![(6,0x7f),(1,0x7e)],code:c
    };
    let rbase=(data.len()as u32+7)&!7;
    let sbase=((m.memory_pages*65536/4).max(rbase+4096)+7)&!7;
    // The temporary used by saturated calls belongs to this invocation's
    // Scratch. It holds captures and arguments, never arbitrary registers.
    let arg_slots=m.functions.iter().map(|f|f.captures+f.params.len()).max().unwrap_or(0) as u32;
    let scratch_start=sbase+((16+4*arg_slots+7)&!7);
    if scratch_start>=m.memory_pages*65536 {
        return Err("E-LIMIT:STATIC-DATA")
    }
    let mut funcs=vec![allocator(sbase),boxer(small_scalars),bytes_new(),copy(),promote(sbase),intern(sbase),apply(meta,regs,sbase),exec];
    // Entry wrapper: zero arguments, or exactly the buffer ABI (op,ptr,len).
    let entry=&m.functions[m.entry];
    if !matches!(entry.params.len(),0|3) {
        return Err("E-ENTRY:ARITY")
    }
    let mut run=Code::default();
    run.alloc(frame_size).set(0);
    run.gg(2).if_().j(0).op(0x0f).end();
    run.get(0).i(regs+1).st(0).get(0).i((regs+5)<<16).st(4).get(0).i(0).st(8).get(0).gs(3).i(starts[m.entry]).gs(4);
    if entry.params.len()==3 {
        for i in 0..3 {
            run.dest(i).gg(12+i).op(0xad).call(1).st(0);
        }
    }
    run.call(7).call(4).tee(0).gs(5);
    run.get(0).i(3).op(0x71).i(1).op(0x46).if_().get(0).i(2).op(0x76).op(0xad).op(0x0f).end();
    run.get(0).ld(0).i(0x30010000).op(0x46).if_();
    run.get(0).call(19).i(2).op(0x4d).if_().get(0).i(0).call(20).op(0xad).get(0).i(1).call(20).op(0xad).j(30).op(0x86).op(0x84).op(0x0f).end().get(0).op(0xad).op(0x0f).end();
    run.get(0).ld(0).i(28).op(0x76).i(3).op(0x46).if_().get(0).ld64(8).op(0x0f).end().get(0).op(0xad).end();
    funcs.push(fun(&[],&[0x7e],1,run));
    let mut a=Code::default();
    a.get(0).i(0).call(0).end();
    funcs.push(fun(&[0x7f],&[0x7f],0,a));
    let mut reset=Code::default();
    reset.i(rbase).gs(0).i(scratch_start).gs(1).i(0).gs(2).i(0).gs(3).i(0).gs(5).i(0).gs(15).end();
    funcs.push(fun(&[],&[],0,reset));
    let mut invoke=Code::default();
    for i in 0..3 {
        invoke.get(i).gs(12+i);
    }
    invoke.call(8).set(3);
    invoke.gg(2).if_().j(((28u64<<32)|crate::arena::ERROR.len()as u64)as i64).op(0x0f).end();
    // Nat outputs are exact decimal bytes, including when nested arithmetic grew beyond a machine word.
    invoke.gg(5).i(3).op(0x71).i(1).op(0x46).if_().i(1).set(4).else_().gg(5).ld(0).i(0x30010000).op(0x46).set(4).end();
    invoke.get(4).if_().gg(5).call(18).set(4);
    invoke.gg(2).if_().j(((28u64<<32)|crate::arena::ERROR.len()as u64)as i64).op(0x0f).end();
    invoke.get(4).i(12).op(0x6a).op(0xad).j(32).op(0x86).get(4).ld(8).op(0xad).op(0x84).op(0x0f).end();
    invoke.gg(5).ld(0).i(28).op(0x76).i(4).op(0x46).if_();
    invoke.gg(5).i(12).op(0x6a).op(0xad).j(32).op(0x86).gg(5).ld(8).op(0xad).op(0x84).op(0x0f).end();
    invoke.i(64).get(3).st64(0).j(((64u64<<32)|8)as i64).end();
    funcs.push(Func {
        params:vec![0x7f;
        3],result:vec![0x7e],locals:vec![(1,0x7e),(1,0x7f)],code:invoke
    });
    funcs.extend(nat::functions());
    // One deterministic type slot per function; exec's type index is deliberately fixed at 7.
    let mut out=b"\0asm\x01\0\0\0".to_vec();
    let mut b=Vec::new();
    u(&mut b,funcs.len()as u32);
    for f in &funcs {
        b.push(0x60);
        u(&mut b,f.params.len()as u32);
        b.extend(&f.params);
        u(&mut b,f.result.len()as u32);
        b.extend(&f.result);
    }
    section(&mut out,1,b);
    let mut b=Vec::new();
    u(&mut b,funcs.len()as u32);
    for i in 0..funcs.len() {
        u(&mut b,i as u32);
    }
    section(&mut out,3,b);
    section(&mut out,4,vec![1,0x70,1,1,1]);
    let mut b=vec![1,1];
    u(&mut b,sbase.div_ceil(65536));
    u(&mut b,m.memory_pages);
    section(&mut out,5,b);
    let globals=[rbase,scratch_start,0,0,0,0,sbase,0,0,0,0,0,0,0,0,0];
    let mut b=Vec::new();
    u(&mut b,globals.len()as u32);
    for g in globals {
        b.extend([0x7f,1,0x41]);
        s(&mut b,g as i32 as i64);
        b.push(11);
    }
    section(&mut out,6,b);
    let mut b=vec![5];
    for(n,k,idx)in [("memory",2,0),("daoli_alloc",0,9),("daoli_reset",0,10),("daoli_invoke",0,11),("run",0,8)] {
        name(&mut b,n);
        b.push(k);
        u(&mut b,idx);
    }
    section(&mut out,7,b);
    section(&mut out,9,vec![1,0,0x41,0,11,1,7]);
    let mut b=Vec::new();
    u(&mut b,funcs.len()as u32);
    for f in funcs {
        let mut body=Vec::new();
        u(&mut body,f.locals.len()as u32);
        for(n,ty)in f.locals {
            u(&mut body,n);
            body.push(ty);
        }
        body.extend(f.code.0);
        u(&mut b,body.len()as u32);
        b.extend(body);
    }
    section(&mut out,10,b);
    let mut b=vec![1,0,0x41,0,11];
    u(&mut b,data.len()as u32);
    b.extend(data);
    section(&mut out,11,b);
    Ok(out)
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
fn deterministic() {
        let a=crate::compile("fn main(){return add(20,22);}",WasmProfile::Mvp).unwrap();
        assert_eq!(a,crate::compile("fn main(){return add(20,22);}",WasmProfile::Mvp).unwrap());
        assert_eq!(&a[..8],b"\0asm\x01\0\0\0");
    }
}
