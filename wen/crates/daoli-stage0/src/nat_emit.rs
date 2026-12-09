//! Base-2^30 natural arithmetic in emitted WASM. Each multiply-add carries immediately.
//! Kind 3/tag 1: header, limb_count:u32, little-endian 30-bit limbs.
//! Low bits 01 are an immediate Nat, issued only by a proved small-Fin lowering.
use super::{Code,Func,fun};
use alloc::{vec,vec::Vec};
const MASK:u32=(1<<30)-1;
fn new()->Func {
 let mut c=Code::default();
 c.get(0).i(65532).op(0x4b).if_().fail().i(0).op(0x0f).end();
 c.get(0).i(3).op(0x6a).i(4).op(0x6c).i(0).call(0).set(1).ret_zero_if_failed();
 c.get(1).i(0x30010000).st(0).get(1).get(0).i(3).op(0x6a).i(16).op(0x74).st(4).get(1).get(0).st(8);
 c.i(0).set(2).block().loop_().get(2).get(0).op(0x4f).br_if(1).get(1).get(2).i(4).op(0x6c).op(0x6a).i(0).st(12).get(2).i(1).op(0x6a).set(2).br(0).end().end().get(1).end();
 fun(&[0x7f],&[0x7f],2,c)
}
fn from_u64()->Func {
 let mut c=Code::default();c.i(3).call(12).set(1).ret_zero_if_failed().i(0).set(2);
 c.block().loop_().get(0).j(0).op(0x51).br_if(1).get(1).get(2).i(4).op(0x6c).op(0x6a).get(0).j(MASK as i64).op(0x83).op(0xa7).st(12);
 c.get(0).j(30).op(0x88).set(0).get(2).i(1).op(0x6a).set(2).br(0).end().end().get(1).get(2).st(8).get(1).end();
 fun(&[0x7e],&[0x7f],2,c)
}
fn add()->Func {
 let mut c=Code::default();c.get(0).call(19).get(1).call(19).op(0x4b).if_().get(0).call(19).set(2).else_().get(1).call(19).set(2).end();
 c.get(2).i(1).op(0x6a).call(12).set(3).ret_zero_if_failed().i(0).set(4).j(0).set(7);
 c.block().loop_().get(4).get(2).op(0x4f).br_if(1);
 c.get(0).get(4).call(20).op(0xad).get(1).get(4).call(20).op(0xad).op(0x7c).get(7).op(0x7c).tee(8).j(30).op(0x88).set(7);
 c.get(3).get(4).i(4).op(0x6c).op(0x6a).get(8).j(MASK as i64).op(0x83).op(0xa7).st(12).get(4).i(1).op(0x6a).set(4).br(0).end().end();
 c.get(7).j(0).op(0x52).if_().get(3).get(2).i(4).op(0x6c).op(0x6a).get(7).op(0xa7).st(12).get(2).i(1).op(0x6a).set(2).end();
 c.get(3).get(2).st(8).get(3).end();let mut f=fun(&[0x7f,0x7f],&[0x7f],5,c);f.locals.push((2,0x7e));f
}
fn pred()->Func {
 let mut c=Code::default();c.get(0).call(19).tee(1).call(12).set(2).ret_zero_if_failed().i(0).set(3).i(1).set(4);
 c.block().loop_().get(3).get(1).op(0x4f).br_if(1);c.get(0).get(3).call(20).set(5);
 c.get(4).if_().get(5).op(0x45).if_().i(MASK).set(5).else_().get(5).i(1).op(0x6b).set(5).i(0).set(4).end().end();
 c.get(2).get(3).i(4).op(0x6c).op(0x6a).get(5).st(12).get(3).i(1).op(0x6a).set(3).br(0).end().end();
 c.get(1).if_().get(2).get(1).i(1).op(0x6b).i(4).op(0x6c).op(0x6a).ld(12).op(0x45).if_().get(2).get(1).i(1).op(0x6b).st(8).end().end().get(2).end();
 fun(&[0x7f],&[0x7f],5,c)
}
fn compare()->Func {
 let mut c=Code::default();c.get(0).call(19).set(2).get(1).call(19).set(3);
 c.get(2).get(3).op(0x49).if_().i(u32::MAX).op(0x0f).end();c.get(2).get(3).op(0x4b).if_().i(1).op(0x0f).end();
 c.block().loop_().get(2).op(0x45).br_if(1).get(2).i(1).op(0x6b).set(2);
 c.get(0).get(2).call(20).set(4).get(1).get(2).call(20).set(5);
 c.get(4).get(5).op(0x49).if_().i(u32::MAX).op(0x0f).end();c.get(4).get(5).op(0x4b).if_().i(1).op(0x0f).end();c.br(0).end().end().i(0).end();fun(&[0x7f,0x7f],&[0x7f],4,c)
}
fn parse()->Func {
 let mut c=Code::default();c.get(0).ld(8).tee(1).op(0x45).get(1).i(1024).op(0x4b).op(0x72).if_().fail().i(0).op(0x0f).end();
 c.i(0).call(12).set(2).i(0).set(3);c.block().loop_().gg(2).br_if(1).get(3).get(1).op(0x4f).br_if(1);
 c.get(0).get(3).op(0x6a).ld8(12).i(48).op(0x6b).tee(4).i(9).op(0x4b).if_().op(0).end();
 c.get(2).i(10).get(4).call(21).set(2).get(3).i(1).op(0x6a).set(3).br(0).end().end().get(2).end();fun(&[0x7f],&[0x7f],4,c)
}
fn decimal()->Func {
 let mut c=Code::default();
 // Working copy; repeated division by 10 never mutates the source/result arena.
 c.get(0).i(1).i(0).call(21).set(1).ret_zero_if_failed();c.get(1).ld(8).set(4);
 c.get(4).i(10).op(0x6c).i(1).op(0x6a).call(2).set(2).ret_zero_if_failed().i(0).set(3);
 c.block().loop_().j(0).set(6).get(4).set(5);
 c.block().loop_().get(5).op(0x45).br_if(1).get(5).i(1).op(0x6b).set(5);
 c.get(6).j(30).op(0x86).get(1).get(5).i(4).op(0x6c).op(0x6a).ld(12).op(0xad).op(0x7c).set(7);
 c.get(1).get(5).i(4).op(0x6c).op(0x6a).get(7).j(10).op(0x80).op(0xa7).st(12).get(7).j(10).op(0x82).set(6).br(0).end().end();
 c.get(2).get(3).op(0x6a).get(6).op(0xa7).i(48).op(0x6a).st8(12).get(3).i(1).op(0x6a).set(3);
 c.get(4).if_().get(1).get(4).i(1).op(0x6b).i(4).op(0x6c).op(0x6a).ld(12).op(0x45).if_().get(4).i(1).op(0x6b).set(4).end().end();
 c.get(4).op(0x45).br_if(1).br(0).end().end();
 c.i(0).set(4).block().loop_().get(4).get(3).i(2).op(0x6e).op(0x4f).br_if(1);
 c.get(2).get(4).op(0x6a).ld8(12).set(5);
 c.get(2).get(4).op(0x6a).get(2).get(3).i(1).op(0x6b).get(4).op(0x6b).op(0x6a).ld8(12).st8(12);
 c.get(2).get(3).i(1).op(0x6b).get(4).op(0x6b).op(0x6a).get(5).st8(12).get(4).i(1).op(0x6a).set(4).br(0).end().end();
 c.get(2).get(3).st(8).get(2).end();let mut f=fun(&[0x7f],&[0x7f],5,c);f.locals.push((2,0x7e));f
}
fn len()->Func {
 let mut c=Code::default();c.get(0).i(3).op(0x71).i(1).op(0x46).if_().get(0).i(2).op(0x76).i(0).op(0x47).op(0x0f).end();
 c.get(0).ld(0).i(0x30010000).op(0x47).if_().op(0).end().get(0).ld(8).end();fun(&[0x7f],&[0x7f],0,c)
}
fn limb()->Func {
 let mut c=Code::default();c.get(1).get(0).call(19).op(0x4f).if_().i(0).op(0x0f).end();
 c.get(0).i(3).op(0x71).i(1).op(0x46).if_().get(0).i(2).op(0x76).op(0x0f).end();
 c.get(0).get(1).i(4).op(0x6c).op(0x6a).ld(12).end();fun(&[0x7f,0x7f],&[0x7f],0,c)
}
fn mul_small()->Func {
 let mut c=Code::default();c.get(0).call(19).set(3).get(3).i(2).op(0x6a).call(12).set(4).ret_zero_if_failed().i(0).set(5).get(2).op(0xad).set(6);
 c.block().loop_().get(5).get(3).op(0x4f).br_if(1);
 c.get(0).get(5).call(20).op(0xad).get(1).op(0xad).op(0x7e).get(6).op(0x7c).tee(7).j(30).op(0x88).set(6);
 c.get(4).get(5).i(4).op(0x6c).op(0x6a).get(7).j(MASK as i64).op(0x83).op(0xa7).st(12).get(5).i(1).op(0x6a).set(5).br(0).end().end();
 c.block().loop_().get(6).j(0).op(0x51).br_if(1).get(4).get(5).i(4).op(0x6c).op(0x6a).get(6).j(MASK as i64).op(0x83).op(0xa7).st(12).get(6).j(30).op(0x88).set(6).get(5).i(1).op(0x6a).set(5).br(0).end().end();
 // factor may be zero; normalize all trailing zero limbs.
 c.block().loop_().get(5).op(0x45).br_if(1).get(4).get(5).i(1).op(0x6b).i(4).op(0x6c).op(0x6a).ld(12).br_if(1).get(5).i(1).op(0x6b).set(5).br(0).end().end();
 c.get(4).get(5).st(8).get(4).end();let mut f=fun(&[0x7f;3],&[0x7f],3,c);f.locals.push((2,0x7e));f
}
fn multiply()->Func {
 let mut c=Code::default();c.get(0).call(19).set(2).get(1).call(19).set(3).get(2).get(3).op(0x6a).tee(8).call(12).set(4).ret_zero_if_failed().i(0).set(5);
 c.block().loop_().get(5).get(2).op(0x4f).br_if(1).i(0).set(6).j(0).set(9);
 c.block().loop_().get(6).get(3).op(0x4f).br_if(1);
 c.get(0).get(5).call(20).op(0xad).get(1).get(6).call(20).op(0xad).op(0x7e).get(9).op(0x7c);
 c.get(4).get(5).get(6).op(0x6a).i(4).op(0x6c).op(0x6a).tee(7).ld(12).op(0xad).op(0x7c).tee(10).j(30).op(0x88).set(9);
 c.get(7).get(10).j(MASK as i64).op(0x83).op(0xa7).st(12).get(6).i(1).op(0x6a).set(6).br(0).end().end();
 c.get(4).get(5).get(3).op(0x6a).i(4).op(0x6c).op(0x6a).get(9).op(0xa7).st(12).get(5).i(1).op(0x6a).set(5).br(0).end().end();
 c.block().loop_().get(8).op(0x45).br_if(1).get(4).get(8).i(1).op(0x6b).i(4).op(0x6c).op(0x6a).ld(12).br_if(1).get(8).i(1).op(0x6b).set(8).br(0).end().end();
 c.get(4).get(8).st(8).get(4).end();let mut f=fun(&[0x7f,0x7f],&[0x7f],7,c);f.locals.push((2,0x7e));f
}
pub(super) fn functions()->Vec<Func>{vec![new(),from_u64(),add(),pred(),compare(),parse(),decimal(),len(),limb(),mul_small(),multiply()]}
pub(super) fn primitive(c:&mut Code,d:u32,n:&str,a:&[u32])->bool{
 match n{
  "Nat.of_u64"=>{c.dest(d).scalar(a[0]).call(13).st(0);},
  "Nat.from_decimal"=>{c.dest(d).r(a[0]).call(17).st(0);},
  "Nat.to_decimal"=>{c.dest(d).r(a[0]).call(18).st(0);},
  "Nat.add"|"Nat.mul"=>{c.dest(d).r(a[0]).r(a[1]).call(if n=="Nat.add"{14}else{22}).st(0);},
  "Nat.succ"=>{c.dest(d).r(a[0]).i(1).i(1).call(21).st(0);},
  "Nat.pred"=>{c.dest(d).r(a[0]).call(15).st(0);},
  "Nat.eq"|"Nat.lt"=>{c.dest(d).r(a[0]).r(a[1]).call(16);if n=="Nat.eq"{c.op(0x45);}else{c.i(u32::MAX).op(0x46);}c.op(0xad).call(1).st(0);},
  "Nat.limb"=>{c.scalar(a[1]).j(u32::MAX as i64).op(0x56).if_().dest(d).j(0).call(1).st(0).else_().dest(d).r(a[0]).scalar(a[1]).op(0xa7).call(20).op(0xad).call(1).st(0).end();},
  "Nat.limbs"=>{c.r(a[0]).call(19).set(0).get(0).i(4).op(0x6c).call(2).set(1);c.gg(2).op(0x45).if_().i(0).set(2).block().loop_().get(2).get(0).op(0x4f).br_if(1).get(1).get(2).i(4).op(0x6c).op(0x6a).r(a[0]).get(2).call(20).st(12).get(2).i(1).op(0x6a).set(2).br(0).end().end().end().dest(d).get(1).st(0);},
  "Fin.val"=>{c.dest(d).r(a[0]).st(0);},
  _=>return false,
 }true
}
