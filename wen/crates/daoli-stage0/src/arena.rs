//! Reference model of the exact emitted layout. Promotion is a graph copy, not a tree copy.
use alloc::{ collections::BTreeMap,vec::Vec };
use crate::Result;
pub const ERROR:&[u8]=b"E-LIMIT:MEMORY_BUDGET";
pub const HEADER_BYTES:u32=8;
#[derive(Clone,Copy,Debug,PartialEq,Eq)] #[repr(u32)]
pub enum Kind {
    Ctor=0,Closure=1,Pap=2,BigNat=3,Bytes=4
}
pub fn header(kind:Kind,tag:u32,pointers:u32,words:u32)->Result<[u32;
2]> {
    if tag>4095||pointers>65535||words>65535||words<2+pointers {
        return Err("E-LIMIT:OBJECT")
    }
    Ok([((kind as u32)<<28)|(tag<<16)|pointers,words<<16])
}
pub fn checked_end(start:u32,bytes:u32,limit:u32)->Result<u32> {
    let end=((start as u64+7)&!7)+bytes as u64;
    if end>limit as u64 {
        Err("E-LIMIT:MEMORY_BUDGET")
    }
    else {
        Ok(end as u32)
    }
}
#[derive(Clone,Debug)]
pub struct Object {
    pub kind:Kind,pub tag:u32,pub pointers:Vec<usize>,pub raw:Vec<u32>,pub depth:u32
}
#[derive(Default)]
pub struct Arena {
    pub objects:Vec<Object>,pub result:Vec<Object>
}
impl Arena {
    /// Transactional across all roots, with one forwarding map shared by the batch.
    pub fn promote_to_result(&mut self,roots:&[usize],budget:usize)->Result<Vec<usize>> {
        let saved=self.result.len();
        let mut map=BTreeMap::new();
        let mut work=Vec::new();
        for &r in roots {
            if r>=self.objects.len() {
                return Err("E-ARENA:POINTER")
            }
            if !map.contains_key(&r) {
                map.insert(r,saved+map.len());
                work.push(r)
            }
        }
        let mut i=0;
        let mut copied=Vec::new();
        let mut bytes=0u64;
        while i<work.len() {
            let src=work[i];
            i+=1;
            let mut o=self.objects.get(src).ok_or("E-ARENA:POINTER")?.clone();
            bytes+=8+4*(o.pointers.len()+o.raw.len())as u64;
            if bytes>budget as u64 {
                return Err("E-LIMIT:MEMORY_BUDGET")
            }
            for p in &mut o.pointers {
                if *p>=self.objects.len() {
                    return Err("E-ARENA:POINTER")
                }
                let next=saved+map.len();
                if !map.contains_key(p) {
                    map.insert(*p,next);
                    work.push(*p)
                }
                *p=map[p];
            }
            o.depth=0;
            copied.push(o);
        }
        let out=roots.iter().map(|r|map[r]).collect();
        self.result.extend(copied);
        Ok(out)
    }
    pub fn store_pointer(&mut self,target:usize,slot:usize,value:usize)->Result<()> {
        let depth=self.objects.get(value).ok_or("E-ARENA:POINTER")?.depth;
        let o=self.objects.get_mut(target).ok_or("E-ARENA:POINTER")?;
        if depth>o.depth {
            return Err("E-ARENA:LIFETIME")
        }
        *o.pointers.get_mut(slot).ok_or("E-ARENA:SLOT")?=value;
        Ok(())
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
fn dag() {
        let mut a=Arena::default();
        a.objects.push(Object {
            kind:Kind::Ctor,tag:0,pointers:Vec::new(),raw:Vec::new(),depth:1
        });
        for i in 0..30 {
            a.objects.push(Object {
                kind:Kind::Ctor,tag:1,pointers:alloc::vec![i,i],raw:Vec::new(),depth:1
            })
        }
        let roots=a.promote_to_result(&[30,30],10000).unwrap();
        assert_eq!(roots[0],roots[1]);
        assert_eq!(a.result.len(),31);
        let saved=a.result.len();
        assert!(a.promote_to_result(&[30],4).is_err());
        assert_eq!(a.result.len(),saved)
    }
    #[test]
fn bounds_and_lifetime() {
        assert!(checked_end(u32::MAX-3,16,u32::MAX).is_err());
        assert_eq!(header(Kind::Closure,3,2,6).unwrap(),[0x10030002,0x60000]);
        let mut a=Arena::default();
        for d in [1,2] {
            a.objects.push(Object {
                kind:Kind::Ctor,tag:0,pointers:alloc::vec![0],raw:Vec::new(),depth:d
            })
        }
        assert_eq!(a.store_pointer(0,0,1),Err("E-ARENA:LIFETIME"));
    }
}
