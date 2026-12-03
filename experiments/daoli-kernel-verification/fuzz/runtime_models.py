"""Independent executable models of DESIGN.md runtime contracts.

These are deliberately NOT claimed to exercise a production WASM implementation:
PRC4 exposes only the kernel and certificate verifier, not these runtime primitives.
No Python assert is used: all gates remain effective under -O.
"""
from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction
import math
import random

B = 1 << 30
MASK = B-1

def check(condition, detail='property failed'):
    if not condition:
        raise ValueError(detail)

def trim(a):
    while a and a[-1] == 0: a.pop()
    return a

def limbs(n):
    check(n >= 0)
    out=[]
    while n:
        out.append(n & MASK); n >>= 30
    return out

def integer(a):
    n=0
    for x in reversed(a):
        check(0 <= x < B, 'limb outside base 2^30')
        n=n*B+x
    return n

def compare(a,b):
    return (len(a)>len(b))-(len(a)<len(b)) or ((a[::-1]>b[::-1])-(a[::-1]<b[::-1]))

def add(a,b):
    out=[];carry=0
    for i in range(max(len(a),len(b))):
        t=(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)+carry
        out.append(t&MASK);carry=t>>30
    if carry:out.append(carry)
    return out

def sub(a,b):
    check(compare(a,b)>=0)
    out=[];borrow=0
    for i,x in enumerate(a):
        t=x-(b[i] if i<len(b) else 0)-borrow
        out.append(t&MASK);borrow=int(t<0)
    check(borrow==0)
    return trim(out)

def mul(a,b):
    out=[0]*(len(a)+len(b))
    for i,x in enumerate(a):
        carry=0
        for j,y in enumerate(b):
            t=x*y+out[i+j]+carry
            check(t < (1<<60), 'per-product carry overflow')
            out[i+j]=t&MASK;carry=t>>30
        if b:out[i+len(b)]=carry
    return trim(out)

def small_div(a,d):
    check(0<d<B)
    out=[0]*len(a);r=0
    for i in range(len(a)-1,-1,-1):
        out[i],r=divmod(r*B+a[i],d)
    return trim(out),r

DIV_STATS={'quotient_corrections':0,'add_backs':0}
def divide(a,b):
    """Knuth Algorithm D, little-endian limbs; intermediates at most 61 bits."""
    if not b:raise ZeroDivisionError('E-DIV-ZERO')
    if compare(a,b)<0:return [],a[:]
    if len(b)==1:
        q,r=small_div(a,b[0]);return q,limbs(r)
    n=len(b);m=len(a)-n
    d=B//(b[-1]+1)
    vn=mul(b,[d]);un=mul(a,[d]);un += [0]*(len(a)+1-len(un))
    q=[0]*(m+1)
    for j in range(m,-1,-1):
        qhat,rhat=divmod(un[j+n]*B+un[j+n-1],vn[n-1])
        while qhat>=B or qhat*vn[n-2] > B*rhat+un[j+n-2]:
            qhat-=1;rhat+=vn[n-1];DIV_STATS['quotient_corrections']+=1
            if rhat>=B:break
        borrow=0
        for i in range(n):
            t=un[j+i]-qhat*vn[i]-borrow
            un[j+i]=t&MASK;borrow=-(t//B)
        t=un[j+n]-borrow;un[j+n]=t&MASK
        if t<0:
            DIV_STATS['add_backs']+=1;qhat-=1;carry=0
            for i in range(n):
                s=un[j+i]+vn[i]+carry;un[j+i]=s&MASK;carry=s>>30
            un[j+n]=(un[j+n]+carry)&MASK
        q[j]=qhat
    rem,_=small_div(trim(un[:n]),d)
    return trim(q),rem

def gcd(a,b):
    while b:
        _,r=divide(a,b);a,b=b,r
    return a

@dataclass(frozen=True)
class Rat:
    sign:int
    num:tuple
    den:tuple
    @staticmethod
    def make(n,d):
        if d==0:raise ZeroDivisionError('E-DIV-ZERO')
        if n==0:return Rat(0,(),(1,))
        a,z=limbs(abs(n)),limbs(abs(d));g=gcd(a,z)
        return Rat(1 if (n>0)==(d>0) else -1,tuple(divide(a,g)[0]),tuple(divide(z,g)[0]))
    @staticmethod
    def from_prc1(s):
        parts=str(s).split('/')
        return Rat.make(int(parts[0]),int(parts[1]) if len(parts)==2 else 1)
    @staticmethod
    def from_prc2(obj):
        check(obj['tag']=='Rat')
        return Rat.make(int(obj['num']),int(obj['den']))
    def prc1(self):
        n=self.sign*integer(self.num);d=integer(self.den)
        return str(n) if d==1 else f'{n}/{d}'
    def prc2(self):
        return {'tag':'Rat','num':str(self.sign*integer(self.num)),'den':str(integer(self.den))}
    def fraction(self):
        return Fraction(self.sign*integer(self.num),integer(self.den))

# A typed source fragment with functions, proof arguments, let, constructors, and
# primitive Nat addition/Acc recursor. The checker does not use either evaluator.
NAT=('Nat',)
TRUE=('Prop','True')
FALSE=('Prop','False')
ACC=('Prop','Acc')
def fn(a,b):return ('Pi',a,b)
def prop(t):return t[0]=='Prop'

def erased(t):
    # Accessibility is proof-valued but its recursor's recursive field is
    # computationally relevant. Preserve it through binders and local lets.
    return prop(t) and t!=ACC

@dataclass(frozen=True)
class E:
    tag:str
    args:tuple=()
    ty:tuple=NAT
    eff:frozenset=frozenset()

def lit(n,eff=frozenset()):return E('nat',(n,),NAT,eff)
def var(n,t):return E('var',(n,),t)
def lam(t,body):return E('lam',(t,body),fn(t,body.ty))
def app(f,x):return E('app',(f,x),f.ty[2])
def let(x,body):return E('let',(x,body),body.ty)
def truth(eff=frozenset()):return E('proof',(),TRUE,eff)
def plus(a,b):return E('add',(a,b))
def abort(p):return E('false_elim',(p,),NAT)

# A finite accessibility witness for the predecessor relation on Nat. Its field
# h is a callback y -> (y < x proof) -> Acc y, exercised by the recursor.
def acc(n):return E('acc',(n,),ACC)
def rec_acc(n):return E('acc_rec',(acc(n),),NAT)

def typecheck(e,ctx=()):
    tag=e.tag;a=e.args
    if tag=='nat':check(isinstance(a[0],int) and a[0]>=0);ty=NAT
    elif tag=='proof':ty=TRUE
    elif tag=='var':check(0<=a[0]<len(ctx));ty=ctx[a[0]]
    elif tag=='lam':ty=fn(a[0],typecheck(a[1],(a[0],)+ctx))
    elif tag=='app':
        f=typecheck(a[0],ctx);x=typecheck(a[1],ctx);check(f[0]=='Pi' and f[1]==x);ty=f[2]
    elif tag=='let':ty=typecheck(a[1],(typecheck(a[0],ctx),)+ctx)
    elif tag=='add':check(typecheck(a[0],ctx)==NAT and typecheck(a[1],ctx)==NAT);ty=NAT
    elif tag=='false_elim':check(typecheck(a[0],ctx)==FALSE);ty=NAT
    elif tag=='acc':check(isinstance(a[0],int) and a[0]>=0);ty=ACC
    elif tag=='acc_rec':check(typecheck(a[0],ctx)==ACC);ty=NAT
    else:raise ValueError(tag)
    check(ty==e.ty,'annotation mismatch')
    return ty

def expression_effect(e):
    out=set(e.eff)
    for a in e.args:
        if isinstance(a,E):out.update(expression_effect(a))
    return frozenset(out)

@dataclass
class Closure:
    body:E
    env:tuple
    def __call__(self,x):return source_eval(self.body,(x,)+self.env)

@dataclass
class Accessible:
    index:int
    def field(self,y,proof):
        check(proof and 0<=y<self.index,'invalid accessibility callback')
        return Accessible(y)

SOURCE_CALLBACKS=0
ANF_CALLBACKS=0
def source_acc_rec(w):
    global SOURCE_CALLBACKS
    def ih(y,proof):
        global SOURCE_CALLBACKS
        SOURCE_CALLBACKS+=1
        return source_acc_rec(w.field(y,proof))
    # The minor premise calls its IH; returning a dummy erased proof fails.
    return 1 if w.index==0 else 1+ih(w.index-1,True)

def source_eval(e,env=()):
    t=e.tag;a=e.args
    if t=='nat':return a[0]
    if t=='proof':return ('proof',)
    if t=='var':return env[a[0]]
    if t=='lam':return Closure(a[1],env)
    if t=='app':return source_eval(a[0],env)(source_eval(a[1],env))
    if t=='let':return source_eval(a[1],(source_eval(a[0],env),)+env)
    if t=='add':return source_eval(a[0],env)+source_eval(a[1],env)
    if t=='false_elim':raise ValueError('False.elim invoked')
    if t=='acc':return Accessible(a[0])
    if t=='acc_rec':return source_acc_rec(source_eval(a[0],env))
    raise ValueError(t)

@dataclass
class Code:
    bindings:list
    result:tuple
    anf_eff:frozenset

@dataclass
class RuntimeClosure:
    body:Code
    env:tuple
    erased:bool
    def invoke(self,x=None):return anf_eval(self.body,((None if self.erased else x),)+self.env)

def lower(e):
    """ANF binds all non-atoms; proof lambdas retain zero-argument thunks."""
    bindings=[]
    def emit(op,*args):
        bindings.append((op,args));return ('temp',len(bindings)-1)
    def go(x):
        a=x.args
        if x.tag=='var':return ('env',a[0])
        if x.tag=='nat':return ('literal',a[0])
        if x.tag=='proof':return ('literal',None)
        if x.tag=='lam':return emit('closure',lower(a[1]),erased(a[0]))
        if x.tag=='app':
            f=go(a[0])
            # A Prop argument is erased but its effect survives in Code.anf_eff.
            return emit('force',f) if erased(a[1].ty) else emit('call',f,go(a[1]))
        if x.tag=='let':
            # Keep lexical let structure with a nested code object to preserve scope.
            value=('literal',None) if erased(a[0].ty) else go(a[0])
            return emit('let',value,lower(a[1]))
        if x.tag=='add':return emit('add',go(a[0]),go(a[1]))
        if x.tag=='false_elim':return emit('trap')
        if x.tag=='acc':return ('literal',a[0]) # retained recursor computational witness
        if x.tag=='acc_rec':return emit('acc_rec',go(a[0]))
        raise ValueError(x.tag)
    result=go(e)
    # Deliberately independently accumulate all input subterms, including erased ones.
    effects=set();stack=[e]
    while stack:
        x=stack.pop();effects.update(x.eff);stack.extend(a for a in x.args if isinstance(a,E))
    return Code(bindings,result,frozenset(effects))

def anf_acc_rec(n):
    global ANF_CALLBACKS
    # Explicit continuation stack for the same callback-driven recursor.
    stack=[n];result=0
    while stack:
        x=stack.pop();result+=1
        if x:
            def callback(y):
                global ANF_CALLBACKS
                check(0<=y<x,'invalid erased callback');ANF_CALLBACKS+=1;return y
            stack.append(callback(x-1))
    return result

def anf_eval(code,env=()):
    values=[]
    def get(atom):
        tag,i=atom
        return i if tag=='literal' else env[i] if tag=='env' else values[i]
    for op,a in code.bindings:
        if op=='closure':v=RuntimeClosure(a[0],env,a[1])
        elif op=='call':v=get(a[0]).invoke(get(a[1]))
        elif op=='force':
            closure=get(a[0]);check(closure.erased,'forcing non-thunk');v=closure.invoke()
        elif op=='let':v=anf_eval(a[1],(get(a[0]),)+env)
        elif op=='add':v=get(a[0])+get(a[1])
        elif op=='trap':raise ValueError('False.elim invoked')
        elif op=='acc_rec':v=anf_acc_rec(get(a[0]))
        else:raise ValueError(op)
        values.append(v)
    return get(code.result)

def random_term(r,depth):
    if depth==0:return lit(r.randrange(100))
    kind=r.randrange(8)
    if kind==0:return plus(random_term(r,depth-1),random_term(r,depth-1))
    if kind==1:return app(lam(NAT,plus(var(0,NAT),lit(r.randrange(20)))),random_term(r,depth-1))
    if kind==2:return app(lam(TRUE,random_term(r,depth-1)),truth(frozenset({r.randrange(8)}) if r.randrange(2) else frozenset()))
    if kind==3:return let(random_term(r,depth-1),plus(var(0,NAT),lit(r.randrange(10))))
    if kind==4:return let(truth(frozenset({r.randrange(8)})),random_term(r,depth-1))
    if kind==5:return rec_acc(r.randrange(30))
    if kind==7:return let(acc(r.randrange(30)),E('acc_rec',(var(0,ACC),),NAT))
    return app(app(lam(NAT,lam(TRUE,var(1,NAT))),random_term(r,depth-1)),truth())

# Virtual addresses model the specified 32-bit WASM object layout without
# allocating a 4 GiB host array. Raw limbs are never followed as pointers.
@dataclass(frozen=True)
class Node:
    kind:str
    pointers:tuple
    raw:tuple

class Arena:
    def __init__(self,limit=(1<<32)-1):
        self.result={};self.scratch={};self.rp=8;self.sp=1<<31;self.limit=limit
    def alloc(self,node,result=False):
        check(len(node.pointers)<=65535)
        words=2+len(node.pointers)+len(node.raw);check(words<=65535)
        size=((4*words+7)//8)*8
        start=self.rp if result else self.sp
        end=start+size
        if end>self.limit or end>=1<<32 or (result and end>1<<31):raise MemoryError('E-LIMIT:MEMORY_BUDGET')
        if result:
            check(all(p in self.result for p in node.pointers),'inner-scratch pointer escape')
            self.result[start]=node;self.rp=end
        else:self.scratch[start]=node;self.sp=end
        return start
    def promote(self,roots):
        mark=self.rp;old_keys=set(self.result);forward={};work=[]
        def move(p):
            if p in self.result:return p
            if p in forward:return forward[p]
            node=self.scratch[p]
            # Allocate header/raw with placeholder slots, then fill using forwarding.
            q=self.alloc(Node(node.kind,(),node.raw+(0,)*len(node.pointers)),True)
            forward[p]=q;work.append(p);return q
        try:
            out=[move(p) for p in roots]
            while work:
                p=work.pop();node=self.scratch[p]
                self.result[forward[p]]=Node(node.kind,tuple(move(x) for x in node.pointers),node.raw)
            check(all(q in self.result for node in self.result.values() for q in node.pointers),'scratch escape after promotion')
            return out,forward
        except Exception:
            self.rp=mark
            for k in set(self.result)-old_keys:del self.result[k]
            raise

def run_campaigns(seed):
    result={'campaigns':{},'findings':[], 'coverage_gaps':[
        '4A/4B/arena test explicit executable models, not a production WASM runtime: the located PRC4 workspace contains no erasure/ANF, BigNat/Rat, or forwarding-arena implementation.',
        '4A source evaluator covers a typed computational fragment and predecessor-relation Acc callbacks; it is not a complete dependent Daoli-muCIC elaborator.',
        'PRC1/PRC2 Rat string/schema codecs implement the published boundary formats; no production PRC1/PRC2 codec is called.'
    ]}
    def campaign(name,count,test):
        passed=0
        for i in range(count):
            try:test(random.Random(seed+i),i);passed+=1
            except Exception as e:
                result['findings'].append({'campaign':name,'trial':i,'seed':seed+i,'kind':'runtime_model_failure','detail':f'{type(e).__name__}: {e}'})
        result['campaigns'][name]={'trials':count,'passed':passed,'failed':count-passed,'target':'executable reference model'}
    def erasure(r,i):
        global SOURCE_CALLBACKS,ANF_CALLBACKS
        term=random_term(r,1+r.randrange(5));typecheck(term)
        code=lower(term)
        before_s,before_a=SOURCE_CALLBACKS,ANF_CALLBACKS
        check(source_eval(term)==anf_eval(code),'value/redex inequivalence')
        check(SOURCE_CALLBACKS-before_s==ANF_CALLBACKS-before_a,'Acc callback was skipped')
        e=expression_effect(term);check(e<=code.anf_eff,'erasure dropped effect')
        if not e:check(not code.anf_eff,'clean S1 was contaminated')
        # f x with only a proof parameter remaining must be a value, not force the body.
        f=lam(NAT,lam(FALSE,abort(var(0,FALSE))))
        partial=app(f,lit(r.randrange(100)));typecheck(partial)
        check(isinstance(source_eval(partial),Closure))
        thunk=anf_eval(lower(partial));check(isinstance(thunk,RuntimeClosure) and thunk.erased,'lost trailing proof thunk')
        false_function=lam(FALSE,abort(var(0,FALSE)));typecheck(false_function)
        check(isinstance(anf_eval(lower(false_function)),RuntimeClosure),'False.elim trapped on closure creation')
        # Effectful proof hidden under an unused let remains in the parent ANF effect.
        dead=let(truth(frozenset({i%8})),lit(3));check(lower(dead).anf_eff==frozenset({i%8}))
    campaign('4A.erasure',2000,erasure)
    result['campaigns']['4A.erasure'].update(source_acc_callbacks=SOURCE_CALLBACKS,anf_acc_callbacks=ANF_CALLBACKS)
    def arithmetic(r,i):
        abits,zbits=r.randint(64,1024),r.randint(64,1024)
        a=r.getrandbits(abits)|(1<<(abits-1));z=r.getrandbits(zbits)|(1<<(zbits-1))
        if i%17==0:a=(1<<r.randint(64,1024))-1
        if i%19==0:z=(1<<r.randint(64,1024))-1
        aa,zz=limbs(a),limbs(z)
        check(integer(mul(aa,zz))==a*z,'multiplication differs from Python int')
        q,rem=divide(aa,zz);qi,ri=integer(q),integer(rem)
        check((qi,ri)==divmod(a,z) and a==qi*z+ri and 0<=ri<z,'Knuth division differs from oracle')
        check(integer(gcd(aa,zz))==math.gcd(a,z),'Euclid gcd differs from oracle')
        if i==0:
            # D6 add-back is rare in random base-2^30 inputs: force its boundary.
            u,w=[0,0,0,B//2],[1,0,B//2]
            q0,r0=divide(u,w)
            check((integer(q0),integer(r0))==divmod(integer(u),integer(w)))
            check(DIV_STATS['add_backs']>0,'Knuth add-back branch was not exercised')
        n=a*(-1 if r.randrange(2) else 1);d=z*(-1 if r.randrange(2) else 1)
        rr=Rat.make(n,d);check(rr.fraction()==Fraction(n,d),'rational reduction differs')
        check(Rat.from_prc1(rr.prc1())==rr and Rat.from_prc2(rr.prc2())==rr,'schema roundtrip')
        check(rr.prc2()=={'tag':'Rat','num':str(Fraction(n,d).numerator),'den':str(Fraction(n,d).denominator)},'noncanonical decimal bytes')
        check(Rat.make(2,4).prc1()=='1/2' and Rat.make(2,-4).prc1()=='-1/2')
        check(Rat.make(0,d)==Rat(0,(),(1,)),'noncanonical zero')
        try:Rat.make(n,0)
        except ZeroDivisionError:pass
        else:raise ValueError('zero denominator accepted')
    campaign('4B.exact_arithmetic',5000,arithmetic)
    result['campaigns']['4B.exact_arithmetic'].update(DIV_STATS)
    def arena(r,i):
        a=Arena();depth=60 if i%10==0 else r.randrange(1,61)
        leaf=a.alloc(Node('BigNat',(),(r.randrange(1<<30),r.randrange(1<<30))))
        root=leaf
        for _ in range(depth):root=a.alloc(Node('Pair',(root,root),()))
        closure=a.alloc(Node('Closure',(root,),(3,)))
        thunk=a.alloc(Node('Thunk',(closure,root),(0,)))
        promoted,forward=a.promote([root,root,closure,thunk])
        check(promoted[0]==promoted[1],'duplicate root lost sharing')
        check(len(forward)==depth+3 and len(a.result)==depth+3,'exponential promotion')
        cursor=promoted[0]
        for _ in range(depth):
            node=a.result[cursor];check(node.pointers[0]==node.pointers[1]);cursor=node.pointers[0]
        check(a.result[cursor].raw==a.scratch[leaf].raw,'raw limb followed as pointer')
        a.scratch.clear();check(all(p in a.result for n in a.result.values() for p in n.pointers),'scratch pointer escaped')
        # u32 boundary uses wide arithmetic; failure must not move the pointer.
        a.sp=(1<<32)-8;old=a.sp
        try:a.alloc(Node('BigNat',(),(1,2,3)))
        except MemoryError:pass
        else:raise ValueError('u32 pointer wrapped')
        check(a.sp==old)
        tiny=Arena();p=tiny.alloc(Node('Pair',(),(1,2,3)));tiny.limit=16
        old=tiny.rp
        try:tiny.promote([p])
        except MemoryError:pass
        else:raise ValueError('promotion ignored budget')
        check(tiny.rp==old and not tiny.result,'promotion did not roll back')
    campaign('4C.arena',3000,arena)
    return result
