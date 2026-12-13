"""Look for nearly constant quadratic forms before looking at any paired outcome."""
from dataclasses import dataclass
import numpy as np


@dataclass
class Frame:
    count: int
    modes: np.ndarray
    gap: float
    miss: float

    def digest(self):
        return dict(count=self.count,gap=self.gap,miss=self.miss)


def quadratic(rows):
    i,j = np.triu_indices(rows.shape[1])
    scale = np.where(i==j,1.,np.sqrt(2.))
    features = rows[:,i]*rows[:,j]*scale
    features -= features.mean(axis=0)
    _,s,basis = np.linalg.svd(features,full_matrices=False)
    return i,j,scale,s,basis


def find(rows,strict):
    i,j,scale,s,basis = quadratic(rows)
    empty = np.empty((6,0),complex)
    if len(s)!=21 or s[0]<=1e-13:
        return Frame(0,empty,0.,0.)
    gap = s[:-1]/np.maximum(s[1:],s[0]*1e-12)
    split = int(np.argmax(gap))
    edge = float(gap[split])
    if strict:
        k = int(np.sum(s<=s[0]*1e-10))
    else:
        k = len(s)-split-1 if edge>=1.8 else 0
    if k<1 or k>3:
        return Frame(0,empty,edge,0.)
    # Each row of the right singular vectors is in the orthonormal basis
    # for symmetric matrices. Undo sqrt(2) only on off-diagonal entries.
    combinations = np.random.default_rng(1213).normal(size=(12,k))@basis[-k:]
    matrices = np.zeros((len(combinations),6,6))
    matrices[:,i,j] = combinations/scale
    matrices[:,j,i] = combinations/scale
    _,vec = np.linalg.eigh(matrices)
    modes = vec[:,:,::2]+1j*vec[:,:,1::2]
    length = abs(rows@modes)**2
    deviation = np.mean((length-1)**2,axis=1)
    order = np.argsort(deviation,axis=1,kind="stable")[:,:k]
    loss = np.take_along_axis(deviation,order,axis=1).sum(axis=1)
    choice = int(np.argmin(loss))
    return Frame(k,modes[choice][:,order[choice]],edge,float(loss[choice]))


def library(frame,replace):
    u = frame.modes
    if replace:
        base = np.eye(6)
        u = (base[:,::2]+1j*base[:,1::2])[:,:frame.count]
    return np.column_stack((u,u.conj()))


def propose(x,y,t,left,right,method):
    a = library(left,method in ("dropL","flat"))
    b = library(right,method in ("dropR","flat"))
    ab = (x@a)[:,:,None]*(y@b)[:,None,:]
    norm = np.sum(abs(ab)**2,axis=0)
    cross = np.sum(ab.conj()*t[:,None,None],axis=0)
    c = np.divide(cross,norm,out=np.zeros_like(cross),where=norm>1e-12)
    gains = (c*cross.conj()).real
    i,j = map(int,np.unravel_index(np.argmax(gains),gains.shape))
    return (a[:,i]*c[i,j],b[:,j]),dict(i=i,j=j,count=int(norm.size),gain=float(gains[i,j]))
