import numpy as np
from chain import *
# sanity: rotDephase (N=2), rotThree (N=3), and the pinch-then-rotate candidates
D0=np.array([[.6,.8],[0,0]]); D1=np.array([[0,0],[.8,-.6]])
print('rotDephase', dims([D0,D1]))
F0=np.array([[0,.6,.8],[0,0,0],[0,0,0]]); F1=np.array([[0,0,0],[0,.8,-.6],[0,0,0]]); F2=np.array([[0,0,0],[0,0,0],[1,0,0]])
print('rotThree', dims([F0,F1,F2]))
def pinchU(n,a=.6,b=.8):
    U=np.zeros((n,n))
    for j in range(n-2): U[j+1,j]=1
    U[0,n-2]=a; U[n-1,n-2]=b; U[0,n-1]=b; U[n-1,n-1]=-a
    assert np.allclose(U.T@U,np.eye(n))
    E=np.zeros((n,n)); E[0,0]=1
    return [E@U,(np.eye(n)-E)@U]
for n in range(2,9):
    K=pinchU(n); assert is_channel(K); d=dims(K); print(n,'pinchU',d,'L=',len(d)-2,'2n-2=',2*n-2)
