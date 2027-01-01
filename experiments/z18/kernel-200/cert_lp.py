# LP for an integer certificate of the degree reduction, one cap per line degree.
import sys,json,numpy as np
from math import comb,floor
from fractions import Fraction as F
from scipy.optimize import linprog
def count_cap(k):  # sum C(t,4) <= 2 C(k,4) over 17 rows, tangent lines of C(t,4)
    best=17*k
    for a in range(0,k):
        s=comb(a+1,4)-comb(a,4);b=comb(a,4)-s*a
        if s>0: best=min(best,(2*comb(k,4)-17*b)//s)
    return best
CC={k:count_cap(k) for k in range(0,19)}
def build(W,opts,boxG=40):
    idx={};n=0
    for a in range(19):
        for b in range(a+1,19): idx[a,b]=n;n+=1
    mu=n;n+=1;lam=n;n+=19;be=n;n+=19;ga=n;n+=19;eps=n;n+=1
    A=[];B=[]
    def g(r,d,c,s):
        if c>d:r[idx[d,c]]+=s
        elif c<d:r[idx[c,d]]-=s
    for d in range(19):
        k,cap=opts.get(d,(d,CC[d]))
        cm=18 if k==0 else min(18,(cap+k)//k)
        for c in range(19):
            r=np.zeros(n);g(r,d,c,-1);r[lam+d]=-c;r[be+d]=1;A.append(r);B.append(0)
            if d>k and c<=cm: r=np.zeros(n);g(r,d,c,-1);r[ga+d]=1;A.append(r);B.append(0)
        r=np.zeros(n);r[be+d]=-k;r[lam+d]=cap+k;r[ga+d]=-(d-k);r[mu]=-(d-W/18);r[eps]=1;A.append(r);B.append(0)
    c=np.zeros(n);c[eps]=-1
    bd=[(-boxG,boxG)]*len(idx)+[(-100,100)]+[(0,100)]*19+[(-2000,2000)]*38+[(None,1)]
    r=linprog(c,A_ub=np.array(A),b_ub=B,bounds=bd,method='highs')
    return r,idx,(mu,lam,be,ga,eps)
if __name__=="__main__":
    print(CC)
    for W,a11,ex in ((201,111,{}),(200,110,{}),(199,110,{10:(10,104)}),(199,110,{10:(10,105)}),(198,109,{10:(10,103)}),(201,111,{10:(10,108)})):
        for d12 in (1,0):
            o={11:(11,a11)};o.update(ex)
            if d12:o[12]=(11,a11)
            r,*_=build(W,o);print(W,a11,ex,'d12 via 11' if d12 else 'd12 counting',-r.fun)
