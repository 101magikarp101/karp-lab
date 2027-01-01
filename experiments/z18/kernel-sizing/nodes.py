import numpy as np,sys,math
from concurrent.futures import ProcessPoolExecutor
from scipy.optimize import linprog
import scipy.sparse as sp
from config_lp import Q,QM,pc,ALL
def cert(R,W):
    """sparse integer certificate: terms (mask,w,cap), D, mu with 7mu+sum w cap < D*need, valid for all y"""
    k=max(R).bit_length();m=18-k;need=W-sum(bin(r).count('1') for r in R)-k
    mq=np.array([bin(R[a]&R[b]&R[c]&R[d]).count('1') for a,b,c,d in Q]);cap=3-mq;zero=QM[cap==0];ok=np.ones(1<<17,bool)
    for q in zero: ok&=(ALL&q)!=q
    Y=ALL[ok];use=np.where(cap>0)[0];act=list(np.argsort(-pc[Y])[:800]);n=len(use)
    for it in range(80):
        A=((Y[act][:,None]&QM[use][None,:])==QM[use][None,:]).astype(float)
        r=linprog(np.r_[np.ones(n),0],A_ub=sp.vstack([sp.csr_matrix(-np.c_[A,np.ones(len(act))]),sp.csr_matrix(np.r_[cap[use].astype(float),m][None])]),b_ub=np.r_[-pc[Y[act]].astype(float),need-.15],bounds=[(0,None)]*n+[(0,17)],method='highs')
        if r.status!=0: return None
        lam=r.x[:n];mu=r.x[n];v=pc[Y].astype(float)
        for j in np.where(lam>1e-9)[0]: v-=lam[j]*((Y&QM[use[j]])==QM[use[j]])
        b=np.where(v>mu+1e-6)[0]
        if len(b)==0: break
        act=list(set(act)|set(b[np.argsort(-v[b])[:400]]))
    D=400;nz=np.where(lam>1e-7)[0];T=[(int(QM[use[j]]),math.ceil(lam[j]*D),int(cap[use[j]])) for j in nz];v=D*pc[Y]
    for q,w,_ in T: v=v-w*((Y&q)==q)
    mu=int(v.max());assert m*mu+sum(w*c for _,w,c in T)<D*need
    return m,need,D,mu,[(int(z),D*17,0) for z in zero],T
def dfs(c):
    m,need,D,mu,Z,T=c;ord0=sorted(Z)+sorted(T,key=lambda t:-t[1]);cnt=[0,0]
    def go(i,a,inc,acc):
        cnt[0]+=1;acc=sum(x[1] for x in ord0 if x[0]&inc==x[0])
        if D*bin(a).count('1')<=mu+acc: return True
        # pick unhit term with fewest undecided rows, biggest weight
        best=None
        for t in ord0:
            if t[0]&a==t[0] and t[0]&~inc:
                u=bin(t[0]&~inc).count('1');key=(0 if t[1]>=D*17 else 1,u,-t[1])
                if best is None or key<best[0]: best=(key,t)
        if best is None: raise Exception('invalid')
        t=best[1];cnt[1]+=1;q=t[0]&~inc;i2=inc
        for r in range(17):
            if q>>r&1: go(0,a&~(1<<r),i2,acc);i2|=1<<r
        if t[1]<D*17:
            g=sum(x[1] for x in ord0 if x[0]&i2==x[0] and x[0]&~inc);go(0,a,i2,acc+g)
        return True
    go(0,(1<<17)-1,0,0);return cnt[0]
def job(a):
    R,W=a;c=cert(R,W);return None if c is None else (len(c[4]),len(c[5]),dfs(c))
if __name__=='__main__':
    for f,W in (('m111.txt',199),('ty_11_110.txt',197)):
        M=[list(map(int,l.split())) for l in open(f)][:18]
        with ProcessPoolExecutor(9) as e: r=[x for x in e.map(job,[(R,W) for R in M])]
        g=[x for x in r if x];n=sorted(x[2] for x in g);print(f,W,'certified %d/%d'%(len(g),len(r)),'zero sets',np.mean([x[0] for x in g]).round(1),'extra sets median',int(np.median([x[1] for x in g])),'steps min/median/max',n[0],n[len(n)//2],n[-1],flush=True)
