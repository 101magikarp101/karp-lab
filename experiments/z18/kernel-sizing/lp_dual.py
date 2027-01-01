import numpy as np,sys,itertools,scipy.sparse as sp,collections
from scipy.optimize import linprog
import config_lp
from config_lp import Q,QM,pc,ALL
def dual(R,slack=0.02):
    k=max(R).bit_length();m=18-k;need=197-sum(bin(r).count('1') for r in R)-k
    mq=np.array([bin(R[a]&R[b]&R[c]&R[d]).count('1') for a,b,c,d in Q]);cap=3-mq;ok=(pc>=6)&(pc<=15)
    for q in QM[cap==0]: ok&=(ALL&q)!=q
    Y=ALL[ok];use=np.where(cap>0)[0];act=list(np.argsort(-pc[Y])[:800])
    # min sum lam (sparsity) s.t. bound <= need-slack
    for it in range(80):
        A=((Y[act][:,None]&QM[use][None,:])==QM[use][None,:]).astype(float);n=len(use)
        r=linprog(np.r_[np.ones(n),0],A_ub=sp.vstack([sp.csr_matrix(-np.c_[A,np.ones(len(act))]),sp.csr_matrix(np.r_[cap[use].astype(float),m][None])]),b_ub=np.r_[-pc[Y[act]].astype(float),need-slack],bounds=[(0,None)]*n+[(None,None)],method='highs')
        if r.status!=0: return None
        lam=r.x[:n];mu=r.x[n];v=pc[Y].astype(float)
        for j in np.where(lam>1e-9)[0]: v-=lam[j]*((Y&QM[use[j]])==QM[use[j]])
        bad=np.where(v>mu+1e-6)[0]
        if len(bad)==0: break
        act=list(set(act)|set(bad[np.argsort(-v[bad])[:400]]))
    nz=np.where(lam>1e-7)[0];return need,mu,[(round(lam[j],3),mq[use[j]],Q[use[j]]) for j in nz],int((cap==0).sum())
for f in sys.argv[1:]:
    M=[list(map(int,l.split())) for l in open(f)]
    for R in M[:3]:
        R=sorted(R,key=lambda x:-bin(x).count('1'));d=dual(R)
        if d is None: print('none');continue
        need,mu,L,z=d;print(f,'need',need,'mu %.3f'%mu,'nnz',len(L),'sum %.2f'%sum(a for a,_,_ in L),'by m',dict(collections.Counter(int(m) for _,m,_ in L)),'zero-cap quads',z);print('  ',sorted(collections.Counter(a for a,_,_ in L).items(),key=lambda x:-x[1])[:8])
