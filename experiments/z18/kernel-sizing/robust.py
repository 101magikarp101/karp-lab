import numpy as np,sys,scipy.sparse as sp
from scipy.optimize import linprog
from concurrent.futures import ProcessPoolExecutor
from lam import Q,QM,ALL,pc,zeta
C=[tuple(map(int,l.split())) for l in open('all4000.txt')];QI=np.array(Q)
pc11=np.array([bin(x).count('1') for x in range(2048)])
def caps(rows):
    R=np.array(rows);return 3-pc11[R[QI[:,0]]&R[QI[:,1]]&R[QI[:,2]]&R[QI[:,3]]].astype(float)
def job(a):
    i,sh=a;c=C[i];T=c[8:];G=[]
    for d in C:
        D=list(d[8:]);com=[t for t in T if t in D]
        if len(com)<sh: continue
        rest=[x for x in D if x not in com];al=[t if t in com else None for t in T]
        # align the others by overlap
        for p in range(9):
            if al[p] is None:
                x=max(rest,key=lambda x:pc11[x&T[p]]);rest.remove(x);al[p]=x
        G.append(list(c[:8])+al)
    rng=np.random.default_rng(i)
    if len(G)>250: G=[G[j] for j in rng.choice(len(G),250,replace=False)]
    K=np.array([caps(g) for g in G]);use=np.where(K.min(0)<=2)[0];n=len(use);m=len(G);K=K[:,use];act=list(rng.choice(np.where((pc>=10)&(pc<=12))[0],600,replace=False))
    for it in range(70):
        A=((ALL[act][:,None]&QM[use][None,:])==QM[use][None,:]).astype(float)
        # hinge variables h_s >= 7mu + lam.cap_s - 75.9, capped use of outliers by weight
        r=linprog(np.r_[np.full(n,1e-3),0,np.ones(m)],A_ub=sp.bmat([[sp.csr_matrix(-A),sp.csr_matrix(-np.ones((len(act),1))),None],[sp.csr_matrix(K),sp.csr_matrix(np.full((m,1),7.)),-sp.eye(m)]]).tocsr(),b_ub=np.r_[-pc[act].astype(float),np.full(m,75.9)],bounds=[(0,30)]*n+[(0,17)]+[(0,None)]*m,method='highs')
        lam=r.x[:n];mu=r.x[n];f=np.zeros(1<<17);f[QM[use]]=lam;v=pc-zeta(f);b=np.where(v>mu+1e-6)[0]
        if len(b)==0: break
        act=list(set(act)|set(b[np.argsort(-v[b]+.3*rng.random(len(b)))[:300]]))
    mu=v.max();k=(7*mu+K@lam<76-1e-6).sum();return sh,m,int(k),it
if __name__=='__main__':
    J=[(i,sh) for sh in (7,6,5) for i in (1000,4000,7000)]
    with ProcessPoolExecutor(6) as e:
        for r in e.map(job,J): print('share>=%d rows: group %d, killed by one weight function %d (rounds %d)'%r,flush=True)
