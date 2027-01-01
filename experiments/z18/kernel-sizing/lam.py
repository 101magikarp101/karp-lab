import numpy as np,sys,itertools,scipy.sparse as sp
from scipy.optimize import linprog
from concurrent.futures import ProcessPoolExecutor
Q=list(itertools.combinations(range(17),4));QM=np.array([sum(1<<i for i in q) for q in Q]);ALL=np.arange(1<<17);pc=np.array([bin(x).count('1') for x in range(1<<17)])
def zeta(f):
    f=f.reshape((2,)*17)
    for a in range(17):
        s=[slice(None)]*17;t=[slice(None)]*17;s[a]=1;t[a]=0;f[tuple(s)]+=f[tuple(t)]
    return f.reshape(-1)
def solve(R,eps=0.02):
    need=76;mq=np.array([bin(R[a]&R[b]&R[c]&R[d]).count('1') for a,b,c,d in Q]);cap=3.-mq;use=np.where(mq>=1)[0];n=len(use)
    rng=np.random.default_rng(0);act=list(rng.choice(np.where((pc>=10)&(pc<=12))[0],600,replace=False))
    for it in range(120):
        A=((ALL[act][:,None]&QM[use][None,:])==QM[use][None,:]).astype(float)
        r=linprog(np.r_[cap[use]+eps,7],A_ub=sp.csr_matrix(-np.c_[A,np.ones(len(act))]),b_ub=-pc[act].astype(float),bounds=[(0,30)]*n+[(0,17)],method='highs')
        lam=r.x[:n];mu=r.x[n];f=np.zeros(1<<17);f[QM[use]]=lam;v=pc-zeta(f);b=np.where(v>mu+1e-6)[0]
        if len(b)==0: break
        act=list(set(act)|set(b[np.argsort(-v[b]+.3*rng.random(len(b)))[:300]]))
    mu=v.max();nz=np.where(lam>1e-7)[0];return 7*mu+lam@cap[use],need-7*mu,[(lam[j],Q[use[j]]) for j in nz]
if __name__=='__main__':
    M=[list(map(int,l.split())) for l in open(sys.argv[1])]
    with ProcessPoolExecutor(8) as e: R=list(e.map(solve,M))
    with open(sys.argv[2],'w') as o:
        print(len(R),file=o)
        for b,thr,L in R:
            print(thr-1e-6,len(L),file=o)
            for w,q in L: print(w,*q,file=o)
    print('bounds',[round(b,2) for b,_,_ in R],'nnz',[len(L) for _,_,L in R])
