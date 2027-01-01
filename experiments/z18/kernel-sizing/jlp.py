import numpy as np,sys,itertools,scipy.sparse as sp,random,json
from scipy.optimize import linprog
from concurrent.futures import ProcessPoolExecutor
n=18;Q=list(itertools.combinations(range(n),4));QM=np.array([sum(1<<i for i in q) for q in Q]);ALL=np.arange(1<<n);pc=np.zeros(1<<n,int)
for i in range(n): pc+=(ALL>>i)&1
def solve(P):
    m=18-len(P);P=np.array(P,dtype=int)
    cap=np.full(len(Q),3);
    for c in P: cap=cap-((c&QM)==QM)
    ok=(pc>=9)&(pc<=14)
    for q in QM[cap==0]: ok&=(ALL&q)!=q
    Y=ALL[ok];rng=np.random.default_rng(0);p12=np.where((pc[Y]==11)|(pc[Y]==12))[0];act=rng.choice(p12,min(1500,len(p12)),replace=False);use=np.where(cap>0)[0]
    best=1e9
    for it in range(60):
        A=sp.csr_matrix(((Y[act][None,:]&QM[use][:,None])==QM[use][:,None]).astype(float))
        # slack column keeps the master feasible
        r=linprog(np.r_[-pc[Y[act]].astype(float),0],A_ub=sp.hstack([A,sp.csr_matrix((len(use),1))]).tocsr(),b_ub=cap[use],A_eq=np.ones((1,len(act)+1)),b_eq=[m],method='highs')
        lam=-r.ineqlin.marginals;mu=-r.eqlin.marginals[0];red=np.zeros(1<<n);red[QM[use]]=lam;red=red.reshape((2,)*n)
        for a in range(n):
            s=[slice(None)]*n;t=[slice(None)]*n;s[a]=1;t[a]=0;red[tuple(s)]+=red[tuple(t)]
        v=pc[Y]-red.reshape(-1)[Y];ub=-r.fun+m*max(0,v.max()-mu);best=min(best,ub);bad=np.where(v>mu+1e-6)[0]
        if len(bad)==0 or best+r.fun<0.1: break
        act=np.union1d(act[(r.x[:-1]>1e-9)|(np.random.random(len(act))<.5)] if len(act)>5000 else act,bad[np.argsort(-v[bad]+rng.random(len(bad))*.02)[:600]])
    return sum(pc[P])+best
def sa(seed,N=3000000):
    import subprocess
    return None
if __name__=='__main__':
    M=[int(x) for x in open(sys.argv[1]).read().split()];random.seed(1);js=list(map(int,sys.argv[2].split(',')));rep=int(sys.argv[3])
    print('W',sum(bin(x).count('1') for x in M))
    with ProcessPoolExecutor(9) as e:
        for j in js:
            v=np.array(list(e.map(solve,[random.sample(M,j) for _ in range(rep)])));print('j',j,np.round(np.quantile(v,[0,.25,.5,.75,1]),2),flush=True)
