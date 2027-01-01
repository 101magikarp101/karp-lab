import numpy as np,sys,itertools,scipy.sparse as sp
from scipy.optimize import linprog
from concurrent.futures import ProcessPoolExecutor
Q=list(itertools.combinations(range(17),4));QM=np.array([sum(1<<i for i in q) for q in Q]);pc=np.array([bin(x).count('1') for x in range(1<<17)])
ALL=np.arange(1<<17)
def solve(R):
    k=max(R).bit_length();m=18-k;need=197-sum(bin(r).count('1') for r in R)-k
    mq=np.array([bin(R[a]&R[b]&R[c]&R[d]).count('1') for a,b,c,d in Q]);cap=3-mq
    ok=(pc>=8)&(pc<=15)
    for q in QM[cap==0]: ok&=(ALL&q)!=q
    Y=ALL[ok];n=len(Y)
    use=np.where((cap>0))[0]
    # column generation: start with largest
    act=np.argsort(-pc[Y])[:1500];rows=use[cap[use]<=2]
    for it in range(60):
        A=sp.csr_matrix(((Y[act][None,:]&QM[rows][:,None])==QM[rows][:,None]).astype(float))
        r=linprog(-pc[Y[act]].astype(float),A_ub=A,b_ub=cap[rows],A_eq=np.ones((1,len(act))),b_eq=[m],method='highs')
        if r.status!=0: return None
        lam=-r.ineqlin.marginals;mu=-r.eqlin.marginals[0]
        red=pc[Y].astype(float)
        for j in np.where(lam>1e-9)[0]: red-=lam[j]*((Y&QM[rows[j]])==QM[rows[j]])
        ub=-r.fun+m*max(0,red.max()-mu)
        bad=np.where(red>mu+1e-7)[0]
        if len(bad)==0: break
        act=np.union1d(act[r.x>1e-9] if len(act)>6000 else act,bad[np.argsort(-red[bad])[:800]])
    return need,-r.fun,ub,n,(lam>1e-9).sum()
if __name__=='__main__':
    k=int(sys.argv[1]);M=[list(map(int,l.split())) for l in open(sys.argv[2])]
    idx=np.linspace(0,len(M)-1,int(sys.argv[3])).astype(int)
    with ProcessPoolExecutor(9) as e: res=[x for x in e.map(solve,[M[i] for i in idx]) if x]
    v=np.array([x[2] for x in res]);print('need',res[0][0],'killed by LP: %d/%d'%((v<res[0][0]-1e-6).sum(),len(v)),'quantiles',np.round(np.quantile(v,[0,.1,.25,.5,.75,.9,1]),2),'nY',int(np.mean([x[3] for x in res])),'dual nnz',int(np.mean([x[4] for x in res])))
