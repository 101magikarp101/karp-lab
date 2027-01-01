import numpy as np,sys,itertools,scipy.sparse as sp,random
from math import comb
from scipy.optimize import linprog
from concurrent.futures import ProcessPoolExecutor
def slp(R,kap,dual=False,smin=9,smax=13):
    """symmetrised outside LP: first kap rows known, rest only via column counts"""
    k=max(R).bit_length();m=18-k;u=17-kap;K=R[:kap];col=[sum(1<<i for i in range(kap) if K[i]>>c&1) for c in range(k)];T=[sum(r>>c&1 for r in R[kap:]) for c in range(k)]
    Y=[(y,j) for y in range(1<<kap) for j in range(u+1) if smin<=bin(y).count('1')+j<=smax]
    ym=np.array([y for y,_ in Y]);yj=np.array([j for _,j in Y]);sz=np.array([bin(y).count('1') for y in ym])+yj
    rows=[];cap=[];lab=[]
    for a in range(0,5):
        j=4-a
        if j>u: continue
        cj=np.array([comb(t,j) for t in range(u+1)],float)
        for A in itertools.combinations(range(kap),a):
            am=sum(1<<i for i in A);c=3*comb(u,j)-sum(comb(T[x],j) for x in range(k) if col[x]&am==am)
            v=np.where(ym&am==am,cj[yj],0);rows.append(sp.csr_matrix(v));cap.append(c);lab.append((am,j))
    for i in range(kap):
        rows.append(sp.csr_matrix(((ym>>i)&1).astype(float)));cap.append(11-bin(K[i]).count('1'));lab.append(('row',i))
    rows.append(sp.csr_matrix(yj.astype(float)));cap.append(sum(11-bin(r).count('1') for r in R[kap:]));lab.append(('rest',0))
    A=sp.vstack(rows).tocsc();cap=np.array(cap,float)
    act=np.argsort(-sz)[:3000] if len(Y)>6000 else np.arange(len(Y))
    for it in range(40):
        r=linprog(-sz[act].astype(float),A_ub=A[:,act],b_ub=cap,A_eq=np.ones((1,len(act))),b_eq=[m],method='highs')
        if r.status==2:
            if len(act)==len(Y): return -1.
            act=np.arange(len(Y));continue
        lam=np.maximum(0,-r.ineqlin.marginals);mu=-r.eqlin.marginals[0];red=sz-A.T@lam;bad=np.where(red>mu+1e-7)[0]
        if len(bad)==0: break
        act=np.union1d(act,bad[np.argsort(-red[bad])[:1500]])
    return -r.fun if not dual else (-r.fun,lam,mu,lab,cap)
def job(a): R,kap=a;return slp(R,kap)
if __name__=='__main__':
    M=[sorted(map(int,l.split()),key=lambda x:-bin(x).count('1')) for l in open(sys.argv[1])];n=int(sys.argv[2]);ks=list(map(int,sys.argv[3].split(',')))
    idx=np.linspace(0,len(M)-1,n).astype(int);k=max(M[0]).bit_length();need=197-k-sum(bin(r).count('1') for r in M[0])
    with ProcessPoolExecutor(9) as e:
        for kap in ks:
            v=np.array(list(e.map(job,[(M[i],kap) for i in idx])));print('kappa',kap,'need',need,'dead %d/%d'%((v<need-1e-6).sum(),n),'quantiles',np.round(np.quantile(v,[0,.1,.25,.5,.75,.9,1]),2),flush=True)
