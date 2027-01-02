import sys; sys.path.insert(0,'experiments/z2')  # run from the repository root
import classes as C, numpy as np
from multiprocessing import Pool
from scipy.optimize import milp,LinearConstraint,Bounds
def mi(p):
    eq,beq,ub,bub=C.build(*p);N=eq.shape[1]
    s=milp(np.zeros(N),constraints=[LinearConstraint(eq,beq,beq),LinearConstraint(ub,-np.inf,bub)],integrality=np.ones(N),bounds=Bounds(0,np.inf),options={'time_limit':20});return s.status
def init(c): C.setup(33,198,c)
if __name__=='__main__':
    init([6,7]); S=C.sizes()
    with Pool(8,init,([6,7],)) as p:
        P=[(a,b) for i,a in enumerate(S) for b in S[:i+1]]; L=[q for q,f in zip(P,p.imap(C.test,P,64)) if f]
    print(L); print('integer status (2 = infeasible):',[mi(q) for q in L])
    for cut in ([5,6,7],[6,7,8]):
        init(cut); S=C.sizes(); g=(lambda s:(s[0]+s[1],s[2],s[3])) if cut[0]==5 else (lambda s:(s[0],s[1],s[2]+s[3]))
        W=[(a,b) for q in L for a in S if g(a)==q[0] for b in S if g(b)==q[1]]
        with Pool(8,init,(cut,)) as p: F=[q for q,f in zip(W,p.imap(C.test,W,8)) if f]
        print(cut,'refined pairs',len(W),'left',F,flush=True)
