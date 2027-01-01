# Which local caps force z(18;4) < W?  Lines S(d;c_1..c_d)=sum G(d,c_j)+mu(d-W/18), G antisymmetric, sums to 0 over 36 lines.
# A degree multiset is impossible if its k largest columns carry core weight >= T[k] for some k.
import sys,numpy as np
from scipy.optimize import linprog
from cert_lp import CC
LO,HI=5,18
def solve(W,T,verbose=False,box=30.0):
    D=range(LO,HI+1);idx={};
    for a in D:
        for b in D:
            if a<b: idx[a,b]=len(idx)
    n=len(idx)+1  # + mu ; last var eps
    def row(d,cs):
        r=np.zeros(n+1)
        for c in cs:
            if c>d: r[idx[d,c]]+=1
            elif c<d: r[idx[c,d]]-=1
        r[len(idx)]=d-W/18;r[n]=-1
        return r
    def worst(x,d):
        g=lambda c: 0 if c==d else (x[idx[d,c]] if c>d else -x[idx[c,d]])
        # dp over descending c: state (k,sum)->(cost,list)
        cur={(0,0):(0.0,())}
        for c in range(HI,LO-1,-1):
            gc=g(c);new=dict(cur)
            # unbounded addition of c, in order of k
            for k in range(0,d):
                for (kk,s) in [q for q in new if q[0]==k]:
                    v,l=new[kk,s];k2=k+1;s2=s+c-1
                    if s2>=(T.get(k2,10**9) if (k2<11 or d<=T.get("dmax",18)) else CC[k2]+1): continue
                    q=(k2,s2);v2=v+gc
                    if q not in new or v2<new[q][0]-1e-12:new[q]=(v2,l+(c,))
            cur=new
        best=min(((v,l) for (k,s),(v,l) in cur.items() if k==d),default=None)
        return best
    A=[];seen=set()
    for d in D:
        pass
    x=np.zeros(n+1)
    for (a,b),i in idx.items(): x[i]=a-b
    x[len(idx)]=-12.5
    bounds=[(-box,box)]*n+[(None,1.0)]
    for it in range(400):
        add=0;low=1e9
        for d in D:
            w=worst(x,d)
            if w is None: continue
            v=w[0]+x[len(idx)]*(d-W/18);low=min(low,v)
            if v<x[n]-1e-7 or it==0:
                key=(d,w[1])
                if key not in seen: seen.add(key);A.append(row(d,w[1]));add+=1
        if add==0: break
        r=linprog(np.r_[np.zeros(n),-1.0],A_ub=-np.array(A),b_ub=np.zeros(len(A)),bounds=bounds,method='highs')
        x=r.x
        if x[n]<1e-7: 
            # dual: tight types
            lam=-r.ineqlin.marginals;ks=list(seen)
            return None,[(round(l,3),row_) for l,row_ in zip(lam,A) if l>1e-6]
    return x,(idx,len(A),it)
def show(row,idx,W):pass
if __name__=="__main__":
    base={1:18,2:35,3:52,4:54,5:62,6:72,7:82,8:91,9:97}
    for W,t11 in ((201,113),(200,112),(199,111),(198,110),(197,110)):
        for t10 in (108,107,106,105,104,103):
            T=dict(base);T[10]=t10;T[11]=t11
            x,info=solve(W,T)
            if x is None:
                # decode the fractional obstruction
                print(W,'11@%d 10@%d'%(t11,t10),'INFEASIBLE',flush=True)
            else: print(W,'11@%d 10@%d'%(t11,t10),'ok eps=%.4f mu=%.3f cuts=%d'%(x[-1],x[-2],info[1]),flush=True);break
