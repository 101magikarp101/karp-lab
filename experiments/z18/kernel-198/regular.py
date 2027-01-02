# W given: which caps leave only the all-11 (regular) degree pattern? eps>0 means every other pattern is impossible.
import sys, numpy as np
from scipy.optimize import linprog
CAP={1:17,2:34,3:51,4:53,5:61,6:71,7:81,8:90,9:97}
LO,HI=5,17
def run(W,c10,c11,free,box=60.,it=400,low=LO):
    D=range(low,HI+1); idx={}
    for a in D:
        for b in D:
            if a<b: idx[a,b]=len(idx)
    n=len(idx)+1
    def cap(d,k):
        if k<=9: return CAP.get(k,0)+k
        if k==10: return c10(d)
        if k==11: return c11(d)
        return 18*k
    def row(d,cs):
        r=np.zeros(n+1)
        for c in cs:
            if c>d: r[idx[d,c]]+=1
            elif c<d: r[idx[c,d]]-=1
        r[n-1]=d-W/18; r[n]=0 if (d,cs) in free else -1
        return r
    def worst(x,d):
        g=lambda c:0 if c==d else (x[idx[d,c]] if c>d else -x[idx[c,d]])
        cur={(0,0):[(0.0,())]}
        for c in range(HI,low-1,-1):
            gc=g(c); new={q:list(v) for q,v in cur.items()}
            for k in range(d):
                for (kk,s) in [q for q in new if q[0]==k]:
                    if s+c>cap(d,k+1): continue
                    q=(k+1,s+c); L=new.get(q,[])+[(v+gc,l+(c,)) for v,l in new[kk,s]]
                    L=sorted(set(L))[:2]; new[q]=L
            cur=new
        return sorted(t for (k,s),L in cur.items() if k==d for t in L)[:4]
    x=np.zeros(n+1);A=[];P=[];seen=set()
    for (a,b),i in idx.items():x[i]=a-b
    x[n-1]=-12.5
    for t in range(it):
        add=0
        for d in D:
            for v,l in worst(x,d):
                if v+x[n-1]*(d-W/18)<(0 if (d,l) in free else x[n])-1e-7 or t==0:
                    if (d,l) not in seen: seen.add((d,l));A.append(row(d,l));P.append((d,l));add+=1
        if not add:break
        r=linprog(np.r_[np.zeros(n),-1.0],A_ub=-np.array(A),b_ub=np.zeros(len(A)),bounds=[(-box,box)]*n+[(None,1.0)],method='highs');x=r.x
        if x[n]<1e-7:
            y=-r.ineqlin.marginals; return 0,[(round(float(m),3),p) for m,p in zip(y,P) if m>1e-6]
    return x[n],t
if __name__=='__main__':
    R={(11,(11,)*11)}
    T=lambda *v:(lambda d:v[0] if d<=11 else v[1] if d<=13 else v[2])
    for name,c10,c11 in [('11:121/121/-  10:114',T(114,114,115),T(121,121,198)),('11:121/122/- 10:114',T(114,114,115),T(121,122,198)),('11:121/121 10:113',T(113,113,115),T(121,121,198)),('11:121/122 10:113',T(113,113,115),T(121,122,198)),('11:121/120',T(114,114,115),T(121,120,198))]:
        e,i=run(198,c10,c11,R); print('198',name,'margin',round(float(e),4),i,flush=True)
