"""Weight 198: lines that cross eleven lines of degree 11 may have slack 0, all others need slack eps. Floating point.
eps > 0 means that every line is of the first kind, so the matrix is 11-regular on both sides."""
import numpy as np
from scipy.optimize import linprog
CAP={1:17,2:34,3:51,4:53,5:61,6:71,7:81,8:90,9:97}
def run(W,c10,c11,eq,lo=5,hi=17,box=60.,it=400):
    D=range(lo,hi+1);idx={}
    for a in D:
        for b in D:
            if a<b:idx[a,b]=len(idx)
    n=len(idx)+1
    def cap(d,k): return CAP[k]+k if 1<=k<=9 else c10(d) if k==10 else c11(d) if k==11 else 18*k
    def row(d,cs):
        r=np.zeros(n+1)
        for c in cs:
            if c>d:r[idx[d,c]]+=1
            elif c<d:r[idx[c,d]]-=1
        r[n-1]=d-W/18;r[n]=0 if sum(c==11 for c in cs)>=11 else -1;return r
    def worst(x,d): # state: lines, load, number of 11s
        g=lambda c:0 if c==d else (x[idx[d,c]] if c>d else -x[idx[c,d]])
        cur={(0,0,0):(0.,())}
        for c in range(hi,lo-1,-1):
            gc=g(c);new=dict(cur)
            for k in range(d):
                for q in [q for q in new if q[0]==k]:
                    v,l=new[q];s=q[1]+c;e=min(11,q[2]+(c==11))
                    if s>cap(d,k+1) :continue
                    t=(k+1,s,e)
                    if t not in new or v+gc<new[t][0]-1e-12:new[t]=(v+gc,l+(c,))
            cur=new
        return [min(((v,l) for q,(v,l) in cur.items() if q[0]==d and (q[2]>=11)==z),default=None) for z in (False,True)]
    x=np.zeros(n+1);A=[];P=[];seen=set()
    for (a,b),i in idx.items():x[i]=a-b
    x[n-1]=-12.5
    for t in range(it):
        add=0
        for d in D:
          for z,w in enumerate(worst(x,d)):
            if w and (w[0]+x[n-1]*(d-W/18)<(0 if z else x[n])-1e-7 or t==0) and (d,w[1]) not in seen:
                seen.add((d,w[1]));A.append(row(d,w[1]));P.append((d,w[1]));add+=1
        if not add:break
        r=linprog(np.r_[np.zeros(n),-1.],A_ub=-np.array(A),b_ub=np.zeros(len(A)),bounds=[(-box,box)]*n+[(None,1.)],method='highs');x=r.x
        if x[n]<1e-7:
            y=-r.ineqlin.marginals;return 0,[(round(float(m),3),p) for m,p in zip(y,P) if m>1e-3]
    return round(float(x[n]),4),t

T=lambda a,b,c:(lambda d:a if d<=11 else b if d<=12 else c if d<=13 else 999)
for nm,c10,c11 in [('10:112 all, 11:121 d<=13',lambda d:112,T(121,121,121)),('10:112 d<=13',lambda d:112 if d<=13 else 115,T(121,121,121)),('10:112, 11:121 d<=12',lambda d:112,T(121,121,999)),('10:113',lambda d:113,T(121,121,121)),('10:112 11:121,122,122',lambda d:112,T(121,122,122))]:
    print(nm,run(198,c10,c11,None),flush=True)
