from itertools import product,combinations_with_replacement,permutations
from math import comb,prod
import numpy as np
from scipy.optimize import linprog
from functools import reduce
from operator import and_
def cases(P,T):
 # sort anchor row sums, tie-break their opposite pair overlaps
 for d in [(11,11,11),(10,11,11)]:
  for p in product(*(range(max(0,sum(d)-v-18),min(P,min(d[j] for j in range(3) if j!=i))+1) for i,v in enumerate(d))):
   if any(d[i]==d[i+1] and p[i]>p[i+1] for i in range(2)):continue
   for t in range(min(T,min(p))+1):
    a=[18-sum(d)+sum(p)-t]+[0]*6+[t]
    for i in range(3):
     a[1<<i]=d[i]-sum(p)+p[i]+t
     a[7^(1<<i)]=p[i]-t
    if min(a)>=0:yield d,p,t,a
def feasible(case,P,T):
 d,p,t,a=case
 # y[m] counted within each Venn block. Last 8 variables place one deficient column.
 b=[i for i in range(8) if a[i]]
 R=np.array([y for y in product(*(range(min(3 if i==7 else P if i else 11,a[i])+1) for i in range(8))) if sum(y) in ([11] if 10 in d else [10,11])],dtype=int)
 if not len(R):return 0
 R=R[np.all((R@np.array([[int(i&j==j) for j in range(1,7)] for i in range(8)]))<=[P,P,T,P,T,T],axis=1)]
 if not len(R):return 0
 N=len(R)
 M=np.zeros((11,N+8));M[0,:N]=1;M[1,:N]=(R.sum(1)==10);M[2:10,:N]=R.T;M[2:10,N:]=np.eye(8);M[10,N:]=1
 B=[15,int(10 not in d)]+[v*(11-i.bit_count()) for i,v in enumerate(a)]+[1]
 U=[];D=[]
 for l in (2,3,4):
  for g in combinations_with_replacement(b,l):
   groups=[(i,g.count(i)) for i in set(g)]
   cap=prod(comb(a[i],j) for i,j in groups)
   if not cap:continue
   cap*={2:P,3:T,4:3}[l]-reduce(and_,g).bit_count()
   v=prod(np.array([comb(z,j) for z in R[:,i]]) for i,j in groups)
   if 15*min(v)>cap:return 0
   if 15*max(v)>cap:U.append(np.r_[v,np.zeros(8)]);D.append(cap)
 r=linprog(np.zeros(N+8),np.array(U) if U else None,D or None,M,B,method='highs',options={'threads':1})
 assert r.status in (0,2)
 return int(r.success)
if __name__=='__main__':
 import warnings
 warnings.filterwarnings('ignore')
 for P,T in [(7,4),(7,5),(8,5),(9,5)]:
  C=list(cases(P,T)); S=[c for c in C if feasible(c,P,T)]
  print(P,T,len(C),len(S),'max triple',sum(c[2]==T for c in C),sum(c[2]==T for c in S),'both max',sum(c[2]==T and max(c[1])==P for c in S),flush=True)
