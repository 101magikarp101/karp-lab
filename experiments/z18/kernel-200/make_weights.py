import sys,edge2,json
from edge2 import *
import numpy as np
edge2.LO=0
def run(W,t11,t10,dm,sc):
    INF=10**6
    T={k:INF for k in range(1,19)};T.update({k:CC[k]+1 for k in range(1,9)});T.update({9:98,10:t10})
    edge2.CC.update({k:INF for k in range(11,19)});T[11]=t11;T["dmax"]=dm
    x,i=solve(W,T)
    if x is None: print(W,t11,t10,dm,'no');return
    print(W,t11,t10,dm,'eps %.3f mu %.2f'%(x[-1],x[-2]),flush=True)
    idx=i[0];G=[[0]*19 for _ in range(19)]
    for (a,b),j in idx.items():
        v=round(sc*x[j]);G[a][b]=v;G[b][a]=-v
    json.dump(dict(W=W,t11=t11,t10=t10,dm=dm,G=G,mu=round(sc*x[-2])),open('G%d.json'%W,'w'))
run(*map(int,sys.argv[1:]))
