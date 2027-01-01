import numpy as np,sys,itertools
from scipy.optimize import linprog
from concurrent.futures import ProcessPoolExecutor
Q=list(itertools.combinations(range(17),4));QM=np.array([sum(1<<i for i in q) for q in Q]);ALL=np.arange(1<<17);pc=np.array([bin(x).count('1') for x in range(1<<17)])
def zeta(f):
    f=f.reshape((2,)*17).copy()
    for a in range(17):
        s=[slice(None)]*17;t=[slice(None)]*17;s[a]=1;t[a]=0;f[tuple(s)]+=f[tuple(t)]
    return f.reshape(-1)
def solve(a):
    R,mode=a;k=max(R).bit_length();m=18-k;need=197-k-sum(bin(r).count('1') for r in R);t=np.array([bin(r).count('1') for r in R]);hi=(t>=np.sort(t)[::-1][7]).astype(int)
    mq=np.array([bin(R[a]&R[b]&R[c]&R[d]).count('1') for a,b,c,d in Q])
    if mode==0: cl=mq
    elif mode==1: cl=mq*5+np.array([hi[list(q)].sum() for q in Q])
    elif mode==2: cl=mq*30+np.array([min(29,max(0,t[list(q)].sum()-12)) for q in Q])
    elif mode==3: # m and number of pairs with big overlap
        pr=np.array([[bin(R[x]&R[y]).count('1') for y in range(17)] for x in range(17)]);cl=mq*40+np.array([min(39,sum(pr[x][y] for x,y in itertools.combinations(q,2))) for q in Q])
    u,cl=np.unique(cl,return_inverse=True);C=len(u);N=np.zeros((1<<17,C))
    for j in range(C):
        f=np.zeros(1<<17);f[QM[cl==j]]=1;N[:,j]=zeta(f)
    capc=np.bincount(cl,weights=3-mq,minlength=C);S=np.where((pc>=7)&(pc<=14))[0]
    act=[x for s in range(7,15) for x in np.random.default_rng(0).choice(np.where(pc==s)[0],20)];lo=0
    for it in range(200):
        # vars g(C)>=0, mu ; min m*mu+cap.g ; |y| <= mu+N.g
        r=linprog(np.r_[capc,m],A_ub=-np.c_[N[act],np.ones(len(act))],b_ub=-pc[act].astype(float),bounds=[(0,None)]*C+[(None,None)],method='highs')
        g,mu=r.x[:C],r.x[C];v=pc[S]-N[S]@g;ub=capc@g+m*v.max()
        bad=S[np.argsort(-v)[:60]];
        if v.max()<=mu+1e-6: break
        act=act+list(bad)
    return need,ub,g
if __name__=='__main__':
    M=[list(map(int,l.split())) for l in open(sys.argv[1])];n=int(sys.argv[2]);idx=np.linspace(0,len(M)-1,n).astype(int)
    for mode in map(int,sys.argv[3].split(',')):
        with ProcessPoolExecutor(9) as e: res=list(e.map(solve,[(M[i],mode) for i in idx]))
        v=np.array([x[1] for x in res]);print('mode',mode,'need',res[0][0],'dead %d/%d'%((v<res[0][0]-1e-6).sum(),n),np.round(np.quantile(v,[0,.1,.25,.5,.75,.9,1]),2),flush=True)
        if mode==0: print(np.round(np.array([x[2] for x in res[:8]]),4))
