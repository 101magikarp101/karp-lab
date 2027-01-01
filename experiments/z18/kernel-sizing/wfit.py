import numpy as np
from prof import X,lw,K,DC,fit
W=np.rint(X[:,1]+K*K-K).astype(int)
def rep(t,l0=lw):
    s=X@t;out=[]
    for k in range(8,15):
        for w in range(140,80,-1):
            q=(K==k)&(W==w)&(s>=0)
            if q.any():
                a=np.exp(lw[q]).sum()
                if a>1e3: out.append(f'{k}@{w}:{np.log10(a):.1f}')
    return ' '.join(out)
for name,c in [('equal',{}),('12+ cheap 1e-2',{12:-2,13:-2,14:-2}),('12+ cheap 1e-3, 10 x3',{12:-3,13:-3,14:-3,10:.5,9:1,8:1}),('10 cheap',{10:-3,9:-3,8:-3}),('both cheap',{k:-3 for k in(8,9,10,12,13,14)})]:
    l=lw+np.log(10)*np.array([c.get(k,0) for k in K]);t,b=fit(X,l);print(name,'bound %.2f |'%b,rep(t),flush=True)
