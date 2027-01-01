import numpy as np,os,json,sys
from scipy.optimize import minimize
NF=47;DT=50
exec(open('loop.py').read().split("if __name__")[0]) if False else None
anch={9:(95,5.534),10:(103,6.68),11:(110,8.53),12:(118,7.0),13:(125,8.63),14:(132,6.0),8:(87,4.0)}
N={};
for d in('lp','lr'):
    for k,v in json.load(open(d+'/N.json')).items(): N[k]=N.get(k,[])+v
top={8:88,9:96,10:104,11:112,12:119,13:126,14:132}
ln={}
for k,(w0,l0) in anch.items():
    ln[k,w0]=l0
    for w in range(w0,top[k]+1):
        if f'{k},{w}' in N: ln[k,w+1]=ln[k,w]-np.log10((w+1)/np.mean(N[f'{k},{w}']))
    for w in range(w0-1,70,-1):
        if f'{k},{w}' in N and (k,w+1) in ln: ln[k,w]=ln[k,w+1]+np.log10((w+1)/np.mean(N[f'{k},{w}']))
X=[];lw=[];cnt={};files=[(d,f) for d in('lp','lr') for f in os.listdir(d) if f.startswith('d_')]
for d,f in files:
    _,i,k,w=f[:-4].split('_');cnt[int(k),int(w)]=cnt.get((int(k),int(w)),0)+1
for d,f in files:
    _,i,k,w=f[:-4].split('_');k,w=int(k),int(w);a=np.fromfile(f'{d}/{f}',dtype=np.float32);a=a[:len(a)//DT*DT].reshape(-1,DT)
    if len(a)==0 or (k,w) not in ln: continue
    X.append(a[:,3:]);lw.append((a[:,2].astype(float)+ln[k,w]-np.log10(cnt[k,w]))*np.log(10))
X=np.vstack(X).astype(float);lw=np.concatenate(lw);K=np.rint(X[:,0]+197/18).astype(int);kc=np.clip(K,9,13)-9
DC=np.zeros((len(X),5));ix=2
for a in range(5):
    for b in range(a+1,5):
        DC[:,b]+=np.where(kc==a,X[:,ix],0);DC[:,a]-=np.where(kc==b,X[:,ix],0);ix+=1
DC[np.arange(len(X)),kc]=K-DC.sum(1)
def fit(F,l,ridge=1e-4):
    s=F.std(0)+1e-9;B=F/s
    def g(t):
        z=l+B@t;m=z.max();e=np.exp(z-m);S=e.sum();return m+np.log(S)+ridge*t@t,(e@B)/S+2*ridge*t
    o=minimize(g,np.zeros(F.shape[1]),jac=True,method='L-BFGS-B',options={'maxiter':3000})
    return o.x/s,o.fun/np.log(10)
def hard(F,l,t):
    s=F@t;return np.log10(np.exp(l[s>=0]).sum()+1)
if __name__=='__main__':
    t,b=fit(X,lw);print('global: bound %.2f hard %.2f'%(b,hard(X,lw,t)),len(X))
    for m in range(0,5):
        n10,n12=m+1,m
        sel=(DC[:,0]==0)&(DC[:,4]==0)&(DC[:,1]<=n10)&(DC[:,3]<=n12)&(K>=10)&(K<=12)
        if m==0: sel&=(K<=11)
        ex=np.stack([DC[:,1]-10*n10/18,DC[:,3]-12*n12/18,(K==10)-n10/18,(K==12)-n12/18],1)
        F=np.hstack([X,ex])[sel];l=lw[sel];t2,b2=fit(F,l);_,b1=fit(X[sel],l)
        print(f'profile 12x{n12} 10x{n10}: n={sel.sum()} bound old-features {b1:.2f} with profile {b2:.2f} hard {hard(F,l,t2):.2f}')
