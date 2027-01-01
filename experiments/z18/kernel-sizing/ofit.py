import numpy as np,ctypes,glob,sys,time
from scipy.optimize import minimize
from prof import ln
L=ctypes.CDLL('./oval.so');NF=47;NB=24
D=np.ctypeslib.ndpointer(float,flags='C');I=np.ctypeslib.ndpointer(np.int32,flags='C')
L.load.argtypes=[ctypes.c_int,I,I,np.ctypeslib.ndpointer(np.uint32,flags='C')];L.evalv.argtypes=[D,D,D];L.setT.argtypes=[ctypes.c_double]
def read(pat='ob/d_*.bin'):
    X=[];lw=[];k=[];w=[];R=[];fs=sorted(glob.glob(pat));cnt={}
    for f in fs: _,i,a,b=f.split('/')[-1][:-4].split('_');cnt[a,b]=cnt.get((a,b),0)+1
    for f in fs:
        _,i,a,b=f.split('/')[-1][:-4].split('_');d=np.fromfile(f,dtype=np.float32).reshape(-1,50);m=np.fromfile(f+'.m',dtype=np.uint32).reshape(-1,17);assert len(d)==len(m)
        X.append(d[:,3:]);lw.append((d[:,2].astype(float)+ln[int(a),int(b)]-np.log10(cnt[a,b]))*np.log(10));k.append(np.full(len(d),int(a)));w.append(np.full(len(d),int(b)));R.append(m)
    return np.vstack(X).astype(float),np.concatenate(lw),np.concatenate(k).astype(np.int32),np.concatenate(w).astype(np.int32),np.vstack(R).copy()
def run(X,lw,k,w,R,T=0.01,ridge=1e-4,it=150,z0=None,free=True):
    L.load(len(k),k,w,R);L.setT(T);n=len(k);s=X.std(0)+1e-9;B=X/s;V=np.zeros(n);G=np.zeros((n,NB));sb=10.
    def g(z):
        t,b=z[:NF],z[NF:]/sb
        if free: L.evalv(b.copy(),V,G)
        v=lw+B@t+V;m=v.max();e=np.exp(v-m);S=e.sum();e/=S
        return m+np.log(S)+ridge*t@t+ridge*(z[NF:]@z[NF:]),np.r_[e@B+2*ridge*t,(e@G)/sb+2*ridge*z[NF:] if free else np.zeros(NB)]
    o=minimize(g,np.zeros(NF+NB) if z0 is None else z0,jac=True,method='L-BFGS-B',options={'maxiter':it})
    return o.x[:NF]/s,o.x[NF:]/sb,o.fun/np.log(10),o
def hard(X,lw,th,be):
    n=len(X);V=np.zeros(n);G=np.zeros((n,NB));L.setT(1e-4);L.evalv(be.copy(),V,G);v=X@th+V;return np.log10(np.exp(lw[v>=0]).sum()+1),v,V
if __name__=='__main__':
    X,lw,k,w,R=read();print(len(k));t=time.time()
    th,be,f,o=run(X,lw,k,w,R,T=0.01,free=False,it=3000);L.evalv
    print('core only: bound %.2f hard %.2f'%(f,np.log10(np.exp(lw[X@th>=0]).sum())),time.time()-t,flush=True)
    th,be,f,o=run(X,lw,k,w,R,T=0.01,it=250);h,v,V=hard(X,lw,th,be);print('with outside: bound %.2f hard %.2f'%(f,h),time.time()-t,o.nit)
    for kk in range(9,14):
        for ww in sorted(set(w[k==kk]))[::-1][:6]:
            q=(k==kk)&(w==ww);a=np.exp(lw[q&(v>=0)]).sum();
            if a>10: print(f'{kk}@{ww}:{np.log10(a):.1f}',end=' ')
    print();print(np.round(be[:21].reshape(3,7),3),np.round(be[21:],3));np.savez('ob/fit.npz',th=th,be=be)
