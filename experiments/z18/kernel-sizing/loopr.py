import numpy as np,subprocess,sys,os,json
NF=47;DT=NF+3
anch={9:(95,5.534),10:(103,6.68),11:(110,8.53),12:(118,7.0),13:(125,8.63),14:(132,6.0),8:(87,4.0)}
top={8:88,9:96,10:104,11:112,12:119,13:126,14:132}
depth={8:8,9:12,10:14,11:14,12:14,13:12,14:8}
N=json.load(open('lr/N.json')) if os.path.exists('lr/N.json') else {}
def run(k,w,it,M=450,SW=60,lim=99):
    o=subprocess.run(['./sp2',str(k),str(w),'lr/th.txt',str(M),str(SW),str(it*131+k*17+w),f'lr/d_{it}_{k}_{w}.bin','30',str(lim)],capture_output=True,text=True,timeout=100).stdout.split()
    return float(o[2]),float(o[3]),int(o[4]),float(o[5])

P=np.zeros((47,18))
for a in range(12):P[a,a]=1
for d in range(5):
    for t in range(6):P[12+6*d+t,12+t]=1
# reparam: phi(tau)=q/tau convex on 4..9 : phi = a+b*tau+sum_k s_k*max(0,tau-k) (k=5..8), s_k>=0 ; q=tau*phi
T=np.arange(4,10);Bq=np.array([T*1.0,T*T*1.0]+[T*np.maximum(0,T-k) for k in (5,6,7,8)]).T  # columns a,b,s5..s8
P2=np.zeros((47,18));P2[:,:12]=P[:,:12];P2[:,12:18]=P[:,12:18]@Bq
from scipy.optimize import minimize
def fit(D,lw,th0,ridge):
    F=(D.astype(float)@P2);s=F.std(0)+1e-9;B=F/s;z0=np.linalg.lstsq(P2,th0,rcond=None)[0]*s;z0[14:]=np.maximum(z0[14:],0)
    def g(t):
        z=lw+B@t;m=z.max();e=np.exp(z-m);S=e.sum();return m+np.log(S)+ridge*t@t,(e@B)/S+2*ridge*t
    o=minimize(g,z0,jac=True,method='L-BFGS-B',bounds=[(None,None)]*14+[(0,None)]*4,options={'maxiter':1500})
    return P2@(o.x/s),o.fun/np.log(10)
if __name__=='__main__':
    i0,i1=int(sys.argv[1]),int(sys.argv[2])
    for it in range(i0,i1):
        res={}
        for k in range(8,15):
            for w in range(top[k],top[k]-depth[k],-1):
                if (k==12 and w==119) or (k==11 and w==112) or(k==9 and w==96) or (k==10 and w==104) or (k==13 and w==126) or (k==14 and w>=132) or (k==8 and w==88): continue
                if it>i0 and w<top[k]-6 and (it+w)%3: continue
                mu,ad,L,lp=run(k,w,it);res[k,w]=lp;N[f'{k},{w}']=N.get(f'{k},{w}',[])+[ad]
        json.dump(N,open('lr/N.json','w'))
        ln={}
        for k,(w0,l0) in anch.items():
            ln[k,w0]=l0;
            for w in range(w0,top[k]+1):
                if f'{k},{w}' in N: ln[k,w+1]=ln[k,w]-np.log10((w+1)/np.mean(N[f'{k},{w}']))
            for w in range(w0-1,top[k]-depth[k]-1,-1):
                if f'{k},{w}' in N: ln[k,w]=ln[k,w+1]+np.log10((w+1)/np.mean(N[f'{k},{w}']))
        tot={kw:ln[kw]+lp for kw,lp in res.items() if lp>-90}
        print('it',it,'survivors log10: total %.2f'%np.log10(sum(10**v for v in tot.values()) if tot else 1),' '.join(f'{k}@{w}:{v:.1f}' for (k,w),v in sorted(tot.items()) if v>4),flush=True)
        X=[];lw=[];cnt={}
        files=[f for f in os.listdir('lr') if f.startswith('d_')]
        for f in files:
            _,i,k,w=f[:-4].split('_');cnt[int(k),int(w)]=cnt.get((int(k),int(w)),0)+1
        for f in files:
            _,i,k,w=f[:-4].split('_');k,w=int(k),int(w);d=np.fromfile('lr/'+f,dtype=np.float32).reshape(-1,DT)
            if len(d)==0 or (k,w) not in ln: continue
            X.append(d[:,3:]);lw.append((d[:,2].astype(float)+ln[k,w]-np.log10(cnt[k,w]))*np.log(10))
        X=np.vstack(X);lw=np.concatenate(lw);th,b=fit(X,lw,np.loadtxt('lr/th.txt'),1e-4);np.savetxt('lr/th.txt',th);np.savetxt(f'lr/th{it}.txt',th)
        print('   data',len(X),'fit bound %.2f'%b,'hard in data %.2f'%np.log10(np.exp(lw[X@th>=0]).sum()+1),flush=True)
