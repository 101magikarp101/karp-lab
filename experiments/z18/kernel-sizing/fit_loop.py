import numpy as np,subprocess,sys,os,json
NF=47;DT=NF+3
anch={9:(95,5.534),10:(103,6.68),11:(110,8.53),12:(118,7.0),13:(125,8.63),14:(132,6.0),8:(87,4.0)}
top={8:88,9:96,10:104,11:112,12:119,13:126,14:132}
depth={8:8,9:12,10:14,11:14,12:14,13:12,14:8}
N=json.load(open('lp/N.json')) if os.path.exists('lp/N.json') else {}
def run(k,w,it,M=450,SW=60,lim=99):
    o=subprocess.run(['./sp2',str(k),str(w),'lp/th.txt',str(M),str(SW),str(it*131+k*17+w),f'lp/d_{it}_{k}_{w}.bin','30',str(lim)],capture_output=True,text=True,timeout=100).stdout.split()
    return float(o[2]),float(o[3]),int(o[4]),float(o[5])
def fit(D,lw,th0,ridge):
    F=D.astype(float);s=F.std(0)+1e-9;B=F/s;th=th0*s
    def val(t):
        z=lw+B@t;m=z.max();return m+np.log(np.exp(z-m).sum())+ridge*t@t
    f=val(th)
    for _ in range(300):
        z=lw+B@th;e=np.exp(z-z.max());e/=e.sum();g=e@B;H=(B*e[:,None]).T@B-np.outer(g,g)+2*ridge*np.eye(len(th));g=g+2*ridge*th;d=np.linalg.solve(H,g);st=1.
        while st>1e-7 and val(th-st*d)>f-1e-4*st*(g@d):st/=2
        nf=val(th-st*d)
        if f-nf<1e-4:break
        th=th-st*d;f=nf
    return th/s,f/np.log(10)
if __name__=='__main__':
    i0,i1=int(sys.argv[1]),int(sys.argv[2])
    for it in range(i0,i1):
        res={}
        for k in range(8,15):
            for w in range(top[k],top[k]-depth[k],-1):
                if (k==12 and w==119) or (k==11 and w==112) or(k==9 and w==96) or (k==10 and w==104) or (k==13 and w==126) or (k==14 and w>=132) or (k==8 and w==88): continue
                if it>i0 and w<top[k]-6 and (it+w)%3: continue
                mu,ad,L,lp=run(k,w,it);res[k,w]=lp;N[f'{k},{w}']=N.get(f'{k},{w}',[])+[ad]
        json.dump(N,open('lp/N.json','w'))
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
        files=[f for f in os.listdir('lp') if f.startswith('d_')]
        for f in files:
            _,i,k,w=f[:-4].split('_');cnt[int(k),int(w)]=cnt.get((int(k),int(w)),0)+1
        for f in files:
            _,i,k,w=f[:-4].split('_');k,w=int(k),int(w);d=np.fromfile('lp/'+f,dtype=np.float32).reshape(-1,DT)
            if len(d)==0 or (k,w) not in ln: continue
            X.append(d[:,3:]);lw.append((d[:,2].astype(float)+ln[k,w]-np.log10(cnt[k,w]))*np.log(10))
        X=np.vstack(X);lw=np.concatenate(lw);th,b=fit(X,lw,np.loadtxt('lp/th.txt'),1e-4);np.savetxt('lp/th.txt',th);np.savetxt(f'lp/th{it}.txt',th)
        print('   data',len(X),'fit bound %.2f'%b,'hard in data %.2f'%np.log10(np.exp(lw[X@th>=0]).sum()+1),flush=True)
