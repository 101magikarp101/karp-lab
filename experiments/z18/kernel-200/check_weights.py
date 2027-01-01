import json,sys
sys.setrecursionlimit(10000)
CAP={1:17,2:34,3:51,4:53,5:61,6:71,7:81,8:90,9:97}
def check(f):
    D=json.load(open(f));W=D['W'];G=D['G'];mu=D['mu'];dm=D['dm'];tot=0;worst=10**9;mx=max(abs(v) for r in G for v in r)
    def cap(d,k):
        if k==0:return 0
        if k<=9:return CAP[k]+k
        if k==10:return D['t10']-1+10
        if k==11 and d<=dm:return D['t11']-1+11
        return 18*k
    for d in range(19):
        g=G[d];mn=[];m=10**9
        for c in range(19):m=min(m,18*g[c]);mn.append(m)
        cnt=0;w=10**9;base=mu*(18*d-W)
        st=[(18,d,0,0)]
        while st:
            c,r,s,v=st.pop();cnt+=1
            if v+r*mn[c]+base>0: w=min(w,v+r*mn[c]+base);continue
            if r==0 or c==0: print('FAIL',d,c,r,s,v,v+r*mn[c]+base);w=-1;break
            if s+c<=cap(d,d-r+1):st.append((c,r-1,s+c,v+18*g[c]))
            st.append((c-1,r,s,v))
        tot+=cnt;worst=min(worst,w)
    print(f,'nodes',tot,'min',worst,'max|G|',mx,'mu',mu)
for f in sys.argv[1:]:check(f)
