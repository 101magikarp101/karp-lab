from itertools import combinations
from collections import Counter,defaultdict
import re
L=[l.strip() for l in open('problems/benchmarks/z18_4_196.txt')]
M=[[int(ch) for ch in re.sub(r'[^01]','',l)] for l in L];M=[r for r in M if len(r)==18];assert len(M)==18,len(M)
def stats(M):
    R=[set(c for c in range(18) if r[c]) for r in M];dc=[sum(r[c] for r in M) for c in range(18)];out=defaultdict(list)
    for a,b in combinations(R,2):
        I=a&b;tau=len(I);w=sum(dc[c]-2 for c in I);T=sum(dc[c] for c in a)+sum(dc[c] for c in b)-len(a)-len(b)-2*tau
        d=tuple(sorted((len(a),len(b))));out[d+(tau,)].append((w,T))
    return out
S=stats(M);S2=stats([list(x) for x in zip(*M)])
if __name__=='__main__':
    al=defaultdict(list)
    for s in (S,S2):
        for k,v in s.items():al[k]+=v
    for k in sorted(al):print(k,len(al[k]),sorted(al[k])[-3:])
