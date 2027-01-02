"""Independent check: full 33-row model with CP-SAT. x[row][outside column], 6-regular, two fixed rows that miss each other."""
from ortools.sat.python import cp_model
import itertools,sys,time
def run(case):
    H={'T':[(i,i) for i in range(6)],'A':[(i,i) for i in range(4)]+[(4,5),(5,4),(5,5)],'B':[(i,i) for i in range(3)]+[(3,5),(4,5),(5,3),(5,4)]}[case]
    cells=[(r,c) for r in range(6) for c in range(6) if (r,c) not in H]; m=cp_model.CpModel()
    rows=[('g',r,c) for r,c in cells]+([('t',-1,-1)] if case=='T' else [('p',5,-1),('q',-1,5)])   # extra rows: axis entries
    need=[4]*len(cells)+([6] if case=='T' else [5,5]); X=[[m.NewBoolVar('') for _ in range(21)] for _ in rows]
    for x,k in zip(X,need): m.Add(sum(x)==k)
    for j in range(21): m.Add(sum(x[j] for x in X)==6)
    for a,b in itertools.combinations(range(len(rows)),2):
        sh=any(rows[a][t]>=0 and rows[a][t]==rows[b][t] for t in (1,2))
        if sh:
            for j in range(21): m.AddBoolOr([X[a][j].Not(),X[b][j].Not()])
        else:
            z=[]
            for j in range(21):
                v=m.NewBoolVar(''); m.AddBoolOr([X[a][j].Not(),X[b][j].Not(),v]); z.append(v)
            m.AddAtMostOne(z)
    # columns are interchangeable: fix the cells of grid row 0
    k=0
    for i,(r,c) in enumerate(cells):
        if r==0:
            for j in range(k,k+4): m.Add(X[i][j]==1)
            k+=4
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=80; s.parameters.num_workers=3; t=time.time(); r=s.Solve(m); return case,s.StatusName(r),round(time.time()-t,1)
if __name__=='__main__': print(run(sys.argv[1]))
