// Run with node verifiers/z18_local.js from the repository root.
// Every new one must hit every old 4-by-4 obstruction by deletions.
const fs = require('node:fs');
const rows = fs.readFileSync('problems/benchmarks/z18_4_196.txt','utf8').trim().split(/\r?\n/);
if(rows.length!==18 || !rows.every(s=>/^[01]{18}$/.test(s))) throw Error('bad matrix');
function choose(a,k) {
    if (!k) return [[]];
    return a.flatMap((x,i)=>choose(a.slice(i+1),k-1).map(b=>[x,...b]));
}
const ids=Array.from({length:18},(_,i)=>i);
const ones=ids.flatMap(i=>ids.filter(j=>rows[i][j]==='1').map(j=>18*i+j));
if(ones.length!==196) throw Error('bad weight');
const conflicts=new Map();
for(const I of choose(ids,4)) {
    const common=ids.filter(j=>I.every(i=>rows[i][j]==='1'));
    if(common.length>3) throw Error('invalid starting matrix');
    if(common.length!==3) continue;
    for(const c of ids) {
        const missing=I.filter(i=>rows[i][c]==='0');
        if(missing.length!==1) continue;
        const h=18*missing[0]+c;
        const edge=I.flatMap(i=>common.concat(c).map(j=>18*i+j)).filter(x=>x!==h);
        if(!conflicts.has(h)) conflicts.set(h,[]);
        conflicts.get(h).push(edge);
    }
}
if(conflicts.size!==128) throw Error('unblocked addition');
const freq=new Map();
let cuts=0, eligible=0;
const key=s=>s.slice().sort((a,b)=>a-b).join(',');
for(const family of conflicts.values()) {
    const valid=new Set(), three=new Set();
    function visit(F,S) {
        if(!F.length) {
            if(S.length<3) throw Error('smaller cut');
            if(S.length===4) valid.add(key(S));
            else if(!three.has(key(S))) {
                three.add(key(S));
                for(const x of ones) if(!S.includes(x)) valid.add(key(S.concat(x)));
            }
            return;
        }
        if(S.length===4) return;
        for(const x of F[0]) visit(F.filter(e=>!e.includes(x)),S.concat(x));
    }
    visit(family,[]);
    cuts+=three.size;
    if(three.size) eligible++;
    for(const k of valid) freq.set(k,1+(freq.get(k)||0));
}
const counts={};
for(const v of freq.values()) counts[v]=(counts[v]||0)+1;
console.log({eligible,cuts,counts});
if(JSON.stringify(counts)!=='{"1":89136,"2":420,"3":16}') throw Error('unexpected distribution');
