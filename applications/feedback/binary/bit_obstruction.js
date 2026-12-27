// Run with node bit_obstruction.js. No checkout, input files or packages.
// Reconstruct one public phase at a time from the original integers.
const MOD=22050, N=2**34, FULL=2**31-1, named=[11,13,17,19,23,29,31,37,41,43,47];
function check(t) { if (!t) throw Error("unexpected result"); }
function inverse(v) {
  let a=1,b=0,r=v,s=MOD;
  while(s) {
    const q=Math.floor(r/s);
    [r,s]=[s,r-q*s]; [a,b]=[b,a-q*b];
  }
  check(r===1);
  return (a%MOD+MOD)%MOD;
}
const sieve=new Uint8Array(2**17), steps=[];
for(let p=2;p<sieve.length;p++) if(!sieve[p]) {
  for(let t=p*p;t<sieve.length;t+=p) sieve[t]=1;
  if(p>=11) steps.push([p*p,inverse((p*p)%MOD)]);
}

function reconstruct(c) {
  const start=2*c+1, n=1+Math.floor((N-1-start)/MOD), moves=[];
  for(let i=1;i<34;i++) if([9,25,49].every(q=>(start-2**i)%q!==0))moves.push(2**i);
  check(start>moves[1]);
  function losses(shift) {
    const bad=new Uint8Array(n);
    // Solve MOD*i = shift-start + k*q. Products are below 2^49.
    for(const [q,inv] of steps) {
      const r=((shift-start)%q+q)%q;
      const k=(MOD-(r%MOD)*inv%MOD)%MOD;
      const i0=(r+k*q)/MOD;
      for(let i=i0;i<n;i+=q) bad[i]=1;
    }
    return bad;
  }
  const x=losses(moves[0]), y=losses(moves[1]), reached=[];
  for(let i=0;i<n;i++) if(x[i] && y[i]) reached.push(i);
  const v=new Uint32Array(reached.length);
  for(let j=2;j<moves.length;j++) {
    const bad=losses(moves[j]);
    reached.forEach((i,k)=>{
      if(start+i*MOD>moves[j] && !bad[i]) v[k]|=1<<(j-2);
    });
  }
  const rows=Array.from({length:12},()=>new Uint32Array(12).fill(FULL));
  function code(m){ const j=named.findIndex(p=>m%(p*p)===0); return j<0 ? 11 : j; }
  reached.forEach((i,k)=>{
    const t=start+i*MOD;
    rows[code(t-moves[0])][code(t-moves[1])]&=v[k];
  });
  return {rows, count:reached.length};
}

// Fix default on the zero side. A constant encoder may be refined.
function partitions(rows,q,rank) {
  const answer=[];
  for(let a=1;a<1<<q;a++) {
    const parts=[0,1].map(()=>new Uint32Array(12).fill(2**(rank-2)-1));
    for(let i=0;i<12;i++) for(let j=0;j<12;j++) parts[(a>>i)&1][j]&=rows[i][j];
    if(parts.every(r=>r.every(Boolean))) answer.push({a,parts});
  }
  return answer;
}
function uniform(rect,b) {
  let x=FULL,y=FULL;
  for(let j=0;j<12;j++) {
    if((b>>j)&1) x&=rect[j]; else y&=rect[j];
    if(!(x&&y))return false;
  }
  return true;
}
function possible(rect,q,rank) {
  // One action must work for all suffix labels. The other covers its misses.
  for(let i=0;i<rank-2;i++) {
    const x=1<<i;
    if(rect.slice(q).some(v=>!(v&x)))continue;
    let y=2**(rank-2)-1;
    for(const v of rect) if(!(v&x)) y&=v;
    if(y)return true;
  }
  return false;
}

for(const [c,q,r,expected] of [[941,11,33,621],[1673,9,33,636],[2321,10,20,632],[6662,11,19,608]]) {
  const {rows,count}=reconstruct(c);
  check(count===expected);
  const a=partitions(rows,q,r);
  if(c===941) {
    const b=partitions(rows.map((_,i)=>rows.map(t=>t[i])),q,r);
    check(a.length===1128 && b.length===576);
    for(const z of a) for(const t of b) check(!z.parts.every(x=>uniform(x,t.a)));
    check(a.some(z=>z.parts.every(x=>possible(x,q,r))));
    console.log("941 separate partitions before joint test",a.length,b.length);
  } else {
    check(!a.some(z=>z.parts.every(x=>possible(x,q,r))));
  }
  console.log("phase",c,"double failures",count,"named",q,"rank cap",r,"rejected");
}
