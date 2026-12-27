// node One-bit.js. No dependencies. Q-scaled intervals, all integer arithmetic.
"use strict";
const B=50000, Z=1000000, Q=10n**15n, q=Number(Q);
function check(b){if(!b) throw new Error("check failed");}
function ceil(a,b){ return (a+b-1n)/b; }
function fmt(a){return String(a/Q)+"."+String(a%Q).padStart(15,"0");}
check(B%2===0 && Z%2===0 && 14<=B && B<=Z && Z<=1000000);
const spf=new Int32Array(Z+1);
let small=[],more=0,tail=0n;
for(let p=2;p<=Z;p++) if(!spf[p]){
  for(let j=p;j<=Z;j+=p) if(!spf[j]) spf[j]=p;
  if(p===2)continue;
  if(p<=B) small.push(p);
  else {++more;tail+=ceil(Q,BigInt(p*p-1));}
}
tail+=ceil(Q,2n*BigInt(Z)); // sum over all odd n>Z of 1/(n^2-1)
function pow(a,e,m){
  let b=1n;
  for(;e;e=Math.floor(e/2)){
    if(e%2) b=b*a%m;
    a=a*a%m;
  }
  return b;
}
function powers(n){
  const ret=[];
  while(n>1) {
    let p=spf[n], v=p;
    n/=p;
    while(n%p===0){v*=p;n/=p;}
    ret.push([p,v]);
  }
  return ret;
}
function order(p) {
  const P=BigInt(p), m=P*P;
  let d=p-1;
  for(let [a] of powers(d)) while(d%a===0 && pow(2n,d/a,P)===1n)d/=a;
  let f=powers(d);
  if(pow(2n,d,m)!==1n){d*=p;f.push([p,p]);}
  check(pow(2n,d,m)===1n && f.reduce((s,e)=>s*e[1],1)===d);
  for(let [a] of f)check(pow(2n,d/a,m)!==1n);
  return {d,f};
}
// Lower bound on Q * -log(1-1/(p^2-1)), error <21.
function cost(p){
  let n=BigInt(p*p-1), d=1n, c=0n;
  for(let j=1n;j<=20n;j++) {d*=n;c+=Q/(j*d);}
  check(Q*8n<7n*d*n);
  return Number(c);
}
// Lower endpoint for Q * (1 - exp(-x/Q)) with error <18.
// Alternating series truncated at term 16, floor positive and ceil negative.
function fail(x) {
  check(x>=0n && x<=Q/4n);
  let a=1n,b=1n,f=0n;
  for(let j=1n;j<=16n;j++){
    a*=x;b*=j*Q;
    f+=j%2n?Q*a/b:-ceil(Q*a,b);
  }
  check(Q*a*x<b*17n*Q);
  return f<0n?0n:f;
}
const leastPi=3141592653589793n;
const lo=8n*Q**3n/(leastPi**2n+2n*leastPi+1n), hi=ceil(8n*Q**3n,leastPi**2n);
const c=new Float64Array(B+1), d=new Float64Array(B+1);
let opts=[], lists=[], sum=0;
for(let p of small) {
  let o=order(p);
  d[p]=o.d;
  c[p]=cost(p);sum+=c[p];
  opts[p]=o.f.map(x=>x[1]);
  for(let [a,v] of o.f)for(let t=a;t<=v;t*=a) {
    if(!lists[t]) lists[t]={loss:0,ps:[]};
    lists[t].loss+=c[p];lists[t].ps.push(p);
  }
}
check(sum<q/4);
for(let p of small) opts[p].sort((i,j)=>lists[i].loss-lists[j].loss);
const fuzz=21n*BigInt(small.length)+18n+tail;
const cf=fail(BigInt(sum)), tlo=Q-cf-fuzz, thi=Q-cf;
console.log("primes",small.length,more,"tail",fmt(tail),"total error",fmt(fuzz));
console.log("rho",fmt(lo),fmt(hi),"tau",fmt(tlo),fmt(thi));
function d1(r,t){return Q*Q-r*(2n*Q-t);}
function d2(r,t){return 56n*Q*Q-r*(119n*Q-64n*t);}
const a=d1(hi,tlo)/Q, b=ceil(d1(lo,thi),Q);
const u=d2(hi,tlo)/(56n*Q), v=ceil(d2(lo,thi),56n*Q);
console.log("fixed",fmt(a),fmt(b),"one bit",fmt(u),fmt(v));
console.log("relative gain",fmt(Q-ceil(Q*v,a)),fmt(Q-Q*u/b));
const mark=new Uint8Array(B+1);
// Split a union into paid and unpaid primes. Prepay S. Pick one omission
// for each member. Every list is restored, including on early termination.
function minLoss(S,limit=B) {
  let best=sum+1;
  for(let p of S) mark[p]=1;
  function search(i,z) {
    if(i===S.length){best=z;return;}
    for(let t of opts[S[i]]) {
      let l=lists[t].ps, j=0, r=z;
      while(j<l.length && l[j]<=limit && r<best) {
        let p=l[j++];
        if(mark[p]++===0) r+=c[p];
      }
      if(r<best) search(i+1,r);
      while(j>0) --mark[l[--j]];
      if(best===0) break;
    }
  }
  search(0,0);
  for(let p of S) mark[p]=0;
  check(best<=sum);
  return best;
}
function direct(){
  const P=small.filter(x=>x<=13), R=60060;
  let tried=0;
  for(let p of P)check(R%d[p]===0);
  for(let mask=1;mask<1<<P.length;mask++) {
    let S=P.filter((x,i)=>mask>>i&1), z=sum+1;
    for(let g=1;g<=R;g++) {
      if(S.some(p=>g%d[p]===0)) continue;
      let r=0;
      for(let p of P) if(!S.includes(p) && g%d[p]!==0)r+=c[p];
      z=Math.min(z,r);tried++;
    }
    check(z===minLoss(S,13));
  }
  console.log("direct",P.length,"primes",tried,"feasible pairs");
}
direct();
let mass=0n, value=0n, upper=0n, count=0;
for(let a=3;a<=B;a+=2){
  let S=[], m=a, w=1n;
  while(m>1) {
    let p=spf[m];m/=p;
    if(m%p===0)break;
    S.push(p); w*=BigInt(p*p-1);
  }
  if(m!==1)continue;
  const f=fail(BigInt(minLoss(S)));
  mass+=lo/w;
  value+=lo*f/(Q*w);
  upper+=ceil(hi*(f+fuzz),Q*w);
  if(a<=15)console.log("blockers",S.join("*"),fmt(f),fmt(f+fuzz));
  count++;
}
const left=Q-lo-mass;
check(left>=0n && left*BigInt(B)<Q);
upper+=ceil(left*(Q-tlo),Q);
console.log("states",count,"uncomputed mass at most",fmt(left));
console.log("unlimited",fmt(value),fmt(upper));
console.log("gain over one bit",fmt(Q-ceil(Q*upper,u)),fmt(Q-Q*value/v));
// Exhaust every ordered pair of possible actions for five primes and
// optimize the message separately at each nonempty initial blocker set.
// Conditional success numerators over product_{p outside S} (p^2-1).
function menu(){
  const P=small.filter(p=>p<=13), R=60060, all=(1<<P.length)-1;
  const seen=new Set();
  let gap=[];
  for(let g=1;g<=R;g++) {
    let a=0;
    P.forEach((p,i)=>{if(g%d[p])a|=1<<i;});
    seen.add(a);gap[g]=a;
  }
  let tot=P.reduce((w,p)=>w*p*p,1);
  const W=[];
  for(let a of seen) {
    W[a]=[];
    for(let s=1;s<=all;s++) {
      let v=1;
      P.forEach((p,i)=>{
        let f=1<<i;
        if(s&f) v*=a&f?1:0;
        else v*=p*p-1-(a&f?1:0);
      });
      W[a][s]=v;
    }
  }
  let best=0,rule=0;
  for(let s=1;s<=all;s++)rule+=W[gap[s&1?1:6]][s];
  for(let a of seen)for(let b of seen) {
    let cur=0;
    for(let s=1;s<=all;s++)cur+=Math.max(W[a][s],W[b][s]);
    if(cur>best)best=cur;
  }
  check(best===rule && Number.isSafeInteger(tot));
  console.log("one-bit check",seen.size,"actions, rescued",best,"of all",tot);
}
menu();
function bands() {
  const M=1<<22, bad=new Uint8Array(M);
  for(let p of small){
    if(p*p>=M)break;
    for(let j=p*p;j<M;j+=2*p*p)bad[j]=1;
  }
  for(let h of [7,12,16,20,21]){
    let a=0,b=0,c=0;
    for(let n=(1<<h)+1;n<(2<<h);n+=2) if(bad[n-2]){
      a++;
      b+=bad[n-4];c+=bad[n-((n-2)%9?128:4)];
    }
    console.log("band",h,"total",1<<(h-1),"first loss",a,"fixed",b,"one bit",c);
  }
}
bands();
