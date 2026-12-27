"use strict";
function check(b){if(!b)throw Error("failed");}
function factors(d){
  let f=[];
  for(let q=2;q*q<=d;q++)if(d%q===0){
    let b=1;while(d%q===0){d/=q;b*=q;}
    f.push(b);
  }
  if(d>1)f.push(d);
  return f;
}
function getOrder(p,m){
  let x=1,d=0;
  do {x=(x+x)%(p**m); d++;}while(x!==1);
  return d;
}
const primes=[3,5,7,11,13,17,19];
function records(m,G,primesInput=primes){
 const P=primesInput.map(p=>{
   const d=getOrder(p,m);
   return {p,d,fac:factors(d),q:BigInt(p**m)};
 });
 let V=[...new Set(P.flatMap(o=>o.fac))].sort((a,b)=>a-b);
 let gaps=[], ms=new Map();
 for(let g=1;g<=G;g++){
   let C=0,Vg=0,value=1n;
   P.forEach(({q,d},i)=>{if(g%d){C|=1<<i;value*=q-2n;}else value*=q-1n;});
   V.forEach((v,i)=>{if(g%v)Vg|=1<<i;});
   let a={g,C,Vg,value};
   gaps.push(a);if(!ms.has(C))ms.set(C,a);
 }
 return {P,V,gaps,acts:[...ms.values()].sort((a,b)=>a.value>b.value?-1:a.value<b.value?1:0)};
}
function transmission(m,G){
 const {P,V,gaps,acts}=records(m,G),size=1<<V.length;
 const f=Array.from({length:V.length},(_,i)=>P.reduce(([x,y],{d,q})=>d%V[i]?[x,y]:[x*(q-2n),y*(q-1n)],[1n,1n]));
 const ratio=[[1n,1n]];
 for(let b=1;b<size;b++){
   let o=31-Math.clz32(b), [a,c]=ratio[b^(1<<o)];ratio.push([a*f[o][0],c*f[o][1]]);
 }
 // Best gap having at least the prescribed omitted powers. Superset DP.
 const best=new Array(size);
 for(let r of gaps) {
    if(!best[r.Vg]||best[r.Vg].value<r.value)best[r.Vg]=r;
 }
 for(let i=1;i<size;i*=2)for(let b=0;b<size;b++)if(!(b&i)&&best[b|i])
    if(!best[b]||best[b|i].value>best[b].value)best[b]=best[b|i];
 let count=0;
 for(let s=1;s<1<<P.length;s++){
   const a=acts.find(r=>(r.C&s)===s);
   let u=0;
   for(let i=0;i<P.length;i++)if(s>>i&1){
     let v=P[i].fac.find(v=>a.g%v);check(v>0);u|=1<<V.indexOf(v);
   }
   check(a.value===best[u].value);
   const extra=size-1-u;
   for(let e=extra;;e=(e-1)&extra){
      let r=best[u|e];
      check((r.C&s)===s && r.value*ratio[e][1]>=a.value*ratio[e][0]);
      count++;
      if(!e)break;
   }
 }
 console.log("transmission",m,G,V.length,"items",count,"superset checks");
}
for(let m of [2,3,4])for(let G of [6,63,256,5000])transmission(m,G);
// Only these odd primes repeat across exponents at distance <=256.
// This uses the previously checked ShiftCertificates.checked256. See README.md.
const short=[3,5,7,11,13,17,23,31];
const Q=10n**15n;
const tl=796066951638071n,th=796069084105439n;
const rl=810569469138701n,rh=810569469138703n; // One-bit.js
function menu(G){
 let {P,acts}=records(2,G,short);
 let qs=P.reduce((w,{q})=>w*(q-1n),1n);
 let tt=P.reduce((w,{q})=>w*(q-2n),1n);
 let A=acts.length,n=1<<P.length;
 check(A<=12&&G<=256&&th*qs<tt*Q);
 let weights=Array.from({length:n},(_,s)=>P.reduce((w,{q},i)=>w*((s>>i&1)?1n:q-2n),1n));
 let reward=acts.map(a=>weights.map((w,s)=>{
    if((a.C&s)!==s)return 0n;
    check(a.value*w%tt===0n);return a.value*w/tt;
 }));
 // For a given menu the exact rescue probability divided by rho is
 // (sum - head*(tau/t_short))/qs. Intercept and slope are rational.
 let cand=Array.from({length:A+1},()=>[]);
 for(let u=1;u<1<<A;u++) {
   let list=acts.filter((a,i)=>u>>i&1);
   let total=0n;
   for(let s=0;s<n;s++)for(let i=0;i<A;i++)if((u>>i&1)&&reward[i][s]){
       total+=reward[i][s];break;
   }
   let o={g:list.map(a=>a.g),v:total,w:list[0].value};
   o.value=t=>Q*tt*o.v-t*qs*o.w;
   cand[list.length].push(o);
 }
 function max(f,t){return f.reduce((x,y)=>x.value(t)>=y.value(t)?x:y);}
 function ratio(u,v){return (u*1000000000n/v).toString();}
 let base=qs*Q*tt;
 const menu=[];

 for(let k=1;k<=A;k++){
    let best=max(cand[k],tl);
    check(best.value(th)===max(cand[k],th).value(th));
    let opts=cand[k].filter(c=>c.v===best.v&&c.w===best.w);
    let fav=opts.find(c=>c.g.includes(1));if(fav)best=fav;
    menu[k]=best;for(let c of cand[k])if(c.v!==best.v||c.w!==best.w)check(c.value(tl)<best.value(tl)&&c.value(th)<best.value(th));
    let lo=base*Q-rh*(base+best.value(tl)), hi=base*Q-rl*(base+best.value(th));
    check(0n<lo && lo<=hi);
    console.log("G",G,"M",k,"loss*10^9",ratio(lo,base*Q),String(BigInt(ratio(hi,base*Q))+1n),"gaps",best.g.join("/"),"tied",opts.length,"coefficients",String(best.v),String(best.w));
 }
 for(let t of [tl,th]){
   let v=i=>menu[i].value(t);
   console.log("recovered fraction times 10^6, floored",G,
     String((v(4)-v(1))*1000000n/(v(A)-v(1))),String((v(4)-v(2))*1000000n/(v(A)-v(2))));
 }
}
menu(63);menu(256);
