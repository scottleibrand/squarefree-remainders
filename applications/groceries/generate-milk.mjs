import {readFileSync} from 'node:fs'
// Deterministic search replay for this dataset. The seeds are recorded
// choices. Validate any output independently with verify-milk.mjs.
function milkDesign(raw,names32) {
 const names=names32.concat(Array.from(new Set(raw.flat())).filter(x=>!names32.includes(x)).sort())
 const ids=new Map(names.map((v,i)=>[v,i]))
 const n=names.length
 const rows=raw.map((a,k)=>{
   const group=a.map(v=>ids.get(v)).filter(j=>j>0).sort((x,y)=>x-y)
   const plus=!a.includes("whole milk")
   const core=group.filter(i=>i<32),extra=group.filter(i=>i>=32)
   const features=[0,...group]
   for(let k=0;k<core.length;k++)for(let j=0;j<k;j++)features.push(n+core[k]*32+core[j])
   const bc=core.includes(19)&&core.includes(25),abc=bc&&core.includes(1)
   return {k,group,core,extra,features,sign:plus?1:-1,bc,abc}
 })
 return {rows,names,n,max:n+1024}
}

function coreSolver(D,num,seed=1){
 const {rows,n}=D
 const rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/2**32}
 const signed=rows.map(r=>({...r,score:r.core.length+rand()*2+0.3*r.extra.length,
  pairs:r.features.filter(i=>i>=n),active:false}))
 const moved=new Set()
 const residual=new Int32Array(n+1024), capAdd=new Int32Array(n+1024),capDrop=new Int32Array(n+1024)
 function flip(r) {
   r.active=!r.active
   if(r.active)moved.add(r.k);else moved.delete(r.k)
   for(const j of r.features){
      const t=r.core.length
      // Change in the pair/single/empty basis on the 31 predictors.
      // Other categories track their raw change alongside this basis.
      let mult=1
      if(j===0)mult=(t-1)*(t-2)/2
      else if(j<32)mult=2-t
      residual[j]+=mult*r.sign*(r.active?1:-1)
   }
 }
 for(const group of [true,false]) {
   const required=signed.filter(r=>r.bc&&r.abc===group&&r.sign===Math.sign(num)*(group?1:-1)).sort((a,b)=>a.score-b.score)
   if(required.length<Math.abs(num))return {why:"few"}
   for(let j=0;j<Math.abs(num);j++)flip(required[j])
 }
 // Keep 0-, 1- and 2-item projections in reserve. For each
 // coordinate their two observed orientations give a capacity box.
 const basis=new Map(),candidates=Array.from({length:n+1024},()=>[])
 for(const r of signed)if(r.group.length&&!r.bc){
    if(r.core.length<=2){
      const f=r.core.length===0?0:r.core.length===1?r.core[0]:r.pairs[0]
      if(!basis.has(f))basis.set(f,[])
      basis.get(f).push(r)
      if(r.sign===1)capAdd[f]++
      else capDrop[f]++
    }else for(const g of [0,...r.core,...r.pairs])candidates[g].push(r)
 }
 const loss=(g,v)=>Math.max(0,v-capDrop[g],-v-capAdd[g])
 // Repair overdrawn capacities with higher-order patterns, then
 // use the reserved rows to zero out each residual coordinate.
 for(let steps=0;;steps++){
   let key=0,max=0
   for(let i=0;i<n+1024;i++){
     if(i>=32&&i<n)continue
     const v=loss(i,residual[i])
     if(v && v+1/(1+candidates[i].length)>max){max=v+1/(1+candidates[i].length);key=i}
   }
   if(max===0)break
   if(steps>600)return {why:"pair cap",size:moved.size,max}
   let best=Infinity,pick
   for(const r of candidates[key]){
     const s=r.sign*(r.active?-1:1)
     if(s*residual[key]*(key>0&&key<32?-1:1)>=0 || r.banned>steps)continue
     let cost=0.15*r.extra.length+rand()*1.6
     for(const j of r.features){
       if(j>=32&&j<n)continue
       const t=r.core.length
       const v=residual[j],a=s*(j===0?(t-1)*(t-2)/2:j<32?2-t:1)
       cost+=10*(loss(j,v+a)-loss(j,v))+(j>=n?0.7:0.03)*(Math.abs(v+a)-Math.abs(v))
     }
     if(cost<best){best=cost;pick=r}
   }
   if(!pick)return {why:"stuck pair",key,max}
   flip(pick);pick.banned=steps+6
 }
 for(let phase of [2,1,0]){
   const keys=[...basis.keys()].filter(v=>phase===2?v>=n:phase===1?v>0&&v<n:v===0)
   for(let v of keys) {
     const list=basis.get(v)
     while(residual[v]!==0){
       let choice,best=Infinity
       for(let r of list)if(!r.active&&r.sign*residual[v]<0) {
         let cost=rand()*0.6
         for(let j of r.extra)cost+=r.sign*residual[j]<0?-1:1
         if(cost<best){best=cost;choice=r}
       }
       if(!choice)return {why:"short "+phase,key:v,r:residual[v],size:moved.size}
       flip(choice)
     }
   }
   if(phase===2 && residual.slice(n).some(x=>x!==0))throw Error("unmatched pair")
 }
 if(residual.slice(0,32).some(x=>x!==0))throw Error("unmatched core")
 return {moved:[...moved],residual:[...residual.slice(32,n)]}
}

function outerIndex(D){
 const byCore=new Map(),byIdx=D.names.map(()=>[])
 for(const r of D.rows){
   if(!r.group.length)continue
   const key=r.core.join()
   if(!byCore.has(key))byCore.set(key,[])
   byCore.get(key).push(r)
   r.bucket=byCore.get(key)
   for(const i of r.extra)byIdx[i].push(r)
 }
 return byIdx
}
// Exchange labels between rows with identical top-31 memberships.
// This repairs the remaining 137 milk pair counts without disturbing
// any top-32 triple. No solution is accepted on a score alone.
function finish(D,lists,first,seed=1,limit=200){
 const rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/2**32}
 const moved=new Set(first.moved),d=new Int32Array(D.n)
 const side=r=>r.sign*(moved.has(r.k)?-1:1)
 for(const i of moved)for(const j of D.rows[i].extra)d[j]+=D.rows[i].sign
 const wait=new Int32Array(D.rows.length)
 const flip=(r,step)=>{
   for(const j of r.extra)d[j]+=side(r)
   if(!moved.delete(r.k))moved.add(r.k)
   wait[r.k]=step+5
 }
 const weight=lists.map(a=>1+8/Math.sqrt(a.length+1))
 for(let step=0;step<limit;step++){
    let j=-1,priority=0
    for(let i=32;i<d.length;i++)if(d[i]){
      let v=weight[i]*(1+0.1*rand())*Math.sqrt(Math.abs(d[i]))
      if(v>priority){priority=v;j=i}
    }
    if(j<0)return {moved:[...moved].sort((x,y)=>x-y),steps:step}
    let best=Infinity,R,L
    for(const r of lists[j]){
      if(side(r)*d[j]>=0)continue
      for(const l of r.bucket){
        if(side(l)===side(r)||l.extra.includes(j))continue
        let cost=(wait[r.k]>step||wait[l.k]>step?9:0)+rand()*0.15
        for(const v of r.extra)if(!l.extra.includes(v))cost+=weight[v]*(side(r)*d[v]<0?-1:1)
        for(const v of l.extra)if(!r.extra.includes(v))cost+=weight[v]*(side(l)*d[v]<0?-1:1)
        if(moved.has(l.k))cost-=0.1
        if(moved.has(r.k))cost-=0.1
        if(cost<best){best=cost;R=r;L=l}
      }
    }
    if(!R)return {why:"absent",bad:D.names[j]}
    flip(R,step);flip(L,step)
 }
 return {why:"budget",res:[...d].reduce((s,v)=>s+Math.abs(v),0)}
}

function generate(rows,names,seeds){
  const D=milkDesign(rows,names),lists=outerIndex(D)
  return seeds.map((seed,i)=>{
    const q=i+17
    if(q===28)return {q,seed,moved:[]}
    const r=coreSolver(D,q-28,seed)
    if(r.why)throw Error(r.why)
    const t=finish(D,lists,r,seed)
    if(t.why)throw Error(t.why)
    return {q,seed,moved:t.moved}
  }).map(v=>JSON.stringify(v)).join("\n")+"\n"
}
const raw=readFileSync(0,'utf8').trim().split(/\r?\n/).map(l=>l.split(',').map(x=>x.trim()).sort())
const names=JSON.parse(readFileSync(new URL('groceries32.json',import.meta.url),'utf8')).names
process.stdout.write(generate(raw,names,[2,2,25,9,3,2,2,1,1,1,1,0,1,2,1,1,1,1]))
