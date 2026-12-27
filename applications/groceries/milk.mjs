import {readFileSync} from 'node:fs'
import {summary, qs, quads, carve, pack, checkBackground, checkBlocks, complete, settings} from './basket-table.mjs'
function supports(raw,D){
 const trio=new Map(),quad=new Map()
 function add(map,code){map.set(code,1+(map.get(code)??0))}
 const index=new Map(D.names.map((a,i)=>[a,i]))
 for(const line of raw.trim().split(/\r?\n/)){
   const row=line.split(",").map(x=>index.get(x.trim())).filter(i=>i!==undefined).sort((a,b)=>a-b)
   for(let i=0;i<row.length;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
     const mask=(1<<row[i])|(1<<row[j])|(1<<row[k])
     add(trio,mask)
     for(let l=0;l<k;l++)add(quad,mask|(1<<row[l]))
   }
 }
 return quads(32).map(T=>{
   const m=qs(D,T), mask=T.reduce((s,i)=>s|1<<i,0), real=quad.get(mask)??0
   const triples=T.map(i=>mask^(1<<i))
   const support=triples.map(w=>trio.get(w)??0)
   let hi=Math.min(...support),lo=0,zero=D.N
   for(const i of T){
     let single=D.s[i]
     zero-=D.s[i]
     for(const j of T)if(i!==j){
       const p=D.p[i][j]
       single-=p
       if(i<j){
         zero+=p
         lo=Math.max(lo,T.reduce((x,k,h)=>x+(k!==i&&k!==j?support[h]:0),0)-p)
       }
     }
     const u= support[T.indexOf(i)]
     zero-=u
     hi=Math.min(hi,single+support.reduce((x,y)=>x+y,0)-u)
   }
   lo=Math.max(lo,-zero)
   if(real<lo||real>hi||hi>m)throw Error("strict-subset control")
   return {T,m,real,triples,support,lo,hi}
 })
}
function decisions(rows,k) {
 let maybe=0,actual=0,canRule=0,knownLow=0,knownHigh=0,nonempty=0
 for(const row of rows){
   maybe+=+(row.m>=k); actual+=+(row.real>=k)
   canRule+=+(Math.min(...row.support)<k && row.m>=k)
   knownLow+=+(row.hi<k && row.m>=k)
   knownHigh+=+(row.lo>=k)
   nonempty+=+(row.lo>0)
 }
 return {k,maybe,actual,canRule,knownLow,knownHigh,nonempty}
}
function changeMilk(rows) {
  // For each predictor list excluding milk, g is the change of milk
  // membership. Positive adds milk to previously milk-free baskets.
  // Indices 0,1,13,17,19,25 refer to the supplied ranked summary.
  const g=[
    [[1,19,25],-1],[[13,17,19,25],1],
    [[1,19],1],[[1,25],1],
    [[13,19],-1],[[17,19],-1],[[13,25],-1],[[17,25],-1],[[13,17],-1],
    [[1],-1],[[19],1],[[25],1],[[13],2],[[17],2],[[],-2]
  ]
  const copy=rows.map(a=>a.slice()),used=new Set()
  for(const [subset,c] of g) {
    const key=(c>0?subset:[0,...subset]).join()
    for(let j=0;j<Math.abs(c);j++){
      const i=rows.findIndex((x,k)=>!used.has(k)&&x.join()===key)
      if(i<0)throw Error("row missing")
      used.add(i);copy[i]=c<0?subset.slice():[0,...subset]
    }
  }
  return copy
}
function tripleVector(rows,n=32){
  const data=new Int32Array((n+1)**3), radix=n+1
  for(const row of rows) {
    data[0]++
    for(let i=0;i<row.length;i++){
      const a=row[i]+1
      data[a]++
      for(let j=0;j<i;j++){
        const b=a*radix+row[j]+1
        data[b]++
        for(let k=0;k<j;k++)data[b*radix+row[k]+1]++
      }
    }
  }
  return data
}
function milkCount(rows){
  const a=rows.filter(x=>[1,19,25].every(i=>x.includes(i)))
  return [a.length,a.filter(x=>x.includes(0)).length]
}
// Change only milk membership. Lists are exact (not inclusive).
// Positive count means adding it to that many matching, milk-free baskets.
function stronger(names) {
  const h="hygiene articles",f="flour",m="misc. beverages",b="berries",w="red/blush wine"
  const d="detergent",p="pickled vegetables"
  return [
    [[1,19,25,h],-1],[[13,17,19,25,f,m],1],
    [[1,19],1],[[1,25],1],
    [[13,19],-1],[[17,19,b],-1],[[13,25,w],-1],[[17,25],-1],[[13,17,b,d,p],-1],
    [[1],-1],[[19],1],[[25],1],[[13,w],1],[[13,b],1],[[17,b],1],[[17],1],
    [[11,f],-1],[[11],1],[[3,8,m],-1],[[3,8],1],
    [[h],1],[[d],1],[[p],1],
    ...[["dessert","ice cream"],["beverages","specialty bar"],["hygiene articles","sugar"],
      ["pot plants","specialty chocolate"],["onions","spread cheese"]].flatMap(([a,b])=>[[[a],-1],[[b],-1],[[a,b],1]])
  ].map(([set,v])=>[set.map(x=>typeof x==="string"?x:names[x]).sort(),v])
}
function applyChanges(rows,moves) {
 const result=rows.map(r=>r.slice()), picked=new Set()
 const milk="whole milk"
 for(const [other,v] of moves){
   const before=v>0?other:[...other,milk].sort()
   const after=v<0?other:[...other,milk].sort()
   if(!after.length)throw Error("empty")
   for(let i=0;i<Math.abs(v);i++){
     const j=rows.findIndex((row,k)=>!picked.has(k) && row.join()===before.join())
     if(j<0)throw Error("missing "+before)
     picked.add(j)
     result[j]=after.slice()
   }
 }
 return result
}
function compareArchives(a,b,names) {
  if(a.length!==b.length)throw Error("length change")
  const categories=Array.from(new Set(a.flat())).sort(),all=categories.length
  const index=new Map(categories.map((x,i)=>[x,i]))
  const to32=rows=>rows.map(r=>r.map(x=>names.indexOf(x)).filter(i=>i>=0).sort((u,v)=>u-v))
  function singlesPairs(rows){
    const counts=new Int32Array(all*all)
    for(const row of rows){
      if(!row.length || new Set(row).size!==row.length)throw Error("bad row")
      for(const i of row)for(const j of row) counts[index.get(i)*all+index.get(j)]++
    }
    return counts
  }
  const s=singlesPairs(a),t=singlesPairs(b)
  if(!s.every((v,j)=>v===t[j]))throw Error("global pair change")
  const s32=to32(a),t32=to32(b),v=tripleVector(s32),u=tripleVector(t32)
  if(!v.every((x,i)=>x===u[i]))throw Error("changed projected count")
  const left=milkCount(s32),right=milkCount(t32)
  if(left.join()!=="34,28"||right.join()!=="34,27")throw Error("rule mismatch")
  return {all,changed:a.filter((r,i)=>r.join()!==b[i].join()).length,left,right}
}
// Balanced positive class in the pinned mineCARs example. This computes
// its mathematical thresholds; it does not run the R package.
function assess(raw,D){
 const rows=supports(raw,D).filter(r=>r.T[0]===0)
 const k=Math.ceil(D.N*D.s[0]/(100*(D.N-D.s[0])))
 let eligible=0,observed=[],ambiguous=0,forcedOut=0,withTriples=0
 const extra=[]
 for(const r of rows) {
   const [m,i,j,l]=r.T
   const maxA=Math.min(D.p[i][j],D.p[i][l],D.p[j][l])
   const A=r.support[0]
   if(A>=k) {
     eligible++
     if(5*r.real>=4*A)observed.push({T:r.T,coverage:A,both:r.real})
     if(5*r.hi>=4*A && 5*r.lo<4*A)withTriples++
   }
   if(maxA<k || 5*r.m<4*k){forcedOut++;continue}
   if(r.m<k)throw Error("additional lower-end test needed")
   // The all-pairs review covers q=0 and q=m. If m=maxA, the
   // upper witness necessarily has A=m. Otherwise inspect it.
   if(r.m<maxA) {
     const K=carve(D,r.T)
     let bag
     for(const opts of settings){bag=pack(K,r.T,...opts);if(bag)break}
     if(!bag)throw Error("no direct upper witness")
     const part={bag,fixed:[],start:0,last:r.m}
     const reconstructed=complete(D,r.T,part,r.m)
     let a=0
     for(const [u,count] of reconstructed)
       if([i,j,l].every(h=>u.includes(h)))a+=count
     if(a<k || 5*r.m<4*a)throw Error("confidence not reached")
     extra.push({T:r.T,coverage:a,both:r.m})
   }
   ambiguous++
 }
 return {k,total:rows.length,eligible,observed,forcedOut,ambiguous,withTriples,extra}
}
function reportMilk(raw,D){
  if(JSON.stringify(summary(raw))!==JSON.stringify(D))throw Error("source mismatch")
  const a=raw.trim().split(/\r?\n/).map(l=>l.split(',').map(x=>x.trim()).sort())
  const b=applyChanges(a,stronger(D.names))
  const old=assess(raw,D),alt=assess(b.map(v=>v.join(",")).join("\n"),D)
  const small=a.map(row=>row.map(x=>D.names.indexOf(x)).filter(i=>i>=0).sort((x,y)=>x-y))
  const other=changeMilk(small)
  const v=tripleVector(small),w=tripleVector(other)
  if(!v.every((j,k)=>j===w[k])||milkCount(other).join()!=="34,27")throw Error("small trade")
  const q=supports(raw,D)
  return {old,alternativeRules:alt.observed,moved:a.flatMap((row,i)=>row.join()===b[i].join()?[]:[i]),trade:compareArchives(a,b,D.names),
    top32Changed:small.filter((a,i)=>a.join()!==other[i].join()).length,
    observedExample:q.find(x=>x.T.join()==="0,1,2,4"),
    itemsetTests:[10,50,99,984].map(k=>decisions(q,k))}
}
const data=JSON.parse(readFileSync(new URL('groceries32.json',import.meta.url),'utf8'))
console.log(JSON.stringify(reportMilk(readFileSync(0,'utf8'),data)))
