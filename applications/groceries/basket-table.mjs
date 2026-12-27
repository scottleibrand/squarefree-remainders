// The witnesses use this aggregate input only. Index labels by descending
// singleton frequency and break ties lexically. No baskets are retained.
function summary(raw) {
  const rows=raw.trim().split(/\r?\n/).map(l=>l.split(',').map(x=>x.trim()))
  const f=new Map()
  for(const row of rows) {
    if(new Set(row).size!==row.length)throw Error("duplicate item")
    for(const a of row)f.set(a,(f.get(a)??0)+1)
  }
  const names=[...f.keys()].sort((x,y)=>f.get(y)-f.get(x)||(x<y?-1:x>y?1:0)).slice(0,32)
  const s=names.map(a=>f.get(a)), p=names.map(()=>Array(32).fill(0))
  for(const row of rows){
    const v=row.map(x=>names.indexOf(x)).filter(x=>x!==-1)
    for(const i of v)for(const j of v)if(i!==j)p[i][j]++
  }
  if(rows.length!==9835 || f.size!==169)throw Error("wrong data source")
  return {N:rows.length,names,s,p}
}
function qs(D,T) {
  let h=Infinity
  for(let i of T)for(let j of T)if(i<j)h=Math.min(h,D.p[i][j])
  return h
}
function quads(n,r=4){
 let cases=[],v=[]
 function step(j){
   if(v.length===r)cases.push(v.slice())
   else for(let i=j;i<=n-r+v.length;i++){v.push(i);step(i+1);v.pop()}
 }
 step(0)
 return cases
}
// The local construction needs exactly this much of each single.
// Its cost drops by one after a full period of t-2 target counts.
function singleBudget(t,m) {
  let use=0
  for(let j=0;j<=Math.min(m,t-3);j++) {
    const z=m-j
    use=Math.max(use,j+(t-1)*(Math.floor(z/(t-2))+z%(t-2)))
  }
  return use
}
function carve(D,T,width=qs(D,T)) {
  const t=T.length, use=singleBudget(t,width)
  const p=D.p.map(a=>a.slice()), s=D.s.slice(), N=D.N-(t*use-(t-1)*width)
  for(const i of T){
    s[i]-=use
    for(const j of T)if(i!==j)p[i][j]-=width
  }
  return {p,s,N,use,m:width}
}

// Greedy construction of higher atoms for the residual problem.
// d_i is total unmet pair demand incident to i. Once d_i <= s_i
// for all i, use one row per residual pair, then singles and empties.
// A failed attempt has no implication for the true support range.
function pack(D,T,chunk=13,preferred=7,bias=1) {
  const hit=D.s.map((v,i)=>Number(T.includes(i)))
  const n=32, S=D.s.slice(),P=D.p.map(x=>x.slice())
  const d=P.map(row=>row.reduce((t,x)=>t+x,0)), weights=S.map(()=>1)
  for(const i of T) weights[i]=bias
  const bag=[],score=S.map((v,i)=>Math.sqrt(d[i])/v)
  let remaining=D.N-S.reduce((x,y)=>x+y,0)+d.reduce((x,y)=>x+y,0)/2
  for(let steps=0;steps<5000;steps++) {
    let best=0, first=-1
    for(let j=0;j<n;j++)if(d[j]>S[j]){
      if(S[j]<=0)return null
      const rank=(d[j]/S[j]-1)*weights[j]
      if(rank>best){best=rank;first=j}
    }
    if(first<0)return remaining>=0?bag:null
    const limit=preferred>0?preferred:Math.max(3,Math.ceil(d[first]/S[first])+1-preferred)
    const group=[first], capacity=P[first].slice()
    let inTarget=hit[first]
    let size=chunk
    while(group.length<limit) {
      let j=-1,max=0
      for(let i=0;i<n;i++)if(capacity[i]>0 && hit[i]+inTarget<T.length){
        const value=capacity[i]*score[i]
        if(value>max){max=value;j=i}
      }
      if(j<0)break
      size=Math.min(size,capacity[j])
      group.push(j)
      inTarget+=hit[j]
      const row=P[j]
      for(let i=0;i<n;i++)if(capacity[i]>row[i])capacity[i]=row[i]
    }
    if(group.length<3){
      let x=-1,y=-1,v=0
      for(let i=0;i<n;i++)for(let j=0;j<i;j++){
        const z=Math.min(P[first][i],P[first][j],P[i][j])
        if(z>v){v=z;x=i;y=j}
      }
      if(!v)return null
      group.length=1;group.push(x,y)
      size=Math.min(chunk,v)
    }
    for(let k of group)size=Math.min(size,S[k])
    if(size<=0)return null
    const c=group.length-1
    remaining-=c*(c-1)/2*size
    if(remaining<0)return null
    for(let i of group) {
      S[i]-=size;d[i]-=c*size
      score[i]=d[i]===0?0:Math.sqrt(d[i])/S[i]
      for(let j of group)if(i!==j)P[i][j]-=size
    }
    bag.push([group,size])
  }
  return null
}
function checkBackground(D,T,bag){
  // Complete the table without using the search's internal bookkeeping.
  const n=D.s.length, s=D.s.slice(), p=D.p.map(v=>v.slice())
  let N=D.N
  for(const [u,v] of bag) {
    if(u.length<3 || v<=0 || !Number.isInteger(v) || T.every(i=>u.includes(i)))
      throw Error("background atom")
    N-=v
    for(let i=0;i<u.length;++i) {
      const x=u[i]
      if(x<0||x>=n)throw Error("index")
      s[x]-=v
      for(let j=i+1;j<u.length;++j) {
        const a=Math.min(x,u[j]),b=Math.max(x,u[j])
        if(a===b || (p[a][b]-=v)<0)throw Error("pair")
      }
    }
  }
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
    if(p[i][j]<0)throw Error("negative")
    N-=p[i][j]
    s[i]-=p[i][j];s[j]-=p[i][j]
  }
  for(let v of s){if(v<0)throw Error("unmet demand");N-=v}
  if(N<0)throw Error("too many rows")
  return N
}

// Vary the target count from 0 through w. One atom per omitted
// coordinate gets floor((w-q)/(t-2)), then fill residual pairs,
// singletons and the empty row. Verify all local cells directly.
function drawer(t,w,q) {
  const top=(1<<t)-1,block=Array(top+1).fill(0)
  const use=singleBudget(t,w), N=t*use-(t-1)*w
  const f=Math.floor((w-q)/(t-2)),r=(w-q)%(t-2)
  block[top]=q
  for(let i=0;i<t;i++){
    block[top^(1<<i)]=f
    for(let j=0;j<i;j++)block[(1<<i)|(1<<j)]=r
    block[1<<i]=use-q-(t-1)*(f+r)
  }
  block[0]=N-block.reduce((a,b)=>a+b,0)
  return block
}
function checkBlocks(t,upper){
  let trials=0
  for(let w=0;w<=upper;w++) {
    const empty={N:0,s:Array(t).fill(0),p:Array.from({length:t},()=>Array(t).fill(0))}
    const cap=carve(empty,Array.from({length:t},(_,i)=>i),w)
    for(let q=0;q<=w;++q){
      let cell=drawer(t,w,q)
      if(cell.some(x=>x<0||!Number.isInteger(x)))throw Error("invalid local pattern")
      for(let m=1;m<cell.length;m*=2)for(let k=0;k<cell.length;k++)if(!(m&k))cell[k]+=cell[k|m]
      if(cell[0]!==-cap.N || cell.at(-1)!==q)throw Error("local margins")
      for(let i=0;i<t;i++){
        if(cell[1<<i]!==cap.use)throw Error("local single")
        for(let j=0;j<i;j++)if(cell[(1<<i)|(1<<j)]!==w)throw Error("local pair")
      }
      trials++
    }
  }
  return trials
}

function complete(D,T,part,q) {
  // Return an actual weighted table, independently checking it against
  // all the supplied counts. Membership lists use zero-based item IDs.
  const {start,last}=part
  if(q<start||q>last||!Number.isSafeInteger(q)) throw Error("bad target")
  const {s,p,N}=D, n=s.length
  const rows=[...part.fixed,...part.bag]
  const cell=drawer(T.length,last-start,q-start)
  for(let k=0;k<cell.length;k++)if(cell[k])rows.push([T.filter((_,j)=>k&(1<<j)),cell[k]])
  const singles=s.slice(),pairs=p.map(x=>x.slice())
  let left=N
  for(const [group,weight] of rows){
    left-=weight
    for(const i of group){
      singles[i]-=weight
      for(const j of group)if(i!==j)pairs[i][j]-=weight
    }
  }
  for(let i=0;i<n;i++)for(let j=0;j<i;j++){
    const v=pairs[i][j]
    singles[i]-=v;singles[j]-=v;left-=v
    if(v)rows.push([[i,j],v])
  }
  for(let i=0;i<n;i++){
    if(singles[i])rows.push([[i],singles[i]])
    left-=singles[i]
  }
  if(left)rows.push([[],left])
  verifyTable(D,T,q,rows)
  return rows
}
function verifyTable(D,T,q,rows) {
  const n=D.s.length, mask=Array(n).fill(0)
  const count=mask.map(()=>mask.slice())
  let N=0,together=0
  for(const [items,v] of rows) {
    if(!Number.isSafeInteger(v) || v<=0 || new Set(items).size!==items.length)throw Error("invalid weight or pattern")
    N+=v
    for(const i of items) {
      if(!Number.isInteger(i)||i<0||i>=n)throw Error("unknown item")
      for(const j of items)count[i][j]+=v
    }
    if(T.every(i=>items.includes(i)))together+=v
  }
  if(N!==D.N || together!==q)throw Error("bad N or target")
  for(let i=0;i<n;i++)for(let j=0;j<n;j++)
    if(count[i][j]!== (i===j?D.s[i]:D.p[i][j])) throw Error("bad margin")
}

const settings=[[13,7,1],[8,7,1],[10,7,2],[17,7,1],[8,-1,1],[5,7,1],[15,-1,1],[4,-1,1],[6,-2,1],[7,7,0.5]]

export {summary, qs, quads, carve, pack, checkBackground, checkBlocks, complete, settings}
