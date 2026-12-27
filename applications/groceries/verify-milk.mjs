import {readFileSync} from 'node:fs'
// Independent certificate checker. No solver, other project modules,
// stored summary or private data required. Run with Node 18 or later.
function checkMilk(csv,jsonl) {
  function check(b,why){ if(!b)throw Error(why) }
  const rows=csv.trim().split(/\r?\n/).map(x=>x.split(',').map(v=>v.trim()))
  const support=new Map()
  for(const r of rows) {
    check(r.length>0 && new Set(r).size===r.length,"bad transaction")
    for(const x of r)support.set(x,(support.get(x)??0)+1)
  }
  check(rows.length===9835 && support.size===169,"wrong snapshot")
  const milk="whole milk", A="other vegetables", B="domestic eggs", C="curd"
  const top=[...support.keys()].sort((a,b)=>support.get(b)-support.get(a)||(a<b?-1:a>b?1:0)).slice(0,32)
  check([milk,A,B,C].every(x=>top.includes(x)),"outside projection")
  const includes=(row,items)=>items.every(x=>row.includes(x))
  const count=(...items)=>rows.filter(row=>includes(row,items)).length
  const covered=count(A,B,C), together=count(milk,A,B,C)
  const lower=covered+count(milk,B,C)-count(B,C)
  check(covered===34 && together===28 && lower===17,"unexpected supports")
  const seen=new Set()
  for(const line of jsonl.trim().split(/\r?\n/)) {
    const {q,moved}=JSON.parse(line)
    check(Number.isInteger(q)&&q>=lower&&q<=covered&&!seen.has(q),"target")
    seen.add(q)
    check(new Set(moved).size===moved.length,"duplicate row")
    // Only milk changes. Accumulate the change to every count that can
    // possibly be affected, directly from the original row numbers.
    let population=0,value=together
    const singles=new Map(),pairs=new Map()
    const add=(m,k,v)=>m.set(k,(m.get(k)??0)+v)
    for(const i of moved) {
      check(Number.isInteger(i)&&i>=0&&i<rows.length,"row index")
      const row=rows[i], sign=row.includes(milk)?-1:1
      check(sign===1||row.length>1,"would empty basket")
      population+=sign
      if(includes(row,[A,B,C]))value+=sign
      const subset=[]
      for(const x of row)if(x!==milk) {
        add(singles,x,sign)
        if(top.includes(x))subset.push(x)
      }
      subset.sort()
      for(let j=0;j<subset.length;j++)for(let k=0;k<j;k++)
        add(pairs,JSON.stringify([subset[k],subset[j]]),sign)
    }
    check(!population,"milk total changed")
    check([...singles.values()].every(v=>v===0),"changed pair")
    check([...pairs.values()].every(v=>v===0),"changed triple")
    check(value===q,"wrong four-way count")
  }
  check(seen.size===covered-lower+1,"missing integer")
  return {population:rows.length,covered,together,lower,upper:covered,witnesses:seen.size}
}
const original=readFileSync(0,'utf8')
const cert=readFileSync(new URL('milk-witnesses.jsonl',import.meta.url),'utf8')
console.log(JSON.stringify(checkMilk(original,cert)))
