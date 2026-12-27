'use strict';
(() => {
const $ = id=>document.getElementById(id)
const cn=$('plot'),ctx=cn.getContext('2d')
const D=RECORDS.series
const AX={
 reserve:{name:'Spare tries',short:'Spare',family:0},
 total:{name:'Powers that fit',short:'Powers',family:0},
 used:{name:'% already used',short:'Used %',family:0},
 big:{name:'Primes > 229',short:'Primes > 229',family:1},
 mid:{name:'Primes > 97',short:'Primes > 97',family:1},
 all:{name:'Distinct primes',short:'All primes',family:1}
}
for (const id of ['y','z']){
 for(const [v,a] of Object.entries(AX)) $(id).add(new Option(a.name,v))
}
$('y').value='reserve';$('z').value='all'
let solid=true,count=49,three=true, yaw=.60, elev=.50, k=64, r=0, K=110, lim=80, W=0, H=0, cache, projected=[], frame=0
const clamp=(a,x,b)=>Math.max(a,Math.min(b,x))
const rad=2*Math.PI
const col={ink:'#123047',quiet:'#456175',teal:'#006b65',blue:'#234980',red:'#bd471e',grid:'#dae3e8'}
function height(j){return Math.min(lim,D[j][1])}
function band(j,v){
 const h=j+v,d=D[j][2]
 const b={k:j,r:v,reserve:v,total:h,used:100*j/h,all:d,big:Math.max(0,d-49),mid:Math.max(0,d-24)}
 if(j<=15){
    const [all,mid,big]=RECORDS.actual[j]
    return {...b,all,mid,big}
 }
 if((edge||$('finite').checked) && RECORDS.screens.some(([l,u])=>l<=h&&h<u)){
  const [l,,t,m]=RECORDS.screens.find(([l,u])=>l<=h && h<u)
  const a=Math.min(j,l)
  b.mid=Math.max(b.mid,a-t)
  b.big=Math.max(b.big,a-t-m,D[a][2]-24-m)
 }
 if(edge||$('finite').checked){
    const row=RECORDS.tight.find(([l,u])=>l<=h&&h<u)
    if(row){
      const [l,,m,g]=row
      b.big=Math.max(b.big,18-Math.max(0,l-j),Math.min(b.mid-(m-1)-Math.max(0,j-l),g-Math.max(0,l-j)))
    }
 }
 return b
}
function pretty(t){return t>999?t.toLocaleString('en-US'):String(t)}
function nice(n){
 const step=10**Math.floor(Math.log10(Math.max(1,n)/4))
 return [1,1.5,2,2.5,3,4,5,6,7.5,8,9,10,12].map(v=>v*step*4).find(v=>v>=n)||n
}
function updateAxes(which){
 const a=$('y'),b=$('z')
 if(AX[a.value].family===AX[b.value].family){
   const other=which==='z'?a:b
   other.value=AX[a.value].family?'reserve':'big'
 }
 if(!three && AX[a.value].family) [a.value,b.value]=[b.value,a.value]
 if((which==='y'||which==='z') && (a.value==='used'||b.value==='used'))$('limit').value='all'
 $('y').value=a.value
 $('zName').textContent=three?'Z':'Color'
 $('swap').disabled=!three
 $('home').disabled=!three
 $('flat').setAttribute('aria-pressed',String(!three))
 $('volume').setAttribute('aria-pressed',String(three&&!solid))
 $('solid').setAttribute('aria-pressed',String(solid))
 $('selection').hidden=!solid
 $('cutLabel').hidden=!solid
 $('lowLegend').hidden=solid
 $('highLegend').hidden=solid
 for(const id of ['y','z']) for(const opt of $(id).options)
   opt.disabled=!three && AX[opt.value].family !== Number(id==='z')
 $('hint').textContent=three?'Drag to spin · Tap to inspect':'Tap the band to inspect'
 cn.style.cursor=three?'grab':'crosshair'
}
function prepare(){
 K=+$('end').value
 lim=$('limit').value==='all'?Math.max(...D.slice(1,K+1).map(a=>a[1])):+$('limit').value
 // Keep a meaningful view when the low-spare zoom has no late records yet.
 if(lim===20 && K===21){lim=80;$('limit').value='80'}
 const a=$('y').value,b=$('z').value,tone=AX[b].family?b:a
 const top={reserve:lim,total:K+lim,used:100,all:D[K][2],big:0,mid:0}
 const colRows=[],actual=[],lower=[],upper=[]
 const M=Math.min(88,lim)
 let zmax=0
 for(let j=1;j<=K;j++){
   const lo=D[j][0],hi=height(j)
   if(lo>hi)continue
   if(j<=15){actual.push(band(j,lo));continue}
   const rr=[]
   for(let s=0;s<=M;s++){
     // Keep the exact boundary rows when the full height is thousands of tries.
     const tail=Math.min(30,hi-lo)
     const step=hi-lo>M&&s>tail?tail+(hi-lo-tail)*((s-tail)/(M-tail))**1.55:s
     const p=band(j,Math.round(lo+(hi-lo>M?step:(hi-lo)*s/M)))
     zmax=Math.max(zmax,p[tone])
     rr.push(p)
   }
   lower.push(rr[0])
   if(D[j][1]<=lim) upper.push(rr[M])
   colRows.push(rr)
 }
 for(const p of actual)zmax=Math.max(zmax,p[tone])
 const solidData=solid?makeSolid(tone):null
 if(solid)zmax=Math.max(solidData.maxCost,...actual.map(p=>p.big))
 top[tone]=solid?K+.5:Math.max(1,zmax)
 const ya=nice(top[a]),zb=nice(top[b])
 cache={a,b,tone,ya,zb,solidData,zmax,actual,lower,upper,colRows,M}
 $('scaleTitle').textContent=solid?'Primes above 229 · lower bound':'Minimum required · '+AX[tone].short.toLowerCase()
 $('maxZ').textContent=zmax
 $('help').textContent=(zmax===0?'No positive prime requirement on this scale. ':'')+
   (upper.length<colRows.length?'Upper bounds above '+pretty(lim)+' spare tries are clipped. ':'')+
   (solid?'The solid shows counts still open. X is the number of failures.':'Shading shows bounds only.')
 const pc=a==='used'||b==='used'
 const powers=a==='total'||b==='total'
 $('percentNote').hidden=!pc&&!powers
 $('lowLegend').lastChild.nodeValue=pc?'Upper limit on % used':'Lower bound'
 $('highLegend').lastChild.nodeValue='Smallest example we have'
 $('percentNote').textContent=pc?(upper.length<colRows.length?'Zoom hides lower percentages. Choose Full range to restore them. ':'')+
   'At 15 failures the record used 15 of 60 tries (25%). After 15 the region shows uncertainty. The upper limit lets 64 powers pay for up to 64 failures.':powers?'The search gives a floor of 64 powers after the 15th failure. From 64 onward the line climbs one per step because a try has to fit to count as a failure. The guaranteed number left stays zero.':''
 $('k').max=K
 k=Math.min(k,K)
 if(D[k][0]>lim) k=K
 setPoint(k,r)
}
function setPoint(j,v,requested=-1){
 k=clamp(1,Math.round(j),K)
 if(height(k)<D[k][0]){
   const reachable=Array.from({length:K},(_,i)=>i+1).filter(i=>D[i][0]<=height(i))
   k=reachable.reduce((a,b)=>Math.abs(a-k)<Math.abs(b-k)?a:b)
 }
 r=clamp(D[k][0],Math.round(v),height(k))
 $('k').value=k;$('r').min=D[k][0];$('r').max=height(k);$('r').value=r
 $('r').disabled=height(k)===D[k][0]
 $('kv').value=k;$('rv').value=r
 $('less').disabled=k===1;$('more').disabled=k===K
 $('up').disabled=r===height(k);$('down').disabled=r===D[k][0]
 const b=band(k,r),lo=D[k][0],hi=D[k][1]
 const percent=(x)=>Number((100*k/(k+x)).toFixed(1))+'%'
 $('numbers').textContent=k+' of '+pretty(k+r)+' tries used ('+percent(r)+')  ·  '+(r===0?'No tries left':pretty(r)+' left')
 const what=AX[cache.a].family?cache.b:cache.a
 const basis=k<64?'The search ruled out numbers with fewer than 64 tries.':k===64?'The search and the need to fit 64 tries give the same minimum.':'A '+k+'-failure number has to fit at least '+k+' tries.'
 $('interval').textContent=lo===hi?'The record for '+k+' failures fits '+(k+r)+' powers.':
   what==='used'?'The smallest example we have uses '+k+' of '+pretty(k+hi)+' tries ('+percent(hi)+'). A smaller one could use up to '+percent(lo)+' of its tries.':
   basis+' The smallest example we have fits '+pretty(k+hi)+'. That leaves '+lo+' to '+pretty(hi)+' spare.'
 const source=$('finite').checked && b.big>Math.max(0,b.all-49)
 $('reading').textContent=(k<=15?'The reported record uses ':'At this point, '+k+' failures require at least ')+b.all+' distinct prime squares. At least '+b.mid+' need primes above 97, including at least '+b.big+' above 229.'+
    (source?' The finite checks raise the last requirement from '+Math.max(0,b.all-49)+' to '+b.big+'.':'')+
    (r===0?' The bounds still leave this case open.':'')
 if(solid)selectCount(b,requested)
 $('explainExample').textContent='This example fails the first '+k+' tries and has '+pretty(hi)+' spare. It gives the upper bound even when you select a different point.'
 $('witness').textContent=RECORDS.examples[k]
 $('wstatus').textContent='Verifying the divisions…'
 const saved=k
 requestAnimationFrame(()=>{if(saved===k) verifyExample(k)})
 drawSoon()
}
const primes=[]
for(let p=3;p<2000;p+=2) if(!primes.some(q=>p%q===0))primes.push(p)
const checked={}
function verifyExample(j){
 if(!checked[j]){
   const n=BigInt(RECORDS.examples[j])
   let ok=n>1n<<BigInt(j) && n%2n===1n && n.toString(2).length-1-j===D[j][1]
   const found=new Set()
   for(const p of primes){
     const m=p*p,v=Number(n%BigInt(m))
     let w=2
     for(let i=1;i<=j;i++){if(v===w)found.add(i);w=w*2%m}
     if(found.size===j)break
   }
   checked[j]=ok && found.size===j
 }
 $('wstatus').textContent=checked[j]?'All '+j+' square divisors checked here by direct division.':'Example verification failed.'
}
function color(v){
 const t=clamp(0,v/Math.max(1,cache.zmax),1)
 const stops=[[252,225,172],[102,190,182],[66,116,182]],a=t<=.5?0:1,f=2*t-a
 return 'rgb('+stops[a].map((x,i)=>Math.round(x+(stops[a+1][i]-x)*f)).join(',')+')'
}
function drawSoon(){if(!frame)frame=requestAnimationFrame(()=>{frame=0;draw()})}
function line(pts,c,w=1,dash=[]){
 ctx.strokeStyle=c;ctx.lineWidth=w;ctx.setLineDash(dash);ctx.beginPath()
 pts.forEach((p,i)=>{if(i===0||p.jump)ctx.moveTo(p.x,p.y);else ctx.lineTo(p.x,p.y)})
 ctx.stroke();ctx.setLineDash([])
}
function dot(p,c,s=4){
 ctx.fillStyle=c;ctx.beginPath();ctx.arc(p.x,p.y,s,0,rad);ctx.fill()
}
function label(p,t,align='center',c=col.quiet,bold=false){
 ctx.fillStyle=c;ctx.textAlign=align;ctx.textBaseline='middle'
 ctx.font=(bold?'600 ':'')+(W<550?'11.5px':'13px')+' system-ui'
 ctx.fillText(t,p.x,p.y)
}
// A count is the number of distinct smallest prime-square witnesses, one per try.
// On the first two projections the count ranges over a conservative interval.
// For all primes we retain separate runs, including missing integers.
function possibilities(j,v,tone) {
 const p=band(j,v)
 if(j<=15)return [[p[tone],p.big]]
 if(tone==='big')return Array.from({length:j-p.big+1},(_,i)=>[i+p.big,i+p.big])
 const h=j+v
 const older=$('finite').checked && RECORDS.screens.find(([l,u])=>l<=h && h<u)
 const tight=$('finite').checked && RECORDS.tight.find(([l,u])=>l<=h && h<u)
 const options=tone==='all'?RECORDS.counts[j]:Array.from({length:j-p.mid+1},(_,i)=>[i+p.mid,0])
 return options.map(([d,miss])=>{
    const mid=tone==='all'?Math.max(p.mid,d-24+miss):d
    let big=Math.max(p.big,mid-25)
    if(older)big=Math.max(big,mid-older[3]-Math.max(0,j-older[0]))
    if(tight){
      const [l,,m,g]=tight
      big=Math.max(big,Math.min(mid-(m-1)-Math.max(0,j-l),g-Math.max(0,l-j)))
    }
    return [d,big]
 })
}
function seriesRanges(values) {
 const runs=[]
 for(const v of values){
   if(!runs.length||runs.at(-1)[1]+1!==v)runs.push([v,v])
   else runs.at(-1)[1]=v
 }
 return runs.map(([x,y])=>x===y?String(x):x+'–'+y).join(', ')
}
function selectCount(b,requested) {
 const key=cache.tone,options=possibilities(k,r,key), values=options.map(t=>t[0])
 const min=values[0],max=values.at(-1)
 count=values.reduce((u,v)=>Math.abs(u-requested)<=Math.abs(v-requested)?u:v)
 $('countName').textContent=AX[key].name+' at this point'
 $('cv').value=count
 $('count').min=min;$('count').max=max;$('count').value=count
 $('count').disabled=max===min
 $('smallC').textContent=min;$('largeC').textContent=max
 const gaps=[]
 for(let t=min;t<=max;t++) if(!values.includes(t))gaps.push(t)
 $('holes').textContent=gaps.length?'Excluded here · '+seriesRanges(gaps):k<=15?'Reported record':'No gaps inside this bound'
 const size=max-min+1
 $('ribbon').replaceChildren()
 for(const [v,c] of options){
  const box=document.createElement('span')
  box.style.left=100*(v-min)/size+'%';box.style.width=100/size+'%';box.style.background=color(c)
  $('ribbon').append(box)
 }
 const u=100/size
 $('count').style.left='calc('+(u/2)+'% - 8.5px)'
 $('count').style.width='calc('+(100-u)+'% + 17px)'
 $('count').style.minWidth='0'
 const bound=options.find(t=>t[0]===count)[1]
 let clause=k<=15?'This record uses '+b.all+' distinct primes, including '+b.big+' above 229.':
   'For '+count+' '+(key==='all'?'distinct primes':key==='big'?'primes above 229':'primes above 97')+
   ', '+(key==='big'?'the lower bound is '+b.big+'.':'at least '+bound+' must exceed 229.')
 if(k>15 && key==='all')clause+=' The counts left open are '+seriesRanges(values)+'.'
 if(k===64&&key==='all')clause+=' The jump from 55 to 59 comes from whether 9 can help.'
 if(r===0)clause+=' No example is known at this point.'
 $('reading').textContent=clause
}
// One unit of thickness per integer count and failure index. The spare axis
// is split whenever a finite search changes the lower bound.
function makeSolid(tone) {
 const stacks=new Map(),runs=[],step=512
 const bounds=[...new Set([...RECORDS.screens,...RECORDS.tight].flatMap(([l,u])=>[l,u]))].sort((a,b)=>a-b)
 let maxCost=0
 for(let j=16;j<=K;j++){
   const lo=D[j][0],hi=height(j)
   if(hi<lo)continue
   const cuts=[lo,...bounds.map(l=>l-j).filter(v=>v>lo&&v<=hi),hi+1]
   for(let i=0;i+1<cuts.length;i++){
     const start=cuts[i],end=cuts[i+1]-1
     for(const [d,cost] of possibilities(j,start,tone)){
       const idx=j*step+d
       if(!stacks.has(idx))stacks.set(idx,[])
       const items=stacks.get(idx)
       maxCost=Math.max(cost,maxCost)
       if(items.length&&items.at(-1).end===start-1&&items.at(-1).cost===cost)items.at(-1).end=end
       else {const node={j,d,cost,start,end};items.push(node);runs.push(node)}
     }
   }
 }
 return {stacks,runs,step,maxCost}
}
function drawSolid(proj,anchors){
 const {tone,solidData:{runs,stacks,step}}=cache
 const flipped=AX[cache.a].family
 const xDir=Math.sin(yaw)<0?1:-1
 const dDir=(flipped?Math.sin(elev):Math.cos(yaw))>0?1:-1
 const maxK=$('cut').checked?k:K
 const tiles=[]
 const at=(j,r,d)=>proj({k:j,r,reserve:r,total:j+r,used:100*j/(j+r),[tone]:d})
 const emitted=(j,d,cost,x0,x1,r0,r1,t0,t1,kind)=>{
   const vertices=[at(x0,r0,t0),at(x1,r0,t1),at(x1,r1,t1),at(x0,r1,t0)]
   if(kind===2)vertices.splice(0,4,at(x0,r0,t0),at(x1,r0,t0),at(x1,r0,t1),at(x0,r0,t1))
   tiles.push({vertices,cost,kind,j,d,z:vertices.reduce((s,p)=>s+p.d,0)})
 }
 function outside(idx,l,h,go){
   for(const n of stacks.get(idx)||[]){
     if(n.end<l)continue
     if(n.start>h)break
     if(n.start>l)go(l,n.start-1)
     l=Math.max(l,n.end+1)
   }
   if(l<=h)go(l,h)
 }
 const points=[]
 for(const {j,d,cost,start,end} of runs){
   if(j>maxK)continue
   const index=j*step+d,lo=D[j][0],hi=height(j),rm=v=>Math.max(lo,v-.5),rp=v=>Math.min(hi,v+.5)
   const xl=j-.5,xr=j+.5,dl=Math.max(0,d-.5),dr=d+.5
   const x=xDir===1?xr:xl,t=dDir===1?dr:dl
   outside(j===maxK&&xDir===1?-1:index+step*xDir,start,end,(l,h)=>{
     emitted(j,d,cost,x,x,rm(l),rp(h),dl,dr,0)
   })
   outside(index+dDir,start,end,(l,h)=>emitted(j,d,cost,xl,xr,rm(l),rp(h),t,t,1))
   const above=(flipped?Math.cos(yaw):Math.sin(elev))>0
   for(const top of [true,false]){
     if(hi!==lo&&above!==(cache[flipped?'b':'a']==='used'?!top:top))continue
     const v=top?end:start,edge=top?rp(v):rm(v)
     if(stacks.get(index).some(n=>n.start<=v+(top?1:-1)&&v+(top?1:-1)<=n.end))continue
     emitted(j,d,cost,xl,xr,edge,edge,dl,dr,2)
   }
   for(const v of [start,end]){
     const a=at(j,v,d);a.p.k=j;a.p.r=v;a.p.value=d;points.push(a)
   }
 }
 tiles.sort((a,b)=>a.z-b.z)
 const palette=Array.from({length:cache.zmax+1},(_,i)=>color(i))
 ctx.lineJoin='round'
 for(const {vertices,cost,kind} of tiles){
   ctx.beginPath()
   vertices.forEach((p,i)=>i===0?ctx.moveTo(p.x,p.y):ctx.lineTo(p.x,p.y))
   ctx.closePath()
   ctx.fillStyle=palette[cost];ctx.fill();ctx.strokeStyle=ctx.fillStyle;ctx.lineWidth=.8;ctx.stroke()
   ctx.fillStyle=['#12345030','#12345008','#ffffff23'][kind];ctx.fill()
 }
 // For selected k mark each run at the selected spare value. Never connect
 // across a missing prime count, even when one side is only one value wide.
 const groups=[]
 for(const [v] of possibilities(k,r,tone)){
   if(!groups.length||v>groups.at(-1)[1]+1)groups.push([v,v])
   else groups.at(-1)[1]=v
 }
 for(const [l,h] of groups){
    const ends=[at(k,r,l-.39),at(k,r,h+.39)]
    line(ends,'white',4.4);line(ends,col.ink,2.6)
 }
 projected=anchors.concat(points)
 const focus=at(k,r,count)
 dot(focus,col.ink,7.8);dot(focus,'white',6);dot(focus,col.ink,3.6)
}

// Cuts across the entire domain of possible input sizes. Each band starts
// at one of these integer counts of powers. No example upper bound is used.
const limitRows=RECORDS.screens.map(([l,u,t,m])=>{
 const joint=RECORDS.tight.find(g=>g[0]===l)
 return {l,u,t,m:joint?joint[2]-1:m}
})
limitRows.push({l:limitRows.at(-1).u,u:Infinity,t:Infinity,m:25})
const endStep=83
let edge=false,straight=false,edgeCache
const eK=()=>+$('edgeK').value,eM=()=>+$('edgeM').value,eQ=()=>+$('edgeQ').value
function lowerByGroup(j,m,q) {
 // m is measured across positions 1 to 64, including all hits even on
 // positions already spoiled. Negative m allows all groups. q=45 means off.
 const a=Math.min(j,64)
 for(const row of limitRows){
    const {l,u,t}=row
    const h=Math.max(j,l)
    if(h>=u || m>row.m)continue
    const room=m<0?row.m:m
    const p=band(j,h-j)
    const forced=Math.max(p.big, D[a][2]-24-room,a-t-room)
    if(q!==45&&forced>q)continue
    return {h,forced,room}
 }
 return null
}
function buildEdge(){
 const j=eK(),m=eM(),q=eQ(),mode=$('edgeZ').value,spare=$('edgeY').value==='reserve'
 const f=lowerByGroup(j,m,q)
 const active=mode==='medium',n=active?25:44
 const h0=spare?0:64
 const h1=spare?72:84
 const selected=active?(m<0?-1:m):(q===45?-1:q)
 const plot=[]
 for(let i=16;i<=endStep;i++){
   const row=[]
   for(let z=0;z<=n;z++){
      const g=lowerByGroup(i,active?z:m,active?q:z)
      row.push(g?{i,z,h:g.h,y:g.h-(spare?i:0),gain:g.h-Math.max(64,i)}:null)
   }
   plot.push(row)
 }
 edgeCache={spare,active,j,m,q,n,h0,h1,plot,selected}
 $('edgeKV').value=j
 $('edgeMV').value=m<0?'Any':m
 $('edgeQV').value=q===45?'Off':q
 for(const [id,x,u,v] of [['edge',j,16,endStep],['m',m,-1,25],['q',q,0,45]]){
   $(id+'Less').disabled=x<=u;$(id+'More').disabled=x>=v
 }
 $('hint').textContent=straight?'Red · All numbers     Blue · Selected group':'Drag to spin · Tap a group'
 $('straight').setAttribute('aria-pressed',String(straight))
 $('home').disabled=straight
 $('edgeIntro').textContent=straight?'Compare the same number of failures with and without your restrictions.':
   active?'Depth counts primes from 101 through 229 that hit in the first 64 tries. Height gives the minimum size left open in each group.':
   'Depth limits the number of primes above 229 that can help. This is a test of an assumption. We have no such limit for all numbers.'
 const plain=Math.max(64,j),limited=q<45
 $('edgeResult').textContent=f?
   j+' failures need at least '+f.h+' powers · '+(f.h-j)+' spare':
   'No size passes these tests at '+j+' failures'
 const text=[]
 if(f){
   if(f.h>plain)text.push('The unrestricted lower bound is '+plain+'. Your selection raises it by '+(f.h-plain)+'.')
   else text.push('This matches the unrestricted lower bound.')
   if(m>=9&&j<=65)text.push('Nine or more active primes rule out every input with 64 or 65 powers.')
   if(m>=11)text.push('The searches also bound how many can be active in the next size ranges.')
   if(j===64&&limited&&q<18)text.push('At 64 or 65 powers, 38 small hits plus at most 8 medium ones leave at least 18 more. A cap of '+q+' is too low.')
   else if(j===64&&f.h===64)text.push('At most 38 small hits plus '+f.room+' medium ones leave at least '+(26-f.room)+' larger primes to find.')
   if(f.h>65||j!==64)text.push('At that minimum size, at least '+f.forced+' primes above 229 would have to help.')
 }else text.push('There are too few primes allowed to explain the failures, even with more spare tries. Remove the cap to see the unrestricted case.')
 $('edgeWhy').textContent=text.join(' ')
 $('edgeMeaning').textContent=(straight?'':(active?'The steps across the depth show actual size exclusions.':'Larger caps allow more possibilities.'))+
   (limited?' The cap is hypothetical.':' The cap is off.')+
   (m<0?' All activity levels are allowed.':' The activity restriction applies only to this group.')+
   ' These tests leave the general case open.'
 drawSoon()
}
function drawEdge(){
 const {spare,active,j,m,q,n,h0,h1,plot,selected}=edgeCache
 const XT=[16,32,48,64,83],YT=spare?[0,18,36,54,72]:[64,69,74,79,84]
 const ZT=active?[0,5,9,15,20,25]:[0,10,18,30,44]
 const x=i=>(i-16)/(endStep-16),y=v=>(v-h0)/(h1-h0),z=r=>r/n
 const title=spare?'Spare tries':'Powers that fit',zTitle=active?'Active primes 101–229':'Cap above 229'
 const foot={x:W/2,y:H-12}
 const small=W<540
 const marker=p=>{dot(p,col.ink,7.5);dot(p,'white',5.6);dot(p,col.ink,3.7)}
 projected=[]
 if(straight){
   const p=(i,v)=>({x:43+x(i)*(W-69),y:H-54-y(v)*(H-112)})
   label({x:43,y:37},title,'left',col.ink,true)
   for(const v of YT){
      const l=p(16,v)
      line([l,p(endStep,v)],col.grid)
      label({x:l.x-10,y:l.y},v,'right')
   }
   for(const i of XT){
      const l=p(i,h0)
      label({x:l.x,y:l.y+15},i)
   }
   const base=[],curve=[]
   for(let i=16;i<=endStep;i++){
      const v=lowerByGroup(i,m,q)
      const a=p(i,Math.max(64,i)-(spare?i:0))
      base.push(a)
      if(v){
        const b=p(i,v.h-(spare?i:0))
        line([a,b],'#a1d5cd',Math.max(1,(W-69)/(endStep-16)+.4))
        curve.push({...b,jump:i>16&&!lowerByGroup(i-1,m,q)})
      }
      for(let t=0;t<=24;t++)projected.push({...p(i,h0+(h1-h0)*t/24),p:{i}})
   }
   line(base,col.red,4.2)
   line(curve,col.blue,2.6,[7,4])
   const chosen=lowerByGroup(j,m,q)
   if(chosen){
     const a=p(j,Math.max(64,j)-(spare?j:0)),b=p(j,chosen.h-(spare?j:0))
     line([a,b],col.ink,1.5)
     dot(a,col.red,4);marker(b)
   }
   label(foot,'Initial failures','center',col.ink,true)
   return
 }
 const c=Math.cos(yaw),s=Math.sin(yaw),e=Math.cos(elev),f=Math.sin(elev)
 const rot=(i,v,t)=>{
    const X=2.5*(x(i)-.5),Y=1.25*(y(v)-.5),Z=1.7*(active?.5-z(t):z(t)-.5),d=-s*X+c*Z
    return {x:c*X+s*Z,y:f*d-e*Y,d:e*d+f*Y}
 }
 const box=[]
 for(const a of [16,endStep])for(const b of [h0,h1])for(const t of [0,n])box.push(rot(a,b,t))
 const ex=Math.max(...box.map(a=>a.x)),ey=Math.max(...box.map(a=>a.y))
 const mx=(W-(small?80:130))/(2*ex),my=(H-119)/(2*ey)
 const map=(i,v,t)=>{const u=rot(i,v,t);return {x:W/2+u.x*Math.min(mx,1.3*my),y:H/2-1+u.y*Math.min(my,1.4*mx),d:u.d}}
 const frontX=s>0?16:endStep,frontZ=(c>0)!==active?n:0
 const farX=16+endStep-frontX,farZ=n-frontZ
 for(const v of YT)line([map(farX,v,frontZ),map(farX,v,farZ),map(frontX,v,farZ)],col.grid)
 for(const i of XT)line([map(i,h0,0),map(i,h0,n)],col.grid)
 for(const r of ZT)line([map(16,h0,r),map(endStep,h0,r)],col.grid)
 const left=[16,endStep].flatMap(i=>[0,n].map(r=>({i,r,...map(i,h0,r)}))).sort((p,q)=>p.x-q.x)[0]
 line([map(left.i,h0,left.r),map(left.i,h1,left.r)],'#829aa9',1.3)
 line([map(farX,h0,frontZ),map(frontX,h0,frontZ),map(frontX,h0,farZ)],'#829aa9',1.3)
 const labels=[]
 function add(a,t,dx,dy,bold=false){
   const w=String(t).length*(small?7:8)+6
   const X=clamp(w/2+2,a.x+dx,W-w/2-2),Y=a.y+dy
   if(labels.some(p=>Math.abs(p.x-X)<(p.w+w)/2 && Math.abs(p.y-Y)<15))return
   labels.push({x:X,y:Y,w});label({x:X,y:Y},t,'center',bold?col.ink:col.quiet,bold)
 }
 add(map(left.i,h1,left.r),title,4,-17,true)
 add(map((16+endStep)/2,h0,frontZ),'Failures',0,31,true)
 add(map(frontX,h0,n/2),active?'Active':'Cap',0,31,true)
 for(const i of XT)add(map(i,h0,frontZ),i,0,14)
 for(const l of ZT)add(map(frontX,h0,l),l,0,14)
 for(const v of YT)add(map(left.i,v,left.r),v,-18,0)
 const faces=[]
 function face(points,shade,kind=0){
    faces.push({points,d:points.reduce((s,a)=>s+a.d,0)/points.length,shade,kind})
 }
 for(const row of plot)for(const a of row)if(a){
    const {i,y:v,z:t,gain}=a,il=Math.max(16,i-.5),ir=Math.min(endStep,i+.5),tl=Math.max(0,t-.5),tr=Math.min(n,t+.5)
    const shade=gain===0?'#e7d0a3':gain<=2?'#97d7c6':gain<=5?'#4bb5aa':gain<=10?'#31889a':'#305699'
    const p=map(i,v,t)
    projected.push({...p,p:{i,t}})
    face([map(il,v,tl),map(ir,v,tl),map(ir,v,tr),map(il,v,tr)],shade)
    const behind=plot[i-16][t+1]
    if(behind&&behind.y!==v)face([map(il,v,tr),map(ir,v,tr),map(ir,behind.y,tr),map(il,behind.y,tr)],shade,1)
    const next=plot[i+1-16]?.[t]
    if(next&&next.y!==v)face([map(ir,v,tl),map(ir,v,tr),map(ir,next.y,tr),map(ir,next.y,tl)],shade,2)
 }
 faces.sort((a,b)=>a.d-b.d)
 ctx.lineJoin='round'
 for(const {points,shade,kind} of faces){
   ctx.beginPath();points.forEach((p,i)=>i?ctx.lineTo(p.x,p.y):ctx.moveTo(p.x,p.y));ctx.closePath()
   ctx.fillStyle=shade;ctx.fill();ctx.strokeStyle=shade;ctx.lineWidth=.8;ctx.stroke()
   if(kind){ctx.fillStyle=kind===1?'#1a345435':'#1a345415';ctx.fill()}
 }
 const profile=plot[j-16].filter(Boolean).map(a=>map(a.i,a.y,a.z))
 line(profile,'#16395490',1.8)
 const chosen=lowerByGroup(j,m,q)
 const edge=selected<0?(active?0:n):selected
 const trace=[]
 for(const row of plot){
   const a=row[edge]
   if(a)trace.push(map(a.i,a.y,a.z))
 }
 if(selected>=0){line(trace,'white',4);line(trace,col.ink,2.2)}
 if(chosen){
   const loc=active&&m===-1?chosen.room:edge
   const u=map(j,chosen.h-(spare?j:0),loc)
   line([map(j,h0,loc),u],col.ink,1.4,[3,3])
   marker(u)
 }
 label(foot,'Depth · '+zTitle,'center',col.ink,true)
}
function toggleEdge(v){
 edge=v
 $('chart').classList.toggle('showEdge',v)
 document.querySelectorAll('.edge').forEach(el=>el.hidden=!v)
 $('limits').setAttribute('aria-pressed',String(v))
 if(v){
   for(const id of ['solid','volume','flat'])$(id).setAttribute('aria-pressed','false')
   buildEdge()
 }
}
$('limits').onclick=()=>toggleEdge(true)
$('straight').onclick=()=>{straight=!straight;buildEdge()}
for(const id of ['edgeY','edgeZ','edgeK','edgeM','edgeQ'])$(id).oninput=buildEdge
for(const [key,id] of [['edge','edgeK'],['m','edgeM'],['q','edgeQ']])for(const [word,d] of [['Less',-1],['More',1]]){
 $(key+word).onclick=()=>{$(id).value=+$(id).value+d;buildEdge()}
}
for(const [key,m,q] of [['case8',8,45],['case9',9,45],['case17',-1,17],['caseAll',-1,45]]){
 $(key).onclick=()=>{
   $('edgeK').value=64;$('edgeM').value=m;$('edgeQ').value=q
   $('edgeZ').value=q===45?'medium':'cap';buildEdge()
 }
}

function draw(){
 if(!cache)return
 W=cn.clientWidth;H=cn.clientHeight
 const pixel=Math.min(2,devicePixelRatio||1)
 if(cn.width!==Math.round(W*pixel)||cn.height!==Math.round(H*pixel)){
   cn.width=Math.round(W*pixel);cn.height=Math.round(H*pixel)
 }
 ctx.setTransform(pixel,0,0,pixel,0,0)
 ctx.clearRect(0,0,W,H)
 if(edge){drawEdge();return}
 const {a,b,ya,zb,actual,lower,upper,tone,colRows,M}=cache
 const tickN=W<520?2:4
 const ticks=K===64?[1,16,32,48,64]:K===21?[1,5,10,15,21]:K===83?[1,16,32,48,64,83]:K===110?[1,16,32,48,64,83,110]:[1,50,100,150,200,257]
 let map
 if(three){
   const c=Math.cos(yaw),s=Math.sin(yaw),e=Math.cos(elev),f=Math.sin(elev)
   const rotate=(i,j,h)=>{
     const x=2.4*(i-.5),y=1.35*(j-.5),z=1.35*(h-.5),d=-s*x+c*z
     return {x:c*x+s*z,y:f*d-e*y,d:e*d+f*y}
   }
   const ext=[]
   for(const i of [0,1])for(const j of [0,1])for(const h of [0,1])ext.push(rotate(i,j,h))
   const ex=Math.max(...ext.map(p=>p.x)),ey=Math.max(...ext.map(p=>p.y))
   const px=(W-(W<540?83:125))/(2*ex),py=(H-114)/(2*ey)
   // Maintain equal projection units while keeping mobile plots legible.
   const sx=Math.min(px,py*(W<540?1.35:1.18)),sy=Math.min(py,px*1.25)
   map=(i,j,h)=>{const p=rotate(i,j,h);return {x:W/2+p.x*sx,y:H/2-3+p.y*sy,d:p.d}}
   const xf=s>0?1:0,zf=c>0?0:1
   for(let l=0;l<=4;l++){
      const v=l/4
      line([map(v,0,0),map(v,0,1)],col.grid)
      line([map(0,0,v),map(1,0,v)],col.grid)
      line([map(xf,v,1-zf),map(xf,v,zf),map(1-xf,v,zf)],col.grid)
   }
   for(const [i,h] of [[xf,zf],[xf,1-zf],[1-xf,zf]])
     line([map(i,0,h),map(i,1,h)],col.grid)
   const xNear=1-xf,zNear=1-zf
   const axisY=[0,1].flatMap(i=>[0,1].map(h=>({i,h,...map(i,0,h)}))).sort((p,q)=>p.x-q.x)[0]
   const yt=t=>map(axisY.i,t,axisY.h),xt=t=>map(t,0,zNear),zt=t=>map(xNear,0,t)
   line([xt(0),xt(1)],'#90a5b3',1.35)
   line([zt(0),zt(1)],'#90a5b3',1.35)
   line([yt(0),yt(1)],'#90a5b3',1.35)
   const labels=[]
   function put(x,y,t,bold=false){
     const w=String(t).length*(W<540?7:8)+6
     x=clamp(w/2+1,x,W-w/2-1)
     if(labels.some(q=>Math.abs(q.x-x)<(q.w+w)/2 && Math.abs(q.y-y)<16))return
     labels.push({x,y,w});label({x,y},t,'center',bold?col.ink:col.quiet,bold)
   }
   const yy=yt(1);put(yy.x-11,yy.y-15,'Y',true)
   const xx=xt(.5),zz=zt(.5)
   put(xx.x,xx.y+31,'X',true);put(zz.x,zz.y+31,'Z',true)
   for(const l of ticks){const p=xt((l-1)/(K-1));put(p.x,p.y+13,l)}
   for(let l=0;l<=tickN;l++){
     const v=l/tickN,p=yt(v),q=zt(v)
     put(p.x-18,p.y,Math.round(ya*v)+(a==='used'?'%':''))
     put(q.x,q.y+13,Math.round(zb*v)+(b==='used'?'%':''))
   }
 }else{
   const x0=W<520?41:59,x1=W-20,y0=52,y1=H-52
   map=(i,j,h)=>({x:x0+(x1-x0)*i,y:y1-(y1-y0)*j,d:h})
   for(let i=0;i<=4;i++){
     const q=map(0,i/4,0)
     line([q,map(1,i/4,0)],col.grid)
     label({x:q.x-8,y:q.y},Math.round(ya*i/4)+(a==='used'?'%':''),'right')
   }
   label({x:x0,y:35},AX[a].name,'left',col.ink,true)
   for(const l of ticks){const p=map((l-1)/(K-1),0,0);label({x:p.x,y:p.y+16},l)}
 }
 label({x:W/2,y:H-12},'X   Initial failures','center',col.ink,true)
 const proj=p=>({...map((p.k-1)/(K-1),p[a]/ya,p[b]/zb),p})
 if(solid){
   const anchors=actual.filter(p=>!$('cut').checked||p.k<=k).map(proj)
   line(anchors,col.teal,3)
   for(const p of anchors)dot(p,col.teal,2.8)
   drawSolid(proj,anchors)
   return
 }
 const mesh=colRows.map(rr=>rr.map(proj)),tiles=[]
 for(let i=1;i<mesh.length;i++)for(let h=1;h<=M;h++){
   const u=mesh[i-1][h-1],v=mesh[i][h-1],w=mesh[i][h],q=mesh[i-1][h]
   tiles.push({u,v,w,q,d:u.d+v.d+w.d+q.d})
 }
 if(three)tiles.sort((a,b)=>a.d-b.d)
 const colors=Array.from({length:cache.zmax+1},(_,i)=>color(i))
 ctx.lineJoin='round'
 for(const {u,v,w,q} of tiles){
   ctx.beginPath();ctx.moveTo(u.x,u.y);ctx.lineTo(v.x,v.y);ctx.lineTo(w.x,w.y);ctx.lineTo(q.x,q.y);ctx.closePath()
   ctx.fillStyle=colors[Math.round((u.p[tone]+v.p[tone]+w.p[tone]+q.p[tone])/4)]
   ctx.fill();ctx.lineWidth=.75;ctx.strokeStyle=ctx.fillStyle;ctx.stroke()
 }
 if(three){
   for(let i=0;i<mesh.length;i+=Math.ceil(mesh.length/20))line(mesh[i],'rgba(23,55,72,.23)',.8)
   for(let i=0;i<=M;i+=Math.ceil(M/8))line(mesh.map(c=>c[i]),'rgba(23,55,72,.17)',.7)
 }
 const path=(arr,c,w,dash=[])=>{
   const pts=arr.map((p,i)=>({...proj(p),jump:i>0 && p.k!==arr[i-1].k+1}))
   line(pts,c,w,dash)
   if(arr.length<24)for(const p of pts)dot(p,c,W<550?2.3:3)
   return pts
 }
 const anchors=path(actual,col.teal,3.5)
 path(lower,col.red,2.4)
 path(upper,col.blue,2.2,[6,4])
 projected=mesh.flat().concat(anchors)
 const point=proj(band(k,r)),slice=mesh.find(arr=>arr[0].p.k===k)
 if(slice)line(slice,'#112f4777',1.55,[3,3])
 dot(point,col.ink,7.8);dot(point,'white',6);dot(point,col.ink,3.6)
 if(!three && W>432){
   const t=proj(band(15,45))
   if(lim>=45)label({x:t.x-4,y:t.y-17},a==='used'?'25%':a==='total'?'60':'45','right',col.teal,true)
 }
}
for(const j of [2,16,64,65])$('at'+j).onclick=()=>{
 if(K<j)$('end').value='110'
 if(lim<D[j][0])$('limit').value='80'
 prepare();setPoint(j,D[j][0])
}
let start=null
function turn(dx,dy){
 yaw+=dx
 elev=clamp(-1.46,elev+dy,1.46)
 drawSoon()
}
cn.addEventListener('pointerdown',e=>{
 cn.setPointerCapture(e.pointerId)
 start={x:e.clientX,y:e.clientY,u:e.clientX,v:e.clientY,moved:false}
})
cn.addEventListener('pointermove',e=>{
 if(!start)return
 const x=e.clientX,y=e.clientY
 if(Math.hypot(x-start.x,y-start.y)>4)start.moved=true
 if((edge?!straight:three)&&start.moved)turn((x-start.u)/130,(y-start.v)/135)
 start.u=x;start.v=y
})
cn.addEventListener('pointercancel',()=>{start=null})
cn.addEventListener('pointerup',e=>{
 if(start && (!start.moved||(edge?straight:!three))){
   const rect=cn.getBoundingClientRect()
   let best=Infinity,hit
   for(const u of projected){
     const d=(u.x-e.clientX+rect.left)**2+(u.y-e.clientY+rect.top)**2
     if(d<best){best=d;hit=u.p}
   }
   if(hit && best<46**2){
     if(edge){
       $('edgeK').value=hit.i
       if(hit.t!=null)$(edgeCache.active?'edgeM':'edgeQ').value=hit.t
       buildEdge()
     }else setPoint(hit.k,hit.r,hit.value)
   }
 }
 start=null
})
cn.addEventListener('keydown',e=>{
 const p={ArrowLeft:[-1,0],ArrowRight:[1,0],ArrowUp:[0,-1],ArrowDown:[0,1]}[e.key]
 if(!p)return
 e.preventDefault()
 if(edge&&straight){$('edgeK').value=eK()+p[0];buildEdge()}
 else if(edge||three)turn(p[0]*.13,p[1]*.1)
 else setPoint(k+p[0],r-p[1])
})
for(const id of ['end','limit','y','z','finite'])$(id).addEventListener('change',()=>{updateAxes(id);prepare()})
$('swap').onclick=()=>{const y=$('y').value;$('y').value=$('z').value;$('z').value=y;updateAxes();prepare()}
$('home').onclick=()=>{yaw=.60;elev=.50;drawSoon()}
for(const id of ['solid','volume','flat'])$(id).onclick=()=>{
 toggleEdge(false)
 const prev=solid;solid=id==='solid';three=id!=='flat'
 if(prev!==solid) {
    const control=AX[$('y').value].family?$('y'):$('z')
    if(prev&&control.value==='all')control.value='big'
    if(solid&&control.value==='big')control.value='all'
 }
 updateAxes();prepare()
}
$('cut').onchange=()=>drawSoon()
$('count').oninput=()=>{
 const v=+$('count').value
 const choices=possibilities(k,r,cache.tone).map(t=>t[0])
 const eligible=choices.filter(x=>v>count?x>=v:x<=v)
 setPoint(k,r,(v>count?eligible[0]:eligible.at(-1))??v)
}
$('k').oninput=()=>setPoint(+$('k').value,r)
$('r').oninput=()=>setPoint(k,+$('r').value)
for(const [id,dk,dr] of [['less',-1,0],['more',1,0],['down',0,-1],['up',0,1]])$(id).onclick=()=>{
 let j=k+dk
 while(j>0&&j<=K&&D[j][0]>lim)j+=dk
 if(j>0&&j<=K)setPoint(j,r+dr)
}
new ResizeObserver(drawSoon).observe(cn)
updateAxes()
prepare()
if(location.hash==='#limits'||location.hash==='#compare'){straight=location.hash==='#compare';toggleEdge(true)}
})()
