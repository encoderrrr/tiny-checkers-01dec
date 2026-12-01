import json,os,urllib.request as u
E=os.environ["MAKEFUN_ENV_URL"]
def post(p,b):return json.load(u.urlopen(E+p,json.dumps(b).encode()))
D=((1,-1),(1,1),(-1,-1),(-1,1));DR=((0,1),(2,3));S=[];PM=[0]*32;PK=[0]*32
def I(r,f):return r*4+f//2 if 0<=r<8 and 0<=f<8 else -1
for q in range(32):
 r=q>>2;f=(q&3)*2+(r&1)
 S.append(tuple(I(r+a,f+b) for a,b in D))
 v=[0,1,3,6,10,15,22,0][r]
 if 2<=r<=5 and 2<=f<=5:v+=4
 if f==0 or f==7:v-=2
 if r==0:v+=6 if f in(2,6) else 3 if f==4 else 0
 PM[q]=v;c=min(f,7-f)+min(r,7-r);PK[q]=3*c-6
CR=(15<<28,15)
B=W=K=0;Sd=0;Q=0;GP=0;PC=400;ND=0;LM=0;AB=0;NB=20000
TT={};KL=[0]*800
def jp(st,q,kg,oc,th,tk,ms):
 a=0
 for d in (0,1,2,3) if kg else DR[Sd]:
  mi=S[q][d]
  if mi<0 or not th>>mi&1:continue
  l=S[mi][d]
  if l<0 or oc>>l&1:continue
  a=1;t=tk|1<<mi
  if not kg and CR[Sd]>>l&1:ms.append(st|l<<5|1<<10|t<<11)
  else:jp(st,l,kg,oc^1<<mi,th^1<<mi,t,ms)
 if not a and tk:ms.append(st|q<<5|tk<<11)
def gn():
 us=B if Sd==0 else W;th=W if Sd==0 else B;oc=B|W;ms=[];u=us
 while u:
  x=u&-u;u^=x;q=x.bit_length()-1
  jp(q,q,K>>q&1,oc^x,th,0,ms)
 if ms:return ms
 u=us
 while u:
  x=u&-u;u^=x;q=x.bit_length()-1
  kg=K>>q&1
  for d in (0,1,2,3) if kg else DR[Sd]:
   t=S[q][d]
   if t>=0 and not oc>>t&1:ms.append(q|t<<5|(CR[Sd]>>t&1)*(1-kg)<<10)
 return ms
def ev(v):
 a=p=n=0
 for m,P,T,s in((B,PM,PK,1),(W,PM,PK,-1)):
  while m:
   x=m&-m;m^=x;q=x.bit_length()-1;n+=1
   t=K>>q&1;qq=31-q if s<0 else q;a+=s*(300 if t else 100);p+=s*(T[qq] if t else P[qq])
 s=a+p+a*(24-n)//96
 return s+2*v if Sd==0 else 2*v-s
def mk(m):
 global B,W,K,Sd,Q
 f=m&31;t=m>>5&31;c=m>>11;cr=m>>10&1;wk=K>>f&1
 if Sd==0:W&=~c;B=B^1<<f|1<<t
 else:B&=~c;W=W^1<<f|1<<t
 K&=~c
 if wk:K^=1<<f|1<<t
 elif cr:K|=1<<t
 Q=0 if c else Q+1;Sd^=1
def sr(d,a,b,p):
 global ND,AB,B,W,K,Sd,Q
 ND+=1
 if LM and ND>=LM:AB=1;return 0
 if Q>=40:return 0
 key=B,W,K,Sd,Q;e=TT.get(key);tm=-1
 if e and GP+p<PC and e[0]>=d:
  s=e[1]
  if s>99872:s-=p
  elif s<-99872:s+=p
  if e[2]==1 or e[2]==2 and s>=b or e[2]==3 and s<=a:return s
  tm=e[3]
 ms=gn()
 if not ms:return -100000+p
 if GP+p>=PC:return 0
 if d<=0 and not ms[0]>>11:return ev(len(ms))
 om=[]
 for m in ms:
  c=m>>11;sc=0
  if m==tm:sc=1<<30
  elif c:sc=1<<29|c.bit_count()*16+(c&K).bit_count()*8|m>>10&1
  elif m>>10&1:sc=1<<28
  elif m==KL[p*2] or m==KL[p*2+1]:sc=1<<27
  om.append((-sc,m))
 om.sort()
 a0=a;best=-100001;bm=ms[0]
 for _,m in om:
  A=B,W,K,Sd,Q
  mk(m)
  sc=-sr(d-1,-b,-a,p+1)
  B,W,K,Sd,Q=A
  if AB:return 0
  if sc>best:best=sc;bm=m
  if sc>a:a=sc
  if a>=b:
   if not m>>11 and not m>>10&1:
    if KL[p*2]!=m:KL[p*2+1]=KL[p*2];KL[p*2]=m
   break
 TT[key]=(d,best+(p if best>99872 else -p if best<-99872 else 0),1+(best>=b)+2*(best<=a0),bm)
 return best
sq=lambda n:(int(n[1])-1)*4+(ord(n[0])-97>>1)
def choose(g):
 global B,W,K,Sd,Q,GP,PC,ND,LM,AB
 s=g["position"].split();B=W=K=0
 for i,ch in enumerate(s[0]):
  if ch!='.':
   v=1<<i;k='bBwW'.index(ch)
   B|=v if k<2 else 0;W|=v if k>1 else 0;K|=v if k&1 else 0
 Sd=s[1]!='b'
 Q=int(s[2]);GP=g["plies"];PC=g["max_plies"]
 rm=[]
 for mv in g["legal_moves"]:
  ps=[mv[i:i+2] for i in range(0,len(mv),2)]
  f=sq(ps[0]);t=sq(ps[-1]);c=0
  for x,y in zip(ps,ps[1:]):
   fa,ra=ord(x[0])-97,int(x[1])-1;fb,rb=ord(y[0])-97,int(y[1])-1
   if abs(rb-ra)>1:c|=1<<((ra+rb)//2*4+((fa+fb)//2>>1))
  cr=CR[Sd]>>t&1 and s[0][f] in 'bw'
  rm.append((f|t<<5|cr<<10|c<<11,mv))
 if len(rm)==1:return rm[0][1]
 RMD={m:mv for m,mv in rm}
 ND=0;AB=0;LM=0
 order=[m for m,_ in rm];best=rm[0][1]
 for d in range(1,64):
  LM=0 if d==1 else NB
  a=-100001;sc0={}
  for m in order:
   A=B,W,K,Sd,Q
   mk(m)
   sc=-sr(d-1,-100001,-a,1)
   B,W,K,Sd,Q=A
   if AB:break
   sc0[m]=sc
   if sc>a:a=sc
  if AB:break
  order.sort(key=sc0.get,reverse=True)
  best=RMD[order[0]]
  if sc0[order[0]]>99872:break
 return best
while True:
 g=post("/game",{})
 if g["status"]=="done":break
 while g["status"]=="your_move":
  g=post("/move",{"game":g["game"],"move":choose(g)})
