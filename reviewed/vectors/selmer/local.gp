/* For the 2-descent, the dual isogeny identifies X-6*th with its class on E+. */
redunit(F,q,a,l)={my(v=nfeltval(F,a,q));if(v%l,error("ramified class"));nfmodpr(F,a/q.p^v,q)};
char2(F,q,a)=redunit(F,q,a,2)^((q.p^q.f-1)/2)!=1;
liftK(a,b)=subst(lift(a),y,b);
frob(P,p)=apply(z->z^p,P);
pointred(K,v,G)={if(nfeltval(K,G[1],v)<0,return([0]));apply(a->nfmodpr(K,a,v),G)};
/* Independent halving, using the x-coordinate of [2] and testing ordinates. */
canhalf(E,P,t)={if(#P==1,return(1));my(X=P[1],f=x^4-4*X*x^3+3456*x+1728*X,rs=polrootsff(t^0*f));for(i=1,#rs,if(issquare(rs[i]^3-432),return(1)));0};
seqgen(E,gg)={my(S=List([[0]]),m=Map());mapput(m,[0],1);for(i=1,#gg,my(old=Vec(S),P=gg[i]);while(!mapisdefined(m,P),for(j=1,#old,listput(S,elladd(E,P,old[j])));P=elladd(E,P,gg[i]));for(j=1,#S,mapput(m,S[j],1)));Vec(S)};
/* A trace-zero tuple stored in the ordered geometric embeddings. */
tuples(E,t,p,f)={my(G=ellgroup(E,,1)[3],S=if(f==3,seqgen(E,apply(P->ellsub(E,frob(P,p),P),G)),seqgen(E,G)));
 if(f==1,return(concat(vector(#S,i,vector(#S,j,[S[i],S[j],ellneg(E,elladd(E,S[i],S[j]))])))));
 if(f==2,return(apply(P->my(Q=frob(P,p));[ellneg(E,elladd(E,P,Q)),P,Q],S)));
 apply(P->[P,frob(P,p),frob(frob(P,p),p)],S)};
fer(P)=if(#P==1,[1,-1,0],[36-P[2],36+P[2],-6*P[1]]);
physical(V,d,p)={if(#Set(V)<3,return(1));my(A=fer(V[1]),B=fer(V[2]),L=vector(3,i,A[i%3+1]*B[(i+1)%3+1]-B[i%3+1]*A[(i+1)%3+1]));L/=select(z->z!=0,L)[1];my(a=L[1]^3,b=L[2]^3,c=L[3]^3,D=(a+b-c)^2-4*a*b);if(!D,error("separable discriminant"));(D/d)^((p-1)/6)==1};
maskdot(m,u)=hammingweight(bitand(m,u))%2;
/* At q of B above v identify the root of 2 in the fixed embedding y=s. */
labels(q,p,t,s)={my(a=nfmodpr(M,base,q),h=nfmodpr(M,th,q),m=ffembed(a,t),b=ffmap(m,a),c=ffmap(m,h));
 for(j=1,q.f,if(b==s,return(6*c));b=b^p;c=c^p);error("embedding alignment")};
lchar(P,r,card)={if(#P==1,return(0));my(z=P[1]-r);if(z==0,z=3*r^2);z^((card-1)/2)!=1};
/* Exact 2-primary order-free coset sieve at small primes. */
localtwo(d,K,p,pv,pw,columns)={my(f=vecmax(apply(v->v.f,pv)),t=ffgen([p,f],'a),E=ellinit([0,-432],t),rs=Vec(polrootsff(t^0*subst(g,y,x))),ids=List(),labs=List(),cv=List(),sizes=List());
 if(f==2,rs=concat(select(a->a^p==a,rs),select(a->a^p!=a,rs)));
 for(i=1,#pv,my(v=pv[i],fv=v.f,qv=select(j->nfeltval(M,liftK(nfbasistoalg(K,v.gen[2]),base),pw[j])>0,vector(#pw,j,j)));
   if(#qv==1,next);
   if(#qv!=3,error("unexpected fibre at 1 mod 3"));
   my(u=nfbasistoalg(K,v.gen[2]),ix=select(j->subst(lift(u),y,rs[j])==0,vector(3,j,j))[1]);
   for(iq=1,#qv,my(j=qv[iq]);listput(ids,ix);listput(labs,labels(pw[j],p,t,rs[ix]));listput(cv,columns[j]);listput(sizes,p^fv)));
 screentwo(d,p,f,t,E,ids,labs,cv,sizes,2^#sg-1)};
screentwo(d,p,f,t,E,ids,labs,cv,sizes,nb)={
 my(ex=ellgroup(E)[1],e=valuation(ex,2),odd=ex/2^e);
 if(!#ids,return([0,vector(nb,i,1)]));
 my(V=tuples(E,t,p,f),B=Map(),A=Map());
 for(i=1,#V,my(W=apply(P->ellmul(E,P,odd),V[i]));mapput(B,W,1);if(!mapisdefined(A,W) && physical(V[i],d,p),mapput(A,W,1)));
 my(res=vector(nb),keys=Vec(B));
 for(i=1,#keys,my(W=keys[i],which=select(m->sum(j=1,#ids,maskdot(m,cv[j])!=lchar(W[ids[j]],labs[j],sizes[j]))==0,vector(nb,j,j)));
   for(k=0,e,if(mapisdefined(A,W),for(j=1,#which,res[which[j]]=bitor(res[which[j]],2^k)));W=apply(P->ellmul(E,P,2),W)));
 if(vecmin(apply(z->bittest(z,e),res))!=1,error("identity escape failed"));
 [e,res]};
go(d,pt,primes,probes)={my(K=nfinit(g),E0=ellinit([0,0,1,0,-7],K),W=[],G=[],a0=0,divs=0,eligible=vector(2^#sg-1,i,i));
 if(pt!=[],W=apply(z->Mod(z,g),pt);if(!ellisoncurve(E0,W),error("witness"));my(R);while(ellisdivisible(E0,W,2,&R),W=R;divs++);G=[4*W[1],8*W[2]+4];a0=liftK(G[1],base)-6*th);
 for(i=1,#primes,my(p=primes[i]);if(d%p==0 || poldisc(g)%p==0,next);
   my(pv=idealprimedec(K,p),pw=idealprimedec(M,p),columns=vector(#pw,j,sum(k=1,#sg,char2(M,pw[j],sg[k])*2^(k-1))),obs=[],half=[],deg=apply(v->v.f,pv),ex=vector(#pv));
   if(G!=[],obs=apply(q->char2(M,q,a0),pw);eligible=select(m->sum(j=1,#pw,maskdot(m,columns[j])!=obs[j])==0,eligible);if(!#eligible,error("Selmer mismatch ",d," ",p)));
   for(j=1,#pv,my(v=pv[j],t=ffgen(nfmodpr(K,1,v)),E=ellinit([0,-432],t));ex[j]=ellgroup(E)[1];
     if(G!=[],my(Q=pointred(K,v,G),u=liftK(nfbasistoalg(K,v.gen[2]),base),over=select(k->nfeltval(M,u,pw[k])>0,vector(#pw,k,k)),bit=vecmax(vector(#over,k,obs[over[k]])));
       if(!ellisoncurve(E,Q) || canhalf(E,Q,t)!=1-bit,error("independent halving mismatch ",d," ",p));
       my(a=valuation(ex[j],2),b=valuation(ellorder(E,Q),2),inv=select(m->m%2==0,ellgroup(E)));
       if(!bit && b>max(0,a-1) || bit && vecmin(apply(m->valuation(m,2),inv))==a && b!=a,error("2-order mismatch"));
       half=concat(half,1-bit)));
   my(row=if(setsearch(probes,p),localtwo(d,K,p,pv,pw,columns),[]));
   print("p|",p,"|",deg,"|",ex,"|",columns,"|",obs,"|",half,"|",row));
 print("witness|",divs,"|",if(G==[],[],eligible));};
