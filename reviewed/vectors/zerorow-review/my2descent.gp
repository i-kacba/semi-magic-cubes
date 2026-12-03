\\ Referee check 2b: an independently written 2-descent over the cubic field N, on the model
\\   C : Y^2 = X^3 - 432   (the authors use the isogenous Y^2 = X^3 + 16),
\\ with squareclasses read off from ideallog in (O/q^m)^* (the authors use nfislocalpower),
\\ and everything reduced to linear algebra over F_2.
\\ Output per field: dimension of a group containing the 2-Selmer group of C/N.  Since C(N)[2]=0 this
\\ bounds rank C(N).  mode 1 additionally checks that a supplied point of C(N) passes every local test.
default(parisizemax,"2G");

\\ local squareclass coordinates at the prime q of the number field F
mkloc(F,q)={ my(e=q.e,p=q.p,pi=if(e==1,p,nfbasistoalg(F,q.gen[2])),m=if(p==2,2*e+1,1),bid,neven);
  if(nfeltval(F,pi,q)!=1,error("uniformizer"));
  bid=idealstar(F,idealpow(F,q,m),2);
  neven=sum(i=1,#bid.cyc,bid.cyc[i]%2==0);
  if(neven!=if(p==2,e*q.f+1,1),error("unit squareclass rank ",[p,e,q.f,bid.cyc]));
  [q,pi,bid] };
loccoord(F,L,a)={ my(q=L[1],v=nfeltval(F,a,q),u=nfeltdiv(F,a,nfeltpow(F,L[2],v)),lg=ideallog(F,u,L[3]),cyc=L[3].cyc);
  concat([v%2],vector(#cyc,i,if(cyc[i]%2==0,lg[i]%2,0))) };
islocsq(F,L,a)=!vecmax(loccoord(F,L,a));
rk2(M)=matrank(Mod(1,2)*M);

sel2(row,pt=0)={
  my(d=row[1],g=polredabs(row[3]),K=nfinit(g),eq=rnfequation(K,x^3-2,1),red=polredbest(eq[1],1),A=bnfinit(red[1],1));
  if(bnfcertify(A)!=1,error("certify"));
  my(al=red[2],yA=subst(lift(eq[2]),x,al),c2=al-eq[3]*yA,th=6*c2);
  if(c2^3!=2 || subst(g,y,yA)!=0,error("embedding"));
  my(up=(a->subst(lift(Mod(a,g)),y,yA)));
  \\ S-units and the candidate space A(S,2), S = primes over 2,3
  my(rat=[2,3]);
  for(i=1,#A.gen,rat=concat(rat,factor(idealnorm(A,A.gen[i]))[,1]~));
  rat=Set(rat);
  my(prs=concat(apply(p->idealprimedec(A,p),rat)),extra=select(q->q.p>3,prs));
  my(su=bnfsunit(A,prs),gens=concat([apply(z->nfbasistoalg(A,z),su[1]),apply(z->nfbasistoalg(A,z),A.fu),[nfbasistoalg(A,A.tu[2])]]));
  if(su[5].no!=1,error("S-class group"));
  my(V=matrix(#extra,#gens,i,j,nfeltval(A,gens[j],extra[i])),ker=if(#extra,matker(Mod(1,2)*V),matid(#gens)*Mod(1,2)));
  my(r=matsize(ker)[2],cand=vector(r,j,prod(i=1,#gens,gens[i]^lift(ker[i,j]))));
  my(rows=List(),info=List(),ptok=1);
  \\ local conditions above 2 and 3
  forprime(p=2,3,
    my(pv=idealprimedec(K,p),pw=idealprimedec(A,p));
    for(i=1,#pv,
      my(v=pv[i],Lv=mkloc(K,v),u=up(nfbasistoalg(K,v.gen[2])),over=select(q->nfeltval(A,u,q)>0,pw),Lq=apply(q->mkloc(A,q),over));
      my(target=#over-1+if(p==2,v.e*v.f,0),nV=vecsum(apply(L->1+#L[3].cyc,Lq)),W=matrix(nV,0),t=0,X,a);
      my(img=(a->concat(apply(L->loccoord(A,L,a),Lq))~));
      while(rk2(W)<target && t<4000,t++;
        X=if(t<=40,t-20,nfbasistoalg(K,vector(3,j,random(41)-20)~));
        if(t>40 && t%3==1,X=X/p^(2*((t%4)+1)));
        if(t>40 && t%3==2,X=X*p^((t%4)+1));
        if(t>40 && t%7==0,X=X^2/p^(2*((t%5)+1)));
        if(X^3-432!=0 && islocsq(K,Lv,X^3-432),a=up(X)-th;if(a!=0,my(W2=matconcat([W,img(a)]));if(rk2(W2)>rk2(W),W=W2))));
      if(rk2(W)!=target,error("local image not filled ",[d,p,rk2(W),target]));
      my(Q=if(matsize(W)[2]==0,matid(nV)*Mod(1,2),matker(Mod(1,2)*W~)~));  \\ kernel of Q = span of W
      if(matsize(Q)[1]!=nV-target,error("quotient rank"));
      my(Lc=matconcat(vector(r,j,img(cand[j]))));
      listput(rows,Q*Lc);listput(info,[p,v.e,v.f,#over,target]);
      if(pt,ptok=ptok && !vecmax(lift(Q*img(up(4*pt[1])-th))));
    ));
  \\ real places: the image is totally positive
  my(sg=matrix(A.r1,r,i,j,nfeltsign(A,cand[j])[i]<0));
  if(pt,ptok=ptok && vecmin(nfeltsign(A,up(4*pt[1])-th))>0);
  \\ norm to N is a square: tested by quadratic characters at good primes of N
  my(ch=List());
  forprime(l=5,400,if(setsearch(rat,l) || A.disc%l==0,next);
    my(dl=idealprimedec(K,l),dA=idealprimedec(A,l));
    for(i=1,#dl,my(u=up(nfbasistoalg(K,dl[i].gen[2])),over=select(q->nfeltval(A,u,q)>0,dA));
      if(#dl==1,over=dA);
      listput(ch,vector(r,j,sum(k=1,#over,my(q=over[k],pr=nfmodprinit(A,q),z=nfmodpr(A,cand[j],pr));z^((l^q.f-1)/2)!=1)%2))));
  my(M=matconcat(concat([Vec(rows),[sg],[Mat(Vec(ch)~)]])~),sel=matker(Mod(1,2)*M));
  print(d,"|",row[2],"|",g,"|cand=",r,"|local=",Vec(info),"|chars=",#ch,"|selmer_bound=",matsize(sel)[2],if(pt,Str("|point passes local tests=",ptok),""));
};
