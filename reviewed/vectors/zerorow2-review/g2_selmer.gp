\\ Referee check 5b: an independent upper bound for dim J(Q)/2J(Q) on y^2 = x^6 - 2L x^3 + D.
\\ Same mathematical frame as the authors (x-T map into K^*/(K^*2 Q^*)), different code:
\\  * local squareclass coordinates are Hilbert symbols (z,b)_P against a fixed list of test elements b,
\\    instead of ideallog in (O/P^k)^*;  a non-injective coordinate map can only ENLARGE the bound;
\\  * squares at quadratic points are tested with nfislocalpower in the quadratic field;
\\  * the local image is accepted only when the sampled classes reach the theoretical dimension
\\        k = #{P|p} - 1 - [some local degree odd] + 2[p=2]   modulo Q_p^* .
default(parisizemax,"3G");default(nbthreads,1);
F2rank(M)=matrank(Mod(1,2)*M);
selmer(d,L,D,a)={
  my(f=x^6-2*L*x^3+D,rb=polredbest(f,1),K=nfinit(rb[1]),th=lift(rb[2]),bnf=bnfinit(K,1));
  if(bnfcertify(bnf)!=1,error("certify"));
  my(S=Vec(factor(2*abs(poldisc(f)))[,1]),big=S);
  for(i=1,#bnf.gen,big=setunion(big,Vec(factor(idealnorm(K,bnf.gen[i]))[,1])));
  my(prS=concat(apply(p->idealprimedec(K,p),S)),xs=setminus(big,S),prX=if(#xs,concat(apply(p->idealprimedec(K,p),xs)),[]));
  my(pr=concat(prS,prX),U=bnfunits(bnf,pr),gen=apply(h->nfbasistoalg(K,nffactorback(K,h)),U[1]),m=#gen);
  \\ exponent vectors (mod 2) with even valuation at the extra primes
  my(V=if(#prX,matker(Mod(1,2)*matrix(#prX,m,i,j,nfeltval(K,gen[j],prX[i]))),matid(m)*Mod(1,2)));
  \\ square norm: sign and valuations at all primes of "big"
  my(nm=apply(z->nfeltnorm(K,z),gen),NM=matrix(#big+1,m,i,j,if(i==1,nm[j]<0,valuation(nm[j],big[i-1])))*Mod(1,2));
  my(V2=V*matker(NM*V));
  \\ rational scalars -1 and the primes of S, as exponent vectors
  my(rat=concat([-1],S),RS=matconcat(apply(r->Mod(1,2)*bnfisunit(bnf,r,U),rat)));
  if(F2rank(matconcat([V2,RS]))!=F2rank(V2),error("scalars not inside the candidate space"));
  my(dimglob=F2rank(V2)-F2rank(RS));
  \\ ---- local conditions
  my(elt=(v->prod(i=1,m,gen[i]^lift(v[i]))),cand=vector(matsize(V2)[2],j,elt(V2[,j])),cond=matrix(0,#cand),rows=List(),info=List());
  foreach(S,p,
    my(dec=idealprimedec(K,p),k=#dec-1-vecmax(apply(P->(P.e*P.f)%2,dec))+2*(p==2));
    \\ test elements: uniformisers, units, small integers of K
    my(tests=List());foreach(dec,P,listput(tests,nfbasistoalg(K,P.gen[2])));
    foreach(concat([-1,2,3,5,p],vector(14,i,x^(i%6)+(i\6)+1+i*x^((i+2)%6))),b,listput(tests,Mod(b,K.pol)));
    foreach(bnf.fu,u,listput(tests,u));
    my(chi=(z->my(o=List());foreach(dec,P,foreach(tests,b,listput(o,nfhilbert(K,z,b,P)==-1)));Mod(Col(o),2)));
    my(sc=if(p==2,[-1,2,5],[p,lift(znprimroot(p))]),W=matconcat(apply(r->chi(Mod(r,K.pol)),sc)),base=F2rank(W),tries=0,npt=0);
    \\ sample local points until the dimension k (modulo scalars) is reached
    while(F2rank(W)<base+k && tries<4000,tries++;
      my(z=0);
      if(tries%2,
        my(b=(random(201)-100)/p^random(3));
        if(b!=0 || 1,my(v=subst(f,x,b));if(v!=0 && issquare(v+O(p^60)),z=b-th)),
        my(b=(random(41)-20)/p^random(2),c=(random(41)-20)/p^random(3),q=y^2+b*y+c,dn=lcm(denominator(b),denominator(c)),qi=y^2+b*dn*y+c*dn^2);
        if(polisirreducible(qi),my(M=nfinit(qi),pp=idealprimedec(M,p));
          \\ a root of q is (root of qi)/dn
          if(#pp==1,my(v=subst(f,x,Mod(y,qi)/dn));if(v!=0 && nfislocalpower(M,pp[1],v,2),z=th^2+b*th+c))));
      if(z!=0,my(W1=matconcat([W,chi(Mod(z,K.pol))]));if(F2rank(W1)>F2rank(W),W=W1;npt++)));
    my(got=F2rank(W)-base);
    listput(info,[p,k,got,base,#tests,tries]);
    if(got!=k,error("local image not reached at ",p,": ",got," of ",k));
    \\ candidates whose local class lies in W: kernel of the map to the quotient by W
    my(C=matconcat(apply(chi,cand)),Wb=matimage(W),r=matsize(Wb)[2],ker=matker(matconcat([Wb,C])));
    listput(rows,[p,C,Wb]));
  \\ intersect all local conditions: coefficient vectors c with C_p*c in span(W_p) for every p
  my(sol=matid(#cand)*Mod(1,2));
  foreach(rows,R,my(C=R[2]*sol,Wb=R[3],ker=matker(matconcat([Wb,C])),r=matsize(Wb)[2]);
    sol=sol*matimage(matrix(matsize(C)[2],matsize(ker)[2],i,j,ker[r+i,j])));
  \\ dimension modulo rational scalars
  my(Vs=V2*sol,dimsel=F2rank(matconcat([Vs,RS]))-F2rank(RS));
  \\ the class of a - theta
  my(pt=Mod(1,2)*bnfisunit(bnf,a-th,U),inside=(#pt>0 && F2rank(matconcat([Vs,RS,pt]))==F2rank(matconcat([Vs,RS]))),nontriv=(#pt>0 && F2rank(matconcat([RS,pt]))>F2rank(RS)));
  print("selmer|",d,"|class group=",bnf.cyc,"|S=",S,"|extra primes=",setminus(big,S),"|generators=",m,"|dim before local conditions (mod Q^*)=",dimglob,"|local [p,k,reached,scalars,tests,tries]=",Vec(info),"|dim after local conditions=",dimsel,"|class of a-theta is an S-unit class=",#pt>0,"|inside the Selmer space=",inside,"|nontrivial modulo squares and Q^*=",nontriv)};
setrand(5);
selmer(-23,-45,-23,3);
selmer(-107,370,-6848,12);
selmer(96,-272,69984,9);
quit
