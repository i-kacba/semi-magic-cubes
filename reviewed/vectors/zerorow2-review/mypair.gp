\\ Referee check 3: an independently written two-line (shared zero mark) sieve.
\\ Differences from the authors' pair.gp:
\\  * everything is computed from three p-adic lifts of the witness (polrootspadic), with exact group
\\    arithmetic in E(Q_p); no logarithm digits, no velocity formula, no derivative formula;
\\  * the "unit directional derivative" flag is replaced by a finite difference:
\\        v_p( J_arm((j+N)G+tau) - J_arm(jG+tau) ) == delta ,
\\    N = order of the reduced witness tuple in C(F_p)^3, delta = min_i v_p(z([N]G_i)); by the Taylor
\\    expansion f(t)=sum a_k t^k with k!a_k integral this holds iff a_1 is a unit;
\\  * all residues j mod e and all three diagonal torsion shifts tau are enumerated (3e tuples), not
\\    only j<=e/2 with tau=0;
\\  * equivalence of two marked reductions is tested directly over the 18 arm-respecting monomial maps
\\    instead of through a canonical form.
\\ Model: E: Y^2 = X^3-432, Fermat (36-Y : 36+Y : -6X), T = <(12,36)>.
default(parisizemax,"1G");
EQ=ellinit([0,-432]);
fv(P)=if(#P==1,[1,-1,0],[36-P[2],36+P[2],-6*P[1]]);
cr(a,b)=[a[2]*b[3]-a[3]*b[2],a[3]*b[1]-a[1]*b[3],a[1]*b[2]-a[2]*b[1]];
Dl(l)={my(A=l[1]^3,B=l[2]^3,C=l[3]^3);A^2+B^2+C^2-2*A*B-2*A*C-2*B*C};
redpt(P,p)=if(#P==1 || valuation(P[1],p)<0,[0],[Mod(truncate(P[1]),p),Mod(truncate(P[2]),p)]);
\\ projective normalisation of a vector over F_p: first nonzero entry 1
pn(v)={my(i=1);while(v[i]==0,i++);v/v[i]};
\\ p-adic line data of a trace-zero tuple R (three p-adic points): [reduced line, reduced D, J-values]
linedata(R,p)={
  my(F=apply(fv,R));
  \\ make each coordinate vector p-primitive
  F=apply(v->my(m=vecmin(apply(z->if(z==0,10^6,valuation(z,p)),v)));v/p^m,F);
  my(l=cr(F[1],F[2]),m=vecmin(apply(z->if(z==0,10^6,valuation(z,p)),l)));l=l/p^m;
  my(chk=l[1]*F[3][1]+l[2]*F[3][2]+l[3]*F[3][3]);
  if(chk!=0 && valuation(chk,p)<8,error("third point not on the line: ",valuation(chk,p)));
  my(D=Dl(l),C=apply(z->z^3,l));
  [l,D,vector(3,i,my(a=i%3+1,b=(i+1)%3+1);C[a]*C[b]/D)]
};
mypair(d,g,Gw,p,prec=40)={
  if(p%3!=1 || d%p==0 || poldisc(g)%p==0,error("prime hypotheses"));
  my(rs=polrootspadic(g,p,prec));if(#rs!=3,error("not split"));
  my(G=vector(3,i,[4*subst(Gw[1],y,rs[i]),8*subst(Gw[2],y,rs[i])+4]));
  for(i=1,3,if(valuation(G[i][2]^2-G[i][1]^3+432,p)<prec-8,error("lift")));
  my(Ep=ellinit([0,-432],p),Tp=[Mod(12,p),Mod(36,p)],Gb=apply(P->redpt(P,p),G));
  my(isd=(V->V[1]==V[2] && V[2]==V[3] && (V[1]==[0] || V[1]==Tp || V[1]==ellneg(Ep,Tp))));
  my(N=lcm(apply(P->ellorder(Ep,P),Gb)),e=N);
  if(N%3==0 && isd(apply(P->ellmul(Ep,P,N/3),Gb)),e=N/3);
  my(ex=ellgroup(Ep)[1]);
  if(e!=ex,return(Str("order ",e," is not the exponent ",ex)));
  \\ depth and digits of [N]G
  my(NG=apply(P->ellmul(EQ,P,N),G),zz=apply(P->if(#P==1,0,-P[1]/P[2]),NG),vz=apply(z->if(z==0,10^6,valuation(z,p)),zz),delta=vecmin(vz));
  if(delta<1 || delta>prec\4,error("depth"));
  my(c=vector(3,i,if(vz[i]==delta,Mod(truncate(zz[i]/p^delta),p),Mod(0,p))));
  if(vecsum(c)!=0,error("trace of digits"));
  my(flex=if(#Set(lift(c))<3,1,my(dl=-((c[1]-c[2])*(c[2]-c[3])*(c[3]-c[1]))^2/27);(dl/d)^((p-1)/6)==1));
  my(sixth=Vec(polrootsmod(x^6-1,p)));
  my(tors=[[0],[12,36],[12,-36]],ent=List(),tri=List(),dbl=List(),nreg=0,nadm=0);
  my(mu=polrootsmod(x^2+x+1,p)[1]);
  for(j=0,e-1,
    my(jG=apply(P->ellmul(EQ,P,j),G),jb=apply(P->redpt(P,p),jG));
    if(elladd(Ep,elladd(Ep,jb[1],jb[2]),jb[3])!=[0],next);
    my(nd=#Set(jb));
    if(nd==1,listput(tri,j);next);
    if(nd==2,listput(dbl,j);next);
    nreg++;
    my(jNG=apply(P->ellmul(EQ,P,j+N),G));
    for(ti=1,3,
      my(R=apply(P->elladd(EQ,P,tors[ti]),jG),R2=apply(P->elladd(EQ,P,tors[ti]),jNG));
      my(L=linedata(R,p),L2=linedata(R2,p));
      if(valuation(L[2],p)!=0,error("regular line with D=0"));
      my(lb=apply(z->Mod(truncate(z),p),L[1]),Db=Mod(truncate(L[2]),p));
      if(pn(apply(z->Mod(truncate(z),p),L2[1]))!=pn(lb),error("N-translate left the residue disk"));
      my(k0=polrootsmod(x^6-lift(d/Db),p));
      if(#k0==0,next);
      if(ti==1,nadm++);
      my(Fb=apply(P->pn(fv(P)*Mod(1,p)),apply(P->redpt(P,p),R)),Cb=apply(z->z^3,lb));
      for(arm=1,3,my(a=arm%3+1,b=(arm+1)%3+1,dJ=L2[3][arm]-L[3][arm]);
        my(unit=(dJ!=0 && valuation(dJ,p)==delta));
        if(dJ!=0 && valuation(dJ,p)<delta,error("difference shallower than the step"));
        for(q=1,#k0,my(kk=k0[q],u=kk^2*lb[a]*lb[b],lam=kk^3*(Cb[arm]-Cb[a]-Cb[b]));
          if(#polrootsmod(x^3-3*lift(u)*x-lift(lam),p)>0,
            listput(ent,[lift(u),lift(lam),j,ti,arm,unit,Fb]))))));
  \\ pair analysis under equal keys
  my(E=Vec(ent),keys=Set(apply(v->[v[1],v[2]],E)),surv=List(),allpairs=0,killed=0,nj=(j->min(j,e-j)));
  my(equiv=(A,B)->
     \\ is there a monomial map carrying tuple B (arm B[5]) to tuple A (arm A[5]) ?
     my(ok=0);forperm(3,s,if(s[A[5]]!=B[5],next);for(x1=0,2,for(x2=0,2,
       my(ph=[1,mu^x1,mu^x2],good=1);
       for(i=1,3,my(W=pn(vector(3,r,B[7][i][s[r]]*ph[r])));if(W!=A[7][i],good=0;break));
       if(good,ok=1;break(3)))));ok);
  for(q=1,#keys,my(v=select(z->[z[1],z[2]]==keys[q],E));
    for(a=1,#v,for(b=a,#v,allpairs++;
      if(v[a][6] && v[b][6] && equiv(v[a],v[b]),killed++,listput(surv,vecsort([nj(v[a][3]),nj(v[b][3])]))))));
  \\ the authors' counting convention: j<=e\2, tau=0, distinct [j,arm,unit] per key
  my(raw=0,diag=0,E0=select(z->z[4]==1 && z[3]<=e\2,E));
  for(q=1,#keys,my(v=select(z->[z[1],z[2]]==keys[q],E0),w=Set(apply(z->[z[3],z[5],z[6]],v)));
    for(a=1,#w,for(b=a,#w,raw++;
      my(A=select(z->[z[3],z[5],z[6]]==w[a],v)[1],B=select(z->[z[3],z[5],z[6]]==w[b],v)[1]);
      if(A[6] && B[6] && equiv(A,B),diag++))));
  my(ord=Set(apply(z->nj(z[3]),E)),nonunit=#select(z->!z[6],E));
  [e,N,delta,flex,Set(apply(nj,Vec(tri))),Set(apply(nj,Vec(dbl))),ord,raw,diag,Set(Vec(surv)),#E,nonunit,allpairs,killed,nadm,#Set(apply(z->z[3],E)),nreg]
};
