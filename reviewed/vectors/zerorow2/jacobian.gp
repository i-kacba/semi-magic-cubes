/* Even-degree x-T descent for the three squarefree, irreducible monic sextics. */
default(nbthreads,1);
default(parisizemax,"320M");
redcol(B,v)={
 my(C=matconcat([B,v]));
 if(matrank(C)==matsize(B)[2],B,C)
};
coords(K,localdata,a)={
 my(out=List());
 for(i=1,#localdata,my(pr=localdata[i][1],star=localdata[i][2],pi=localdata[i][3],v=nfeltval(K,a,pr),t=ideallog(K,a/pi^v,star));
   listput(out,v%2);for(j=1,#t,if(star.cyc[j]%2==0,listput(out,t[j]%2))));
 Mod(Col(out),2)
};
basisprod(gen,mat)=vector(matsize(mat)[2],j,prod(i=1,#gen,gen[i]^lift(mat[i,j])));
subspace(gen,V)=basisprod(gen,matker(Mod(1,2)*V));
locdata(K,p)={
 my(dec=idealprimedec(K,p),out=List());for(i=1,#dec,my(v=dec[i],e=v.e,star=idealstar(K,idealpow(K,v,if(p==2,2*e+1,1)),2));listput(out,[v,star,if(e==1,p,nfbasistoalg(K,v.gen[2]))]));Vec(out)
};
localsquare(a,p)={if(!a,return(0));my(v=valuation(a,p));if(v%2,return(0));if(p==2,Mod(a/2^v,8)==1,kronecker(lift(Mod(a/p^v,p)),p)==1)};
samplepair(f,b,c,p)={
 my(D=b^2-4*c);if(!D || localsquare(D,p),return(0));
 my(u=lift(Mod(f,x^2+b*x+c)),s=polcoef(u,0)-b*polcoef(u,1)/2,t=polcoef(u,1)/2,N=s^2-D*t^2);
 if(!t|| !localsquare(N,p),return(0));
 my(prec=vecmax([valuation(N,p),if(s,valuation(s,p),0),0])+55,root=sqrt(N+O(p^prec)));
 forstep(sign=-1,1,2,my(z=(s+sign*root)/2);
   if(z!=0 && issquare(z),return(1)));
 0
};
localJ(K,theta,f,p,gens,seed)={
 my(L=locdata(K,p),rat=if(p==2,[-1,2,5],[p,lift(znprimroot(p))]),C=a->coords(K,L,a),v=C(1),B=matrix(#v,0));
 for(i=1,#rat,B=redcol(B,C(rat[i])));
 my(base=matsize(B)[2],k=#L-1-vecmax(apply(q->q[1].e*q[1].f%2,L))+2*(p==2),goal=base+k,points=List(),a,b,c,ok);
 for(loop=1,2400,
   if(matsize(B)[2]>=goal,break);
   if(loop<=#seed,a=seed[loop];ok=1,
     if(loop%2==0,
       b=if(loop<=150,loop/2-38,random(1001)-500)/p^random(3);
       ok=localsquare(subst(f,x,b),p);if(ok,a=b-theta),
       b=(random(101)-50)/p^random(2);c=(random(101)-50)/p^random(3);
       ok=samplepair(f,b,c,p);if(ok,a=theta^2+b*theta+c)));
   if(ok,my(B1=redcol(B,C(a)));if(matsize(B1)[2]>matsize(B)[2],listput(points,lift(a));B=B1)));
 my(old=#gens,M=matconcat(concat([B],apply(a->Mat(C(a)),gens))),ker=matker(M),proj=matrix(old,matsize(ker)[2],i,j,ker[matsize(B)[2]+i,j]));
 my(vg=basisprod(gens,matimage(proj)),missing=goal-matsize(B)[2]);if(missing<0,error("local overshoot"));
 print("local|",p,"|",k,"|",k-missing,"|",old,"|",#vg);
 [vg,missing]
};
jac(d,v,a,b,c)={
 my(l=a^3-b^3-c^3,f=x^6-2*l*x^3+d*v^6,rs=polredbest(f,1),K=nfinit(rs[1]),theta=rs[2],bn=bnfinit(K,1),S=Vec(factor(abs(2*poldisc(f)))[,1]),en=S);
 if(!polisirreducible(f)||subst(f,x,theta)!=0,error("field"));
 if(bnfcertify(bn)!=1,error("bnf certificate"));
 for(i=1,#bn.gen,en=setunion(en,Vec(factor(idealnorm(K,bn.gen[i]))[,1])));
 my(pr=List(),ex=List());for(i=1,#en,my(T=idealprimedec(K,en[i]));for(j=1,#T,listput(pr,T[j]);if(!setsearch(S,en[i]),listput(ex,T[j]))));
 my(U=bnfunits(bn,Vec(pr)),gen=apply(h->nfbasistoalg(K,nffactorback(K,h)),U[1]),m=#gen);
 my(ker=matker(Mod(1,2)*matrix(#ex,m,i,j,nfeltval(K,gen[j],ex[i]))),rat=concat([-1],S),B=matrix(m,0),work=List());
 for(i=1,#rat,B=redcol(B,Mod(bnfisunit(bn,rat[i],U),2)));
 for(i=1,matsize(ker)[2],my(B1=redcol(B,ker[,i]));if(matsize(B1)[2]>matsize(B)[2],listput(work,prod(j=1,m,gen[j]^lift(ker[j,i])));B=B1));
 gen=Vec(work);my(norms=apply(z->nfeltnorm(K,z),gen),nr=matrix(#en+1,#gen,i,j,if(i==1,norms[j]<0,valuation(norms[j],en[i-1]))));
 gen=subspace(gen,nr);my(diff=a-theta,miss=0);print("global|",d,"|",S,"|",K.disc,"|",#gen);
 for(i=1,#S,my(z=localJ(K,theta,f,S[i],gen,[diff]));gen=z[1];miss+=z[2]);
 print("upper|",d,"|",#gen,"|",miss,"|",#gen+miss);
 my(quots=0);
 forprime(p=3,47,if(poldisc(f)%p,
   my(L=locdata(K,p),V=coords(K,L,diff),W=coords(K,L,lift(znprimroot(p))));
   if(matrank(Mat([V,W]))>matrank(Mat([W])),print("lower|",d,"|",p,"|nonzero mod two");quots++;break)));
};
setrand(338071);
jac(-23,1,3,2,4);
jac(-107,2,12,3,11);
jac(96,3,9,1,10);
quit
