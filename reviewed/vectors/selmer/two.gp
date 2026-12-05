default(nbthreads,1);
default(parisizemax,"160M");
/* Keep all global squareclasses whose valuations are even away from 2 and 3. */
twoinit(M)={
  my(B=bnfinit(M,1),rat=List([2,3]),pr=List(),extra=List());
  if(bnfcertify(B)!=1,error("BNF"));
  for(i=1,#B.gen,my(f=factor(idealnorm(M,B.gen[i])));for(j=1,matsize(f)[1],listput(rat,f[j,1])));
  rat=Set(Vec(rat));
  for(i=1,#rat,my(dec=idealprimedec(M,rat[i]));for(j=1,#dec,listput(pr,dec[j]);if(rat[i]>3,listput(extra,dec[j]))));
  my(U=bnfunits(B,Vec(pr)),gen=apply(f->nfbasistoalg(M,nffactorback(M,f)),U[1]));
  my(V=matrix(#extra,#gen,i,j,nfeltval(M,gen[j],extra[i])),ker=matker(Mod(1,2)*V));
  vector(matsize(ker)[2],j,prod(i=1,#gen,gen[i]^lift(ker[i,j])))
};
/* Filter in a multiplicative F_2-vector space using any subgroup membership oracle. */
twoker(g,test)={
  my(reps=[1],keep=List());
  for(j=1,#g,my(hit=0);for(i=1,#reps,if(test(g[j]/reps[i]),listput(keep,g[j]/reps[i]);hit=1;break));if(!hit,reps=concat(reps,reps*g[j])));
  Vec(keep)
};
twoins(test,loc,a)=vecmax(apply(b->test(a/b),loc));
localsq(K,q,a)={
  my(v=nfeltval(K,a,q));if(v%2,return(0));
  my(t=if(q.e==1,q.p,nfbasistoalg(K,q.gen[2])));if(nfeltval(K,t,q)!=1,error("uniformizer"));
  my(u=a/t^v);if(q.p==2,return(nfislocalpower(K,q,u,2)));
  nfmodpr(K,u,q)^((q.p^q.f-1)/2)==1
};
tworun(row)={
  my(g=polredabs(row[3]),K=nfinit(g),r=rnfinit(K,x^3-2),abs=r.polabs,red=polredbest(abs,1),M=nfinit(red[1]),rev=modreverse(red[2]));
  my(base=subst(lift(rnfeltup(r,Mod(y,g))),x,red[2]),theta=subst(lift(rnfeltreltoabs(r,Mod(x,r.pol))),x,red[2]));
  if(theta^3!=2 || subst(g,y,base),error("embeddings"));
  my(c=twoinit(M),raw=#c,res=List(),cert=List());
  my(normsq=a->issquareornf(K,rnfeltnorm(r,rnfeltabstorel(r,subst(lift(a),x,rev)))));
  c=twoker(c,normsq);listput(res,#c);
  if(K.r1,c=twoker(c,a->vecmin(nfeltsign(M,a))>0));listput(res,#c);
  forprime(p=2,3,
    my(pv=idealprimedec(K,p),pw=idealprimedec(M,p));
    for(i=1,#pv,
      my(v=pv[i],u=up(alg(K,v.gen[2]),base),over=select(q->nfeltval(M,u,q)>0,pw),loc=[1],t=0);
      my(size=2^(#over-1+if(p==2,v.e*v.f,0)),issq=a->vecmin(apply(q->localsq(M,q,a),over)));
      while(#loc<size && t<6000,t++;
        my(xx=if(t<=25,t-14,alg(K,vector(3,j,random(55)-27)~)),a);
        if(t>25 && t%3==1,xx/=p^((t%4)+1));
        if(t>25 && t%3==2,xx*=p^((t%4)+1));
        if(xx^3+16 && localsq(K,v,xx^3+16),a=up(xx,base)+2*theta;if(!twoins(issq,loc,a),loc=concat(loc,loc*a)))
      );
      if(#loc!=size,error("2-descent local size",[row[1],p,v, #loc,size]));
      c=twoker(c,a->twoins(issq,loc,a));listput(cert,[p,v.e,v.f,#over,#loc,#c]);
    );
  );
  print("two|",g,"|",M.pol,"|",lift(base),"|",lift(theta),"|",apply(lift,c),"|",Vec(cert));
};
issquareornf(K,a)=if(type(a)=="t_INT"||type(a)=="t_FRAC",if(issquare(a),return(1)));#nfroots(K,x^2-a)>0;
