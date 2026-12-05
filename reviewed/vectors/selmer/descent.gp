default(nbthreads,1);
default(parisizemax,"160M");
up(a,root)=subst(lift(a),y,root);
alg(K,a)=nfbasistoalg(K,a);
/* All primes above 3 and above norms of generators of Cl(K) make the S-class group trivial. */
candidates(K,minus,conjroot=0)={
  my(B=bnfinit(K,1),pr=List(),extra=List(),rat=List([3]),a,fac);
  if(bnfcertify(B)!=1,error("BNF certification"));
  for(i=1,#B.gen,fac=factor(idealnorm(K,B.gen[i]));for(j=1,matsize(fac)[1],listput(rat,fac[j,1])));
  rat=Set(Vec(rat));
  for(i=1,#rat,my(dec=idealprimedec(K,rat[i]));for(j=1,#dec,listput(pr,dec[j]);if(!minus || rat[i]!=3,listput(extra,dec[j]))));
  my(U=bnfunits(B,Vec(pr)),gens=apply(f->alg(K,nffactorback(K,f)),U[1]));
  if(B.tu[1]%3,gens=vecextract(gens,vector(#gens-1,i,i)));
  my(m=#gens,V=matrix(#extra,m,i,j,nfeltval(K,gens[j],extra[i])),ker=matker(Mod(1,3)*V));
  my(ind=matrix(m,0),out=List(),ind2,coord);
  for(j=1,matsize(ker)[2],
    a=prod(i=1,m,gens[i]^lift(ker[i,j]));
    if(minus,a/=subst(lift(a),x,conjroot));
    coord=bnfisunit(B,a,U);if(!#coord,error("not S-unit"));
    ind2=matconcat([ind,Mod(1,3)*vecextract(coord,vector(m,i,i))]);
    if(matrank(ind2)>#out,ind=ind2;listput(out,a))
  );
  Vec(out)
};
extendlocal(K,pr,v,a)={
  if(!a,error("zero local representative"));
  for(i=1,#v,if(nfislocalpower(K,pr,a/v[i],3),return(v)));
  concat([v,v*a,v*a^2])
};
insub(K,pr,v,a)={for(i=1,#v,if(nfislocalpower(K,pr,a/v[i],3),return(1)));0};
/* Independent representatives of global candidates belonging to this local subgroup. */
restrictlocal(K,pr,g,loc)={
  my(k=#g,reps=[1],words=[vector(k)],kept=List());
  for(j=1,k,
    my(a=g[j],hit=0);
    for(i=1,#reps,if(insub(K,pr,loc,a/reps[i]),listput(kept,a/reps[i]);hit=1;break));
    if(!hit,reps=concat([reps,reps*a,reps*a^2]))
  );
  Vec(kept)
};
run(row,cover=0)={
  my(d=row[1],id=row[2],g=polredabs(row[3]),K=nfinit(g),rel=rnfequation(K,x^2+x+1,1),red=polredbest(rel[1],1),M=nfinit(red[1]));
  my(base=subst(lift(rel[2]),x,red[2]),w=red[2]-rel[3]*base,auts=nfgaloisconj(M),cr=0);
  if(subst(g,y,base) || w^2+w+1,error("embeddings"));
  for(i=1,#auts,my(t=Mod(auts[i],M.pol));if(subst(lift(base),x,t)==base && subst(lift(w),x,t)==-1-w,cr=t;break));
  if(!cr,error("conjugation"));
  my(plus=candidates(K,0),minus=candidates(M,1,cr),raw=[#plus,#minus],pv=idealprimedec(K,3),pw=idealprimedec(M,3),dims=List(),attempts=0);
  for(i=1,#pv,
    my(v=pv[i],u=up(alg(K,v.gen[2]),base),over=select(p->nfeltval(M,u,p)>0,pw),q=over[1]);
    my(target=v.e*v.f+1+(#over==2),lp=[1],lm=[1],t=0,yy,a,b,z);
    while(#lp*#lm<3^target && t<45000,
      t++; yy=if(t<=22,t-12,alg(K,vector(3,j,random(55)-27)~));
      if(t>22 && t%4==1,yy=4+3*yy);
      if(t>22 && t%4==0,yy/=3^((t%3)+1));
      a=yy*(yy+1);b=yy^2+yy+7;
      if(a && nfislocalpower(K,v,a,3),lp=extendlocal(K,v,lp,yy));
      if(b && nfislocalpower(K,v,b,3),z=up(yy,base)+2+3*w;lm=extendlocal(M,q,lm,z));
    );
    if(#lp*#lm!=3^target,error("local image size d=",d," target=",target," sizes=",[#lp,#lm]," prime=",v));
    plus=restrictlocal(K,v,plus,lp);minus=restrictlocal(M,q,minus,lm);
    listput(dims,[v.e,v.f,#over,#lp,#lm]);attempts+=t;
  );
  if(cover,if(#plus==1,print(d,"|",id,"|",Vec(nfalgtobasis(K,plus[1])),"|",Vec(nfalgtobasis(K,1/plus[1]))));return());
  print("three|",g,"|",M.pol,"|",lift(base),"|",lift(w),"|",apply(lift,plus),"|",apply(lift,minus),"|",Vec(dims));
};
