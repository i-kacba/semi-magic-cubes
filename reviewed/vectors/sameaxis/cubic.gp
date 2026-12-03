\\ Loaded by validate.gp. Full positive grid over Q(cuberoot(543202659)).
cubic_check()={
  my(rad=543202659, P0=[0,1147627,307173627],Q0=[-373248,-4492125,-236029032]);
  my(S=vecsum(P0)-vecsum(Q0),D=-233349566335403570674885634751);
  my(K3=nfinit(x^3-rad),K6data=polcompositum(x^3-rad,x^2+x+1,1)[1],K6=nfinit(K6data[1]));
  my(theta3=Mod(x,x^3-rad),theta6=K6data[2],omega=K6data[3]);
  my(M=matrix(3,3,i,j,P0[i]-Q0[j]),roots=matrix(3,3,i,j,sqrtnint(M[i,j],3)));
  if(M[3,3]!=rad || vecmin(Vec(M[,1]))<=0,error("cubic setup"));
  for(i=1,3,for(j=1,3,if((i!=3 || j!=3) && roots[i,j]^3!=M[i,j],error("cubic roots"))));
  my(U0=vector(9), L=vector(9), scale=vector(9), psD=Vec(factor(abs(D))[,1]));
  for(idx=1,9,
    my(i=(idx-1)\3+1,j=(idx-1)%3+1, b=prod(k=1,3,if(k==j,1,M[i,k])),c=prod(k=1,3,if(k==i,1,M[k,j])));
    L[idx]=b+c-S*M[i,j];
    U0[idx]=prod(k=1,3,if(k==j,1,if(i==3 && k==3,1,roots[i,k])))*prod(k=1,3,if(k==i,1,if(j==3 && k==3,1,roots[k,j])));
    scale[idx]=((i==3 && j!=3) || (j==3 && i!=3));
    if(L[idx]^2-4*U0[idx]^3*rad^scale[idx]!=D,error("cubic curve"));
  );
  if(!vecmin(apply(isprime,psD)),error("factorization of cubic D"));
  my(E=ellinit([0,0,0,0,16*D],K3));
  my(cell=vector(9,i,[4*U0[i]*theta3^scale[i],4*L[i]]));
  my(gram=matrix(9,9), worst=0., worstdiag=0., affected=0., axis=0, nt=0);
  my(C=log(10/3)/3, bound=2*log(2)/9+log(3)/6+2*(C+log(3/2)/3)/3);
  my(vlocal=(t,pr)->if(t==0,10^8,idealval(K6,t,pr)/pr.e));
  my(wt=pr->pr.e*pr.f/6);
  for(i=1,9,
    my(ti=4*U0[i]^3*rad^scale[i]/D);
    gram[i,i]=ellheight(E,cell[i])/6;
    worstdiag=max(worstdiag,abs(gram[i,i]-heightQ(ti)));
    for(j=i+1,9,
      my(u=U0[i]*theta6^scale[i],v=U0[j]*theta6^scale[j],G=(L[i]-L[j])/2);
      my(ar=(i-1)\3==(j-1)\3 || (i-1)%3==(j-1)%3);
      if(!G,error("cubic equal ordinates"));
      my(SS=vector(3,k,my(o=omega^(k-1),N=(u^2+o*u*v+o^2*v^2)^2-(u+o*v)*G^2);4*N^3/(D*G^6)));
      my(ps=Set(concat([2,3],concat(psD,Vec(factor(abs(numerator(G)*denominator(G)))[,1])))));
      my(co=[-2,1,1]/3, fin=0., cor=0., arch=0.);
      for(k=1,#ps,
        my(p=ps[k], places=idealprimedec(K6,p));
        foreach(places,pr,
          my(z=vector(3,h,vlocal(SS[h],pr)), dep=apply(q->max(0,-q)/6,z));
          fin+=wt(pr)*(co*dep~)*log(p);
          if(p==2,cor+=wt(pr)*(co*apply(xi2,z)~)*log(p));
          if(p==3,
            my(val=vector(3,h,xi3(z[h],vlocal(SS[h]+1,pr))));
            cor+=wt(pr)*(co*val~)*log(p);
          );
          if(ar && p>=5,
            my(V=vp(D,p),a=vlocal(u,pr),b=vlocal(v,pr),h=max(0,(V-3*a)/6),g=max(0,(V-3*b)/6));
            my(delta=if(h!=g,0,max(0,vp(G,p)+V/2-3*min(a,b)-3*h)));
            my(ex=if(delta,if(vlocal(u-v,pr)>min(a,b),-2,1)*delta/3,0));
            if(ex!=co*dep~,error("cubic finite axis ",[i,j,p,ex,dep]));
          );
        );
      );
      for(k=1,3,
        my(z=nfeltembed(K6,SS[k]));
        arch+=co[k]*vecsum(apply(logdepth,z))/3;
        cor+=co[k]*vecsum(apply(xc,z))/3;
      );
      if(abs(cor)>bound,error("cubic error bound"));
      gram[i,j]=ellheight(E,cell[i],cell[j])/6;
      gram[j,i]=gram[i,j];
      worst=max(worst,abs(2*gram[i,j]-fin-arch-cor));
      affected=max(affected,abs(cor));
      if(ar,axis++,nt++);
    );
  );
  if(worstdiag>1e-60 || worst>1e-60 || axis!=18 || nt!=18,error("cubic validation",[worstdiag,worst,axis,nt]));
  my(pivots=vector(9,i,matdet(gram[1..i,1..i])/if(i>1,matdet(gram[1..i-1,1..i-1]),1)));
  print("cubic full-grid control: 9 diagonal, ",axis," axis and ",nt," transversal pairs checked");
  print("cubic max residual diagonal: ",worstdiag,"; off-diagonal (2 pairing): ",worst);
  if(vecmin(pivots)<=0,error("cubic Gram pivot"));
  print("cubic max correction: ",affected,"; min leading-minor pivot: ",vecmin(pivots));
  cubic_ok=1;
};
cubic_check();
