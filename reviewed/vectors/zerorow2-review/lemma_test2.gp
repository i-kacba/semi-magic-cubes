\\ Test B, stricter bookkeeping: first identify the true zeta (the one for which tuning produces deep
\\ coincidences), then require v = delta + v_p(zeta_true*n2 - n1) for EVERY coincidence of valuation >= 1,
\\ whatever root was used for tuning; n2 is kept prime to p.
testB2(d,k,p,j1,j2,prec=80)={my(S=setup(d,k,p,prec),G=S[1],N=S[2],dl=S[3],tors=[[0],[12,36],[12,-36]]);
  my(z6=polrootspadic(x^6-1,p,prec),rec=List());
  for(r=1,3,for(q=1,6,my(zeta=z6[q],b=random(50)+1,n2=j2+b*N);while(n2%p==0,b++;n2=j2+b*N);
    my(a=lift(Mod(truncate((zeta*n2-j1)/N+O(p^r)),p^r)),n1=j1+a*N,J1=Jof(G,n1,[0],p));
    for(ti=1,3,my(J2=Jof(G,n2,tors[ti],p));for(a1=1,3,for(a2=1,3,my(df=J1[a1]-J2[a2],v=if(df==0,999,valuation(df,p)));
      if(v>=1,listput(rec,[r,q,ti,a1,a2,v,n1,n2])))))));
  my(R=Vec(rec));if(#R==0,print("B2|",d,"|p=",p,"|j1=",j1,"|j2=",j2,"|no coincidence of positive valuation at all (inequivalent residue orbits)");return);
  my(deep=select(h->h[6]>dl,R),qs=Set(apply(h->h[2],deep)));
  my(ok=0,bad=0);for(qq=1,6,my(z=z6[qq],o=0,b=0);for(i=1,#R,my(h=R[i]);if(h[6]==dl+valuation(z*h[8]-h[7],p),o++,b++));if(b==0,ok=qq));
  print("B2|",d,"|p=",p,"|j1=",j1,"|j2=",j2,"|depth=",dl,"|coincidences v>=1: ",#R,"|of them deeper than depth: ",#deep,"|tuning roots producing deep ones: ",qs,"|root # for which ALL coincidences satisfy v=depth+v(zeta*n2-n1): ",ok,"|its order: ",if(ok,znorder(Mod(truncate(z6[ok]),p)),0),"|max valuation seen: ",vecmax(apply(h->h[6],R)))};
setrand(7);
testB2(-23,1,151,1,7);testB2(-23,1,151,1,8);testB2(-23,1,151,10,13);testB2(-23,1,151,10,23);testB2(-23,1,151,1,10);testB2(-23,1,151,1,1);
testB2(96,1,1123,1,10);testB2(96,1,1123,3,8);testB2(96,1,1123,1,3);
testB2(-107,1,2179,1,37);testB2(-107,1,2179,5,41);testB2(-107,1,2179,1,5);
quit
