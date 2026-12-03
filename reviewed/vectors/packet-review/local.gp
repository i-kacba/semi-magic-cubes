default(nbthreads,1);
\\ packet from (xa, xb, sigma): (ya+yb)=sigma^3, factorization (ya+yb)(ya+yc)=xa^3
mk(xa,xb,sg)={my(s=sg^3,dd=(xa^3-xb^3)/s,ya=(s+dd)/2,yb=(s-dd)/2,k=ya^2-xa^3,xc=xa*xb/sg^2,yc=xa^3/s-ya);
  if(yb^2-xb^3!=k || yc^2-xc^3!=k || ya*yb+ya*yc+yb*yc!=-k, error("bad packet"));
  [k,[xa,ya],[xb,yb],[xc,yc]]};
depth(Q,p)=if(#Q==1,oo,-valuation(Q[1],p)/2);
test(xa,xb,sg,p,prec)={
  my(K=mk(xa,xb,sg),k=K[1],Pa=K[2],Pb=K[3],Pc=K[4],e=-valuation(Pc[2],p)/3,s=valuation(Pa[1],p),r=Pb[1]/Pa[1],Ep=ellinit([0,k],O(p^prec)),out=[]);
  print("k=",k," p=",p," good=",(6*k)%p!=0," e=",e," s=",s," v(xb)=",valuation(Pb[1],p),
        " v(ya+yb)=",valuation(Pa[2]+Pb[2],p)," (3e+3s=",3*e+3*s,") v(ratio^3-1)=",valuation(r^3-1,p)," v(ratio-1)=",valuation(r-1,p));
  if(p>3 && (6*k)%p,
    my(Z=if(p%3==1,polrootspadic(x^2+x+1,p,prec),[]),roots=concat([1+O(p^prec)],Vec(Z)));
    for(i=1,#roots, my(z=roots[i],Q=elladd(Ep,Pb,[z*Pa[1],Pa[2]]));
      print("   zeta=",lift(z)%p^3," mod p^3: v(xb-zeta*xa)=",valuation(Pb[1]-z*Pa[1],p)," depth(Pb+[zeta]Pa)=",depth(Q,p))));
};
test(1,18,7,7,30);      \\ split p=7, nontrivial root, s=0
test(7,126,49,7,30);    \\ split p=7, nontrivial root, s=1 (reduction (0,y))
test(1,10,3,3,30);      \\ p=3: v(ratio-1) should be >= 3e-1
{ \\ search an inert example (p=5, zeta=1) with integral k prime to 30
  for(xa=1,40,for(t=1,40, my(xb=xa+125*t,K=mk(xa,xb,5)); if(denominator(K[1])==1 && K[1]%5 && K[1]%3, test(xa,xb,5,5,30); break(2))));
  for(xa=1,40,for(t=1,40, my(xb=xa+8*t,K=mk(xa,xb,2)); if(denominator(K[1])==1 && denominator(K[2])==1 && denominator(K[3])==1, test(xa,xb,2,2,30); break(2))));
}
\\ valuation law v_p(B_n)=v_p(B_r)+v_p(n/r), r = first index; also p|B_n iff r|n
vl(k,G,ps,Nmax)={my(E=ellinit([0,k]),B=vector(Nmax,n,denominator(ellmul(E,G,n)[1])),bad=0);
  foreach(ps,p, my(r=0); for(n=1,Nmax,if(B[n]%p==0,r=n;break)); if(!r,next);
    for(n=1,Nmax, my(pred=if(n%r,0,valuation(B[r],p)+valuation(n/r,p))/1); if(valuation(B[n],p)/2!=pred/1 && !(n%r==0 && valuation(B[n],p)/2==pred), bad++; print("  law fails k=",k," p=",p," n=",n," r=",r)));
    print("  k=",k," p=",p," r=",r," v(B_r)=",valuation(B[r],p)/2));
  bad};
\\ note B[n] here is denominator of x = B_n^2, so v_p(B_n)=valuation/2
vl2(k,G,ps,Nmax)={my(E=ellinit([0,k]),bad=0);
  foreach(ps,p, my(r=0,vr,v); for(n=1,Nmax,if(denominator(ellmul(E,G,n)[1])%p==0,r=n;break)); if(!r,next);
    vr=valuation(denominator(ellmul(E,G,r)[1]),p)/2;
    for(n=1,Nmax, v=valuation(denominator(ellmul(E,G,n)[1]),p)/2;
      if(v!=if(n%r,0,vr+valuation(n/r,p)), bad++; print("  law fails k=",k," p=",p," n=",n)));
    print("  k=",k," p=",p," r=",r," v_p(B_r)=",vr));
  print(" failures: ",bad)};
vl2(48,[1,7],[2,3,5,7,11,13],72);
vl2(-1792,[16,48],[2,3,7,5],72);
vl2(80,[4,12],[2,3,5,7],72);
vl2(784,[-7,21],[2,3,7,5],60);
\\ counterexample d=3, p=11
{my(E=ellinit([0,48],11),g=[1,7]); print("d=3 p=11: ord=",ellorder(E,g)," 4G=",lift(ellmul(E,g,4))," 6G=",lift(ellmul(E,g,6)));
 my(E2=ellinit([0,48]),B=vector(12,n,denominator(ellmul(E2,[1,7],n)[1])%11==0)); print(" 11 | B_n for n<=12: ",B);}
quit
