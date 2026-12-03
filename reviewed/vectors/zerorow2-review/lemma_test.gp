\\ Referee check 4: numerical falsification test of the injectivity lemma of section 2 and of the
\\ "different residue indices" paragraph, with exact arithmetic in E(Q_p) (uses mypair.gp helpers).
\\ Prediction A (same disk):   v_p( J_a((j+mN)G) - J_a(jG) ) = delta + v_p(m)            when dJ is a unit.
\\ Prediction B (automorphic): v_p( J_a(n1 G) - J_a'(n2 G + tau) ) = delta + v_p(zeta*n2 - n1)
\\   for the unique zeta in mu_6(Z_p) and the (tau,a') singled out by the residual equivalence.
setup(d,k,p,prec)={my(r=wit(d,k),g=r[4],rs=polrootspadic(g,p,prec));
  my(G=vector(3,i,[4*subst(r[5],y,rs[i]),8*subst(r[6],y,rs[i])+4]),Ep=ellinit([0,-432],p));
  my(N=lcm(apply(P->ellorder(Ep,redpt(P,p)),G)),zz=apply(P->-P[1]/P[2],apply(P->ellmul(EQ,P,N),G)));
  [G,N,vecmin(apply(z->valuation(z,p),zz)),apply(z->valuation(z,p),zz)]};
Jof(G,n,tau,p)={my(R=apply(P->elladd(EQ,ellmul(EQ,P,n),tau),G));linedata(R,p)[3]};
testA(d,k,p,j,M,prec=60)={my(S=setup(d,k,p,prec),G=S[1],N=S[2],dl=S[3],J0=Jof(G,j,[0],p),bad=vector(3),tot=0,hist=Map());
  for(m=1,M,my(Jm=Jof(G,j+m*N,[0],p));tot++;
    for(a=1,3,my(df=Jm[a]-J0[a],v=if(df==0,-1,valuation(df,p)),w=v-dl-valuation(m,p));
      if(w!=0,bad[a]++);my(key=[a,w]);mapput(hist,key,1+if(mapisdefined(hist,key),mapget(hist,key),0))));
  \\ random pairs m,m'
  my(badp=vector(3),np=0);for(it=1,200,my(m1=random(M)+1,m2=random(M)+1);if(m1==m2,next);np++;
    my(A=Jof(G,j+m1*N,[0],p),B=Jof(G,j+m2*N,[0],p));for(a=1,3,my(df=A[a]-B[a]);if(df==0 || valuation(df,p)!=dl+valuation(m1-m2,p),badp[a]++)));
  print("A|",d,"|p=",p,"|j=",j,"|N=",N,"|depth=",dl,"|depths per embedding=",S[4],"|steps m=1..",M,"|violations per arm=",bad,"|random pairs=",np,"|violations=",badp,"|excess-valuation histogram [arm,excess]=>count: ",Mat(hist)~)};
testB(d,k,p,j1,j2,prec=80)={my(S=setup(d,k,p,prec),G=S[1],N=S[2],dl=S[3],tors=[[0],[12,36],[12,-36]]);
  my(z6=polrootspadic(x^6-1,p,prec),hits=List());
  for(r=1,3,for(q=1,6,my(zeta=z6[q],b=random(50)+1,n2=j2+b*N,a=lift(Mod(truncate((zeta*n2-j1)/N+O(p^r)),p^r)),n1=j1+a*N);
    my(vt=valuation(zeta*n2-n1,p));
    my(J1=Jof(G,n1,[0],p));
    for(ti=1,3,my(J2=Jof(G,n2,tors[ti],p));for(a1=1,3,for(a2=1,3,my(df=J1[a1]-J2[a2],v=if(df==0,999,valuation(df,p)));
      if(v>=1,listput(hits,[r,q,ti,a1,a2,v,dl+vt,v==dl+vt]))))) ));
  my(H=Vec(hits),good=select(h->h[8],H),badd=select(h->!h[8] && h[6]>dl,H));
  print("B|",d,"|p=",p,"|j1=",j1,"|j2=",j2,"|depth=",dl,"|coincidences v>=1: ",#H,"|matching the prediction delta+v(zeta n2-n1) with v>delta: ",#select(h->h[6]>dl,good),"|deeper than delta but NOT as predicted: ",#badd);
  \\ which zeta index and (tau,a1,a2) combos give the tuned coincidences
  print("   tuned hits [r, zeta#, tau#, arm1, arm2, v] : ",apply(h->h[1..6],select(h->h[6]>dl,good)))};
