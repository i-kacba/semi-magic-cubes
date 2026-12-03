\\ Referee check 1: recompute each projective direction of the 3-descent image of E_d : y^2 = x^3 + 16 d
\\ from scratch (PARI ellrank generators, no use of the authors' point tables) and the cubic field.
default(parisizemax,"400M");
cert=[[-199,[y^3 - 21*y - 24]],[-188,[y^3 - y^2 - 5*y + 3]],[-182,[y^3 - 27*y - 2]],[-157,[y^3 - 39*y - 56]],[-156,[y^3 - 12*y - 10]],[-139,[y^3 - 15*y - 19]],[-118,[y^3 - 21*y - 30]],[-109,[y^3 - 15*y - 8]],[-107,[y^3 - y^2 - 4*y + 1]],[-104,[y^3 - 9*y - 2]],[-87,[y^3 - 12*y - 13]],[-83,[y^3 - 9*y - 5]],[-59,[y^3 - 9*y - 7]],[-38,[y^3 - 18*y - 16]],[-31,[y^3 - 6*y - 1]],[-29,[y^3 - 15*y - 6]],[-23,[y^3 - 6*y - 3]],[29,[y^3 - y^2 + 2*y + 1]],[33,[y^3 + 6*y - 1]],[60,[y^3 - 3*y - 8]],[68,[y^3 + 6*y - 6,y^3 - y^2 + y - 3,y^3 + 3*y - 8,y^3 - 6*y - 10]],[74,[y^3 - y^2 + 9*y + 3]],[82,[y^3 - y^2 - 12]],[83,[y^3 - y^2 - 6]],[96,[y^3 - 3*y - 10]],[105,[y^3 - 12*y - 19]],[109,[y^3 - y^2 - 2*y - 3]],[117,[y^3 + 9*y - 3,y^3 - 9*y - 15,y^3 + 3*y - 3,y^3 - 9*y - 24]],[137,[y^3 - y^2 + 5*y - 2]],[148,[y^3 + 3*y - 12]],[172,[y^3 - y^2 + y - 9]],[173,[y^3 - y^2 - 4*y + 7]],[181,[y^3 - y^2 + 2*y - 5]],[182,[y^3 - y^2 + 13*y - 9]],[199,[y^3 - y^2 + 13*y + 3]]];
\\ Kummer element of (x0,y0) on Y^2 = X^3 + k is y0 + sqrt(k) in Q(sqrt k); class modulo cubes.
\\ Independent cube test: nfroots over the quadratic field (not the Cardano trace cubic).
kum(Kq,P)=Mod(P[2]+w,Kq.pol);
iscubeK(Kq,a)=#nfroots(Kq,x^3-a)>0;
cubic(a)={my(n,tr=trace(a),nm=norm(a),r);if(!ispower(nm,3,&r),error("norm not a cube"));polredabs(y^3-3*r*y-tr)};
dimspan(Kq,v)={ \\ F_3-dimension of the span of classes in v, with a basis
  my(S=[Mod(1,Kq.pol)],B=[]);
  for(i=1,#v,my(hit=0);for(j=1,#S,if(iscubeK(Kq,v[i]/S[j]),hit=1;break));
    if(!hit,B=concat(B,[v[i]]);S=concat([S,apply(s->s*v[i],S),apply(s->s*v[i]^2,S)])));
  B};
{for(i=1,#cert,my(d=cert[i][1],k=16*d,E=ellinit([0,k]),F=ellinit([0,-27*k]),rE=ellrank(E,2),rF=ellrank(F,2));
  my(Kq=nfinit(w^2-k),Kf=nfinit(w^2+27*k));
  my(bE=dimspan(Kq,apply(P->kum(Kq,P),rE[4])),bF=dimspan(Kf,apply(P->kum(Kf,P),rF[4])));
  my(dirs=if(#bE==1,bE,#bE==2,[bE[1],bE[2],bE[1]*bE[2],bE[1]*bE[2]^2],[]));
  my(pols=Set(apply(cubic,dirs)),want=Set(apply(polredabs,cert[i][2])));
  print(d,"|rankE=",rE[1..2],"|rankF=",rF[1..2],"|aE>=",#bE,"|aF>=",#bF,"|sum=",#bE+#bF,"|fields=",pols,"|match=",pols==want,"|tors=",[elltors(E)[1],elltors(F)[1]]))}
quit
