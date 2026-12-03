\\ Referee: descent classes of i*A+j*B computed from the actual points (not from products of representatives).
default(nbthreads,1);
cases=[[68,[[-8,24],[16,72]]],[181,[[12,68],[220/9,3572/27]]],[199,[[249/4,3955/8],[2041/225,211589/3375]]]];
fld=[[68,[y^3+6*y-6,y^3-y^2+y-3,y^3+3*y-8,y^3-6*y-10]],[181,[y^3-y^2+2*y-5]],[199,[y^3-y^2+13*y+3]]];
\\ class of a finite point P: trace cubic T^3-3xT-2y (representative y+sqrt(16d), norm x^3)
tc(P)=T^3-3*P[1]*T-2*P[2];
expdir(d,i,j)=if(d==68,if(i%3==0&&j%3==0,0,if(j%3==0,1,if(i%3==0,2,if((i-j)%3==0,3,4)))),if((i-j)%3==0,0,1));
one(d,A,B,F,i,j)={
  my(E=ellinit([0,16*d]),P=elladd(E,ellmul(E,A,i),ellmul(E,B,j)),f=tc(P),zero=(#nfroots(,f)>0),which=0);
  if(!zero,if(!polisirreducible(f),error("reducible without root"));for(s=1,#F,if(nfisisom(f,subst(F[s],y,T)),which=s)));
  if(which!=expdir(d,i,j),error([d,i,j,zero,which]));
};
{for(c=1,3,
  for(i=-4,4,for(j=-4,4,if(i!=0||j!=0,one(cases[c][1],cases[c][2][1],cases[c][2][2],fld[c][2],i,j))));
  print("d=",cases[c][1],": class of iA+jB, i,j in -4..4, agrees with the table: zero class and cubic field of every nonzero class"));}
quit
