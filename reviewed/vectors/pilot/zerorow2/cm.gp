/* Analytic point search. Every recognized point is checked exactly. */
default(nbthreads,1);
default(parisizemax,"180M");
default(realprecision,115);
EE=ellinit([0,0,1,0,-7]);
an=ellan(EE,15000);
recognize(X,r,g)={
 my(v=lindep([1,r,r^2,X],95));
 if(!v[4] || vecmax(abs(v))>10^22,return([]));
 my(z=-(v[1]+v[2]*y+v[3]*y^2)/v[4]);
 if(abs(subst(z,y,r)-X)>1e-75,return([]));[Mod(z,g)]
};
cmsearch(d,g,shift)={
 my(D=quaddisc(-3*d)*9,Q=quadclassunit(D),ord=Q.cyc,gen=Q.gen,h=Q.no,form0=Qfb(1,D%2,(D%4-D)/4),V=vector(3),ii=select(i->ord[i]%3==0,[1..#ord]));
 if(#ii!=1,error("ambiguous character"));my(idx=ii[1],B0=27*(D%2)+18*shift);
 forvec(w=vector(#ord,i,[0,ord[i]-1]),
   my(F=form0);for(i=1,#ord,F=qfbcomp(F,qfbpow(gen[i],w[i])));
   F=Vec(F);my(a=F[1],b=F[2],c=F[3]);
   if(a%3==0,if(c%3, a=F[3];b=-F[2];c=F[1],a=F[1]+F[2]+F[3];b=F[2]+2*F[3]));
   if(a%3==0 || (b-B0)%2,error("form"));
   my(sh=lift(Mod((B0-b)/2,27)/a));b+=2*a*sh;
   if((b^2-D)%(108*a),error("cyclic chart"));
   my(q=exp(2*Pi*I*(-b+sqrt(D+0.*I))/(54*a)),n=ceil(-270/log(abs(q))),z=0);
   if(n>#an,error("Fourier budget"));
   forstep(i=n,1,-1,z=(z+an[i]/i)*q);
   V[w[idx]%3+1]+=z;
 );
 my(r=polrootsreal(g)[1],K=nfinit(g),EK=ellinit([0,0,1,0,-7],K));
 my(om=EE.omega[1],best=10^80,hit=[]);
 for(i=1,3,for(q=1,45,for(j=0,q-1,
   my(t=(2*real(V[i])+j*om)/q,P=ellztopoint(EE,t));
   if(#P!=2 || abs(real(P[1]))>10^22,next);
   my(X=recognize(real(P[1]),r,g));
   if(#X,my(R=nfroots(K,x^2+x+7-X[1]^3));if(#R,my(G=[X[1],R[1]]);if(ellisoncurve(EK,G)&&ellmul(EK,G,18)!=[0],my(sz=vecmax(abs(Vec(lift(G[1])*denominator(content(lift(G[1]))))))*denominator(content(lift(G[1]))));if(sz<best,best=sz;hit=[[i,q,j],apply(lift,G)] ))));
 )));if(#hit,print("cm|",d,"|",shift,"|",hit[1],"|",hit[2]);return(1));print("miss|",d,"|",shift,"|",apply(z->precision(real(z),9),V));0
};
for(i=0,2,if(cmsearch(173,y^3-y^2-4*y+7,i),break));
for(i=0,2,if(cmsearch(182,y^3-y^2+13*y-9,i),break));
quit
