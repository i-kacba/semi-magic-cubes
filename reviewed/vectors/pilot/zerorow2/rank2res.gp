reduceGP(G,g,p,rs,t,L,T)={
 my(E=ellinit([0,0,1,0,-7],nfinit(g)),W=apply(z->Mod(z,g),G));
 for(i=0,2,my(B=apply(lift,W));if(denominator(content(concat(Vec(B[1]),Vec(B[2]))))%p,return(apply(s->ellsub(L,[4*subst(B[1],y,s),8*subst(B[2],y,s)+4],ellmul(L,T,i)),rs)));W=elladd(E,W,[3,4]));error("no common chart")
};
res2(d,g,U,V,p)={
 my(f=factor(g*Mod(1,p)),deg=if(matsize(f)[1]==2,2,1));
 if(poldisc(g)%p==0 || matsize(f)[1]==1,return());
 my(t=ffgen(ffinit(p,deg,'b),'c),rs=Vec(polrootsff(t^0*subst(g,y,x))),L=ellinit([0,-432],t),m=ellgroup(L)[1],T=[12*t^0,36*t^0]);
 if(m>90 || vecmax(factor(m)[,1])>7,return());
 my(conv=W->reduceGP(W,g,p,rs,t,L,T),A=conv(U),B=conv(V),O=vector(3,i,[0]),R=O,S=List(),tracev=W->elladd(L,elladd(L,W[1],W[2]),W[3]));
 for(i=0,m-1,my(P=R);for(j=0,m-1,if(tracev(P)==[0]&&allowd(P,d,p,1),listput(S,[i,j]));P=vector(3,k,elladd(L,P[k],B[k])));R=vector(3,k,elladd(L,R[k],A[k])));
 my(tr=apply(W->if(tracev(W)==[0],0,if(tracev(W)==T,1,-1)),[A,B]));
 my(modulus=if(m%7==0,7,m),out=Set(apply(v->lift(Mod(1,modulus)*v),Vec(S))));
 print(d,"|",p,"|",m,"|",tr,"|",#S,"|",Set(apply(v->lift(Mod(1,3)*v),Vec(S))),"|",modulus,"|",if(#out==modulus^2,"all",if(m==9,setminus(Set(concat(vector(9,i,vector(9,j,[i-1,j-1])))),out),out)));
};
