default(nbthreads,1);
/* The bounded searches in zerorow/witness.gp, followed by exact verification. */
shortimage(Q)={my(x=4*Q[1],y=8*Q[2]+4);[(x^3+64)/(4*x^2),(y*(x^3-128)/x^3-4)/8]};
checkpoint(E,P)={
 if(#P!=2 || !ellisoncurve(E,P) || ellmul(E,P,18)==[0],error("nontorsion witness"));
 apply(lift,P)
};
cheappoints(row,lines,depth,upper)={
 my(g=polredabs(row[3]),K=nfinit(g),E=ellinit([0,0,1,0,-7],K),P,Q,found=0);
 for(i=1,#lines,
   P=pointfromline(g,lines[i][1],lines[i][2],lines[i][3]);
   if(P,print("point|line ",lines[i],"|",checkpoint(E,P));found++);
   if(found && upper==1,return()));
 P=findpoint(K,depth);
 if(P,print("point|direct box|",checkpoint(E,P));if(upper==1,return()));
 Q=findpoint(K,depth+4,1);
 if(Q,print("point|isogenous box|",checkpoint(E,shortimage(Q)));if(upper==1,return()));
 Q=findfraction(K,1,depth);
 if(Q,print("point|isogenous fraction box|",checkpoint(E,shortimage(Q))));
};
/* Try the same unit-cube shortening as zerorow/exploration/smallunits.gp. */
coverreps(row,va)={
 my(g=polredabs(row[3]),K=nfinit(g),B=bnfinit(K,1),a0=nfbasistoalg(K,va~),out=List());
 for(j=1,2,
   my(u=if(j==1,a0,1/a0),best=oo,bvec);
   forvec(e=vector(#B.fu,i,[-4,4]),
     my(z=nfalgtobasis(K,u*prod(i=1,#e,Mod(B.fu[i],g)^(3*e[i]))),h=denominator(content(z)),m=1,F=factor(h));
     for(i=1,matsize(F)[1],m*=F[i,1]^ceil(F[i,2]/3));z*=m^3;
     if(vecmax(abs(z))<best,best=vecmax(abs(z));bvec=Vec(z)));
   listput(out,bvec));
 Vec(out)
};
