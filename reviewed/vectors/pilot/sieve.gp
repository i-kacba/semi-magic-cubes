/* Select primes, then call unmodified refereed reductions. */
smallrow(row,G,p)={
 my(g=polredabs(row[3]));
 if(row[1]%p && poldisc(g)%p,
    if(polisirreducible(Mod(1,p)*g),probe(row,G,p),other(row,G,p)));
};
maxex(row,G,p)={
 my(g=polredabs(row[3]));
 if(row[1]%p==0 || poldisc(g)%p==0 || denominator(content(concat(Vec(G[1]),Vec(G[2]))))%p==0,return(0));
 my(rs=polrootsmod(g,p));if(#rs!=3,return(0));
 my(L=ellinit([0,-432],p),T=[Mod(12,p),Mod(36,p)],ex=ellgroup(L)[1],GG=apply(s->[4*subst(G[1],y,s),8*subst(G[2],y,s)+4],rs));
 if(ord3(L,GG,T)==ex,ex,0)
};
satone(row,G)={
 my(g=polredabs(row[3]),K=nfinit(g),E=ellinit([0,0,1,0,-7],K),W=apply(z->Mod(z,g),G),T=[3,4],R);
 forprime(q=2,7,my(done=0);while(!done,done=1;
   for(t=0,if(q==3,2,0),if(ellisdivisible(E,elladd(E,W,ellmul(E,T,t)),q,&R),W=R;done=0;break))));
 print("point|saturated at 2 3 5 7|",checkpoint(E,W));
};
