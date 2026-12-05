ind(d,g,P,Q,ell)={
 my(s=vector(ell+1,i,if(i==ell+1,[1,0],[i-1,1])),seen=vector(#s));
 forprime(p=5,251,if(p%ell && denominator(content(concat(concat(Vec(P[1]),Vec(P[2])),concat(Vec(Q[1]),Vec(Q[2])))))%p && poldisc(g)%p,
   my(rs=polrootsmod(g,p),E=ellinit([0,0,1,0,-7],p),ex=ellgroup(E)[1]);if(ex%ell,next);
   for(j=1,#rs,my(r=rs[j],A=apply(z->subst(z,y,r),P),B=apply(z->subst(z,y,r),Q));
    if(!ellisoncurve(E,A)||!ellisoncurve(E,B),error("witness reduction"));
    for(k=1,#s,if(!seen[k] && ellmul(E,elladd(E,ellmul(E,A,s[k][1]),ellmul(E,B,s[k][2])),ex/ell)!=[0],seen[k]=[p,lift(r),ex])));
   if(vecmin(apply(z->z!=0,seen)),break)));
 print("rank2|",d,"|",ell,"|",seen);
};
