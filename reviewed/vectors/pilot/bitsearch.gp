/* Degree-one places and exact reconstruction for the copied bit-box search. */
coverplaces(row,va)={
 my(g=polredabs(row[3]),K=nfinit(g),a=nfbasistoalg(K,va~));
 forprime(p=13,600,if(p%3==1 && poldisc(g)%p,
    my(rs=polrootsmod(g,p));for(i=1,#rs,
      my(r=rs[i],q=subst(lift(a),y,r));if(!q,next);
      my(v=apply(w->lift(subst(w,y,r)),K.zk));print(p," ",v[1]," ",v[2]," ",v[3]," ",lift(q)))));
};
checkcover(row,ab,hits)={
 my(g=polredabs(row[3]),K=nfinit(g),a=nfbasistoalg(K,ab[1]~),b=nfbasistoalg(K,ab[2]~));
 for(i=1,#hits,
   my(X=nfbasistoalg(K,hits[i][1]~),Z=nfbasistoalg(K,hits[i][2]~),u=(a*X^3+Z^3)/b);
   if(!u,next);my(ys=nfroots(K,x^3-u));if(!#ys,next);
   covertrace(row,concat(ab,[hits[i][1],Vec(nfalgtobasis(K,ys[1])),hits[i][2]]));return());
};
