K=nfinit(polredabs(data[4][3]));bb=nfbasistoalg(K,[523,96,51]~);
forprime(p=13,600,if(p%3==1,my(r=polrootsmod(K.pol,p));for(i=1,#r,my(z=apply(w->lift(subst(w,y,r[i])),K.zk));print(p," ",z[1]," ",z[2]," ",z[3]," ",lift(subst(lift(bb),y,r[i]))))));
quit
