/* Small representatives of 3-isogeny covers, used only for point search. */
default(nbthreads,1);
getcovers(d,A,B)={
 my(K=nfinit(y^2-d),alpha=Mod(A+B*y,K.pol),S=Set(concat([3],Vec(factor(abs(nfeltnorm(K,alpha)))[,1]))),V=List());
 for(b=-14,14,for(a=-155,155,if(!a && !b,next);my(z=Mod(a+b*y,K.pol),N=abs(nfeltnorm(K,z)),m=N);
 for(i=1,#S,while(m%S[i]==0,m/=S[i]));
 if(!ispower(m,3),next);
 my(F=idealfactor(K,z));if(sum(i=1,matsize(F)[1],F[i,2]%3!=0&&!setsearch(S,F[i,1].p)),next);
 listput(V,[abs(a)+sqrt(abs(d))*abs(b),a,b])
 ));
 V=vecsort(Vec(V),1);my(rep=List());for(i=1,#V,my(z=Mod(V[i][2]+V[i][3]*y,K.pol),found=0);for(j=1,#rep,if(nfeltispower(K,z/rep[j],3),found=1;break));if(!found,listput(rep,z)));
 for(i=1,#rep,for(j=i,#rep,my(u=rep[i],v=rep[j]);if(nfeltispower(K,u*v,3),
 print(d," ",A," ",B," ",polcoef(lift(u),0)," ",polcoef(lift(u),1)," ",polcoef(lift(v),0)," ",polcoef(lift(v),1))))); 
};
getcovers(-182,1,2);
getcovers(-157,28,3);
getcovers(-109,4,1);
getcovers(199,-98,18);
quit
