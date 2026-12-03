/* Leading determinant of the two log vectors, in the unramified local algebra. */
logrank(d,g,A,B,p)={
 my(f=factor(g*Mod(1,p)),deg=if(matsize(f)[1]==2,2,1),t=ffgen(ffinit(p,deg,'b),'c),rs=Vec(polrootsff(t^0*subst(g,y,x))),L=ellinit([0,-432],t),K=nfinit(g),E=ellinit([0,0,1,0,-7],K),vecs=List());
 for(i=1,2,my(G=apply(z->Mod(z,g),[A,B][i]),done=0);for(j=0,2,my(W=apply(lift,G));if(denominator(content(concat(Vec(W[1]),Vec(W[2]))))%p,
   my(a=apply(r->logdigit(W,g,p,t,r,L),rs),v=vecmin(apply(z->z[1],a)),c=apply(z->if(z[1]==v,z[2],t*0),a));if(vecsum(c),error("trace"));listput(vecs,c);done=1;break);G=elladd(E,G,[3,4]));if(!done,error("chart")));
 my(rank=matrank(Mat([Col(vecs[1]),Col(vecs[2])])));print(d,"|",p,"|",rank,"|",Vec(vecs));
};
