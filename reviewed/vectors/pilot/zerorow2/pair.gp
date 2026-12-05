default(nbthreads,1);
default(parisizemax,"180M");
/* A residue disk contains a one-dimensional p-adic closure in rank one. */
cross3(a,b)=vector(3,i,a[i%3+1]*b[(i+1)%3+1]-a[(i+1)%3+1]*b[i%3+1]);
velocity(P,c)=if(#P==1,[0,0,-6*c],[-3*P[1]^2*c,3*P[1]^2*c,-12*P[2]*c]);
/* List [u,l,arm,derivative is a unit] after all sixth-root normalizations. */
marks(line,vel,scales,withzero,p)={
 my(C=apply(z->z^3,line),D=2*vecsum(apply(z->z^2,C))-vecsum(C)^2,dc=vector(3,i,3*line[i]^2*vel[i]),dd=4*sum(i=1,3,C[i]*dc[i])-2*vecsum(C)*vecsum(dc),S=List());
 for(i=1,3,my(j=i%3+1,k=(i+1)%3+1,unit=(dc[j]*C[k]+C[j]*dc[k])*D!=C[j]*C[k]*dd);
   for(h=1,#scales,my(v=scales[h],u=v^2*line[j]*line[k],l=v^3*(C[i]-C[j]-C[k]));
     if(!withzero || #select(z->z^p==z,polrootsff(x^3-3*u*x-l)),listput(S,[u,l,i,unit]))));
 Vec(S)
};
/* Marked reduction up to a common Fermat automorphism over F_p. */
orbitkey(P,mu,arm)={
 my(U=apply(ferm,P),best=[],m=[mu^0,mu,mu^2]);
 forperm(3,s,if(s[1]!=arm,next);for(j=1,3,for(k=1,3,
   my(phase=[m[1],m[j],m[k]],W=vector(3,i,vector(3,r,U[i][s[r]]*phase[r])));
   W=apply(v->v/select(z->z!=0,v)[1],W);W=apply(v->apply(z->fromdigits(Vec(liftall(z.pol)),mu.p),v),W);if(!#best || lex(W,best)<0,best=W)
 )));best
};
pairrow(row,G,p)={
 my(g=polredabs(row[3]),d=row[1],f=factor(Mod(1,p)*g));
 if(p%3!=1 || d%p==0 || poldisc(g)%p==0 || denominator(content(concat(Vec(G[1]),Vec(G[2]))))%p==0 || matsize(f)[1]==1 || (matsize(f)[1]==2 && p>103),return());
 my(deg=if(matsize(f)[1]==3,1,2),t=ffgen(ffinit(p,deg,'b),'c),rs=Vec(polrootsff(t^0*subst(g,y,x))),L=ellinit([0,-432],t),T=[12*t^0,36*t^0],GG=apply(s->[4*subst(G[1],y,s),8*subst(G[2],y,s)+4],rs));
 my(n=ord3(L,GG,T),ex=if(deg==1,ellgroup(L)[1],lcm(3,lcm(apply(Q->quotord(L,Q,T),ellgroup(L,,1)[3])))));if(n!=ex || n>1600 || (p>1100 && n>800 && gcd(n,65520)<n/2),return());
 my(dig=apply(r->logdigit(G,g,p,t,r,L),rs),e=vecmin(apply(z->z[1],dig)),c=apply(z->if(z[1]==e,z[2],0*t^0),dig));
 if(sum(i=1,3,dig[i][1]==e && !dig[i][2]),return());
 if(vecsum(c),error("log trace"));
 my(flex=if(#Set(c)<3,1,(-(c[1]-c[2])^2*(c[2]-c[3])^2*(c[3]-c[1])^2/(27*d))^((p-1)/6)==1));
 my(P=[[0],[0],[0]],S=List(),wild=List(),poles=List(),indexed=Map(),A=List(),raw=0,diag=0,mu=polrootsff((x^2+x+1)*t^0)[1],orbs=Map());
 for(j=0,n\2,
   if(elladd(L,elladd(L,P[1],P[2]),P[3])==[0],
     if(#Set(P)==1,if(flex,listput(wild,j)),
       if(#Set(P)==2,listput(poles,j),
         my(U=ferm(P[1]),V=ferm(P[2]),l=cross3(U,V),dl=cross3(velocity(P[1],c[1]),V)+cross3(U,velocity(P[2],c[2])),b=apply(z->z^3,l),D=2*vecsum(apply(z->z^2,b))-vecsum(b)^2);
         if(!D,error("separable determinant"));
         my(ix=1);while(!l[ix],ix++);dl=(dl-l*dl[ix]/l[ix])/l[ix];l/=l[ix];b=apply(z->z^3,l);D=2*vecsum(apply(z->z^2,b))-vecsum(b)^2;my(sc=select(z->z^p==z,polrootsff(x^6-d/D)));if(#sc,my(marksj=marks(l,dl,sc,1,p));if(#marksj,listput(S,j);for(arm=1,3,mapput(orbs,[j,arm],orbitkey(P,mu,arm))));
           for(k=1,#marksj,my(v=marksj[k],key=v[1..2],xs=if(mapisdefined(indexed,key),mapget(indexed,key),[]));mapput(indexed,key,concat(xs,[[j,v[3],v[4]]]))));
       )
     )
   );
   P=vector(3,i,elladd(L,P[i],GG[i]))
 );
 my(ordinary=Vec(S),W=Vec(wild),B=Vec(poles),single=Set(concat([ordinary,W,B])),keys=Vec(indexed));
 for(i=1,#keys,my(v=Set(mapget(indexed,keys[i])));for(j=1,#v,for(k=j,#v,my(a=v[j],b=v[k]);raw++;
   if(a[3] && b[3] && mapget(orbs,a[1..2])==mapget(orbs,b[1..2]),diag++;next);
   listput(A,vecsort([a[1],b[1]])))));
 for(i=1,#B,for(j=i,#B,listput(A,[B[i],B[j]])));
 for(i=1,#W,for(j=1,#single,listput(A,vecsort([W[i],single[j]]))));
 print(d,"|",row[2],"|",p,"|",n,"|",W,"|",B,"|",ordinary,"|",raw,"|",diag,"|",Set(Vec(A)));
};
