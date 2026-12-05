/* Real control lines, with an independent formal-group computation of dJ. */
counts=vector(5);byprime=Map();
control(v,p)={
 my(C=v[5..7],D=(C[1]^3+C[2]^3-C[3]^3)^2-4*C[1]^3*C[2]^3);
 if(D%p==0 || prod(i=1,3,C[i])%p==0,return());
 my(a=Mod(C[1],p),b=Mod(C[2],p),c=Mod(C[3],p),f=c^3*(x^3+1)-(a*x+b)^3);
 if(poldegree(f)!=3,return());
 my(deg=lcm(apply(poldegree,Vec(factor(f)[,1]))),t=ffgen(ffinit(p,deg,'b),'c),rs=polrootsff(t^0*f),E=ellinit([0,-432],t));
 if(#rs!=3,error("regular chart"));
 my(P=vector(3,i,my(r=rs[i],s=-(a*r+b)/c);if(r+1==0,[0],[-12*s/(r+1),-36*(r-1)/(r+1)])));
 my(U=ferm(P[1]),V=ferm(P[2]),L=cross3(U,V),scale=L[1]/a);
 if(L!=C*scale,error("line from points"));
 my(vec=[1,2,-3],dv=cross3(velocity(P[1],vec[1]),V)+cross3(U,velocity(P[2],vec[2])),dc=apply(z->z^3,L),D0=(dc[1]+dc[2]-dc[3])^2-4*dc[1]*dc[2]);
 my(fpt=ellformalpoint(E,12,'w),moving=vector(3,i,ferm(elladd(E,P[i],apply(z->subst(z,'w,vec[i]*'w),fpt)))),cl=cross3(moving[1],moving[2]),cb=apply(z->z^3,cl),DD=(cb[1]+cb[2]-cb[3])^2-4*cb[1]*cb[2]);
 my(m=marks(L,dv,[1/scale],0,p));
 for(k=1,3,my(i=k%3+1,j=(k+1)%3+1,q=cb[i]*cb[j]/DD);
   if(m[k][1]!=C[i]*C[j]*t^0||m[k][2]!=(C[k]^3-C[i]^3-C[j]^3)*t^0,error("signed mark"));
   if(polcoef(q,0,'w)!=dc[i]*dc[j]/D0 || (polcoef(q,1,'w)!=0)!=m[k][4],error("differential control"));
   counts[1]++;counts[2]+=m[k][4]);
 my(mu=polrootsff((x^2+x+1)*t^0)[1],R=apply(Q->my(v=ferm(Q),r=v[2]*mu,s=v[3]*mu^2,z=v[1]);if(r+s==0,[0],[-12*z/(r+s),-36*(r-s)/(r+s)]),P));
 if(orbitkey(P,mu,2)!=orbitkey(R,mu,1),error("phase and cyclic permutation"));counts[3]++;
};
checkpair(v,w,p)={
 my(C=v[5..7],B=w[5..7],D=(C[1]^3+C[2]^3-C[3]^3)^2-4*C[1]^3*C[2]^3);
 my(i=select(j->v[1+j]==w[1+j],[1,2,3])[1],j=i%3+1,k=(i+1)%3+1);
 if(C[j]*C[k]!=B[j]*B[k]||C[i]^3-C[j]^3-C[k]^3!=B[i]^3-B[j]^3-B[k]^3,error("shared pair"));
 if(D%p==0,return());
 my(t=ffgen(ffinit(p,1,'b),'c),mu=polrootsff((x^2+x+1)*t^0)[1],keys=vector(2),u,l);
 for(h=1,2,my(L=if(h==1,C,B)*t^0,h1=if(h==1,mu,-mu^2));L*=h1;
   my(all=marks(L,0*L,polrootsff(x^6-1/h1^6),0,p));keys[h]=Set(apply(v->v[1..2],select(v->v[3]==i,all)));
   u=C[j]*C[k]*t^0;l=(C[i]^3-C[j]^3-C[k]^3)*t^0);
 if(!setsearch(keys[1],[u,l]) || !setsearch(keys[2],[u,l]),error("normalized shared pair"));
 counts[4]++;if(#polrootsff(x^3-3*u*x-l),counts[5]++);
};
forprime(p=7,19,if(p%3==1,for(i=1,#inputs,control(inputs[i],p));forstep(i=1,#inputs,2,checkpair(inputs[i],inputs[i+1],p));print(p,"|",counts);counts=vector(5)));
quit
