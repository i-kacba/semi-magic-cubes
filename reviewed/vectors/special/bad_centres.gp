/* Rank and quadratic displacement at exact three-node centres in bad quartic frames. */
delta(v)=concat(vector(13,i,polcoef(v[1]-v[2],i-1,x)),vector(13,i,polcoef(v[1]-v[3],i-1,x)));
unpack(z,base)=vector(3,j,sum(i=0,4,z[base+5*(j-1)+i]*x^i));
fun(z,p)={
  my(a=unpack(z,1),b=unpack(z,16),c=unpack(z,31),d=p*z[46],e=p^2*z[47],unit=if(p==3,1,3));
  my(q1=vector(3),q2=vector(3),R=vector(7));
  R[2]=[1,0];R[3]=[0,1];
  for(i=4,7,my(zp=R[i-1]);R[i]=[-e*zp[2],zp[1]+d*zp[2]]);
  for(j=1,3,
    my(v=a[j],w=b[j],u=c[j],q=[v^2*w,v^2*u+v*w^2,2*v*w*u+w^3/3,v*u^2+w^2*u,w*u^2,u^3/3]);
    q1[j]=unit*sum(n=1,6,R[n+1][1]*q[n]);
    q2[j]=unit*sum(n=1,6,R[n+1][2]*q[n])
  );
  concat([[z[16]-1,z[31]],delta(q1),delta(q2)])
};
interp=matrix(9,9,i,j,(i-1)^(j-1))^-1;
jet(z,v,n,p)=sum(i=1,9,interp[n+1,i]*fun(z+(i-1)*v,p))~;
cert(z,p,fixed)={
  my(ids=select(i->!setsearch(fixed,i),vector(47,i,i)),iv=setsearch(ids,46),ie=setsearch(ids,47));
  if(vecmax(apply(v->v!=0,fun(z,p))),error("centre fails"));
  my(J=Mat(vector(#ids,i,jet(z,vector(47,j,j==ids[i]),1,p))),ker=matker(J));
  print("p=",p," rank ",matrank(J)," of ",#ids," node tangent ",vecextract(ker,[iv,ie],".."));
  if(matsize(ker)[2]!=1 || ker[iv,1]==0 || ker[ie,1]!=0,error("kernel"));
  my(v=ker[,1]/ker[iv,1],bigv=vector(47,k,if(setsearch(ids,k),v[setsearch(ids,k)],0)));
  my(Q=jet(z,bigv,2,p),W=vecextract(J,"..",select(i->i!=iv,vector(#ids,i,i))));
  my(corr=matinverseimage(W,-Q));
  my(Wt=mattranspose(lift(apply(w->w+O(p^30),W))),hh=mathnf(concat(Wt,p^30*matid(matsize(Wt)[1]))));
  if(#corr==0 || corr[ie-1]!=1/3 || vecmin(apply(w->valuation(w,p),Vec(v)))<0,error("jet"));
  if(vecmax(apply(w->valuation(w,p),Vec(matsnf(hh))))!=if(p==2,2,1),error("Smith bound"));
  print("quadratic e0 ",if(#corr,corr[ie-1],"obstructed"),", min tangent valuation ",vecmin(apply(w->valuation(w,p),Vec(v))),", max divisor valuation ",vecmax(apply(w->valuation(w,p),Vec(matsnf(hh)))));
};
makecentre(H)={
  my(g=x,h=1,i=x+1,f=x^2+x+1,a=H*[f*g,f*h,g*h*i],b=[h^2*i^2,g^2*i^2,f^2]);
  my(L=Mat(vector(15,j,my(v=vector(3,k,if(k==1+(j-1)\5,x^((j-1)%5),0)));concat(delta(vector(3,k,a[k]^2*v[k])),polcoef(v[1],0,x))~)));
  my(cv=matinverseimage(L,concat(-delta(vector(3,k,a[k]*b[k]^2)),0)~));
  if(#cv!=15,error("C incompatible"));
  concat([concat(vector(3,j,vector(5,i,polcoef(a[j],i-1,x)))),concat(vector(3,j,vector(5,i,polcoef(b[j],i-1,x)))),Vec(cv),[0,0]])
};
act(z,i,j)={
  my(n=(i-1)%5);
  if(j==1,return(if(n<4,(n+1)*z[i+1],0)));
  if(j==2,return(if(n,(5-n)*z[i-1],0)));
  if(j==3,return(n*z[i]));
  z[i]
};
check(H,p)={
  my(z=makecentre(H),rows=matrix(15,4,i,j,act(z,i,j)),g=Vec(matindexrank(Mod(rows,p))[1]));
  print("centre ",H," ",z," gauges ",g);cert(z,p,g)
};
for(i=1,2,forprime(p=2,3,check(if(i==1,1,x+1),p)));
quit
