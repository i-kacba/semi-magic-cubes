/* Triple coincident interpolation nodes above the ternary orbit. */
l=Mod(y,24*y^2+16*y+3);
S=x^2+1+(x+1)^2;
f=x^2+l*S; g=1+l*S; h=(1+x)^2+l*S;
if(f^2+g^2+h^2+f*g+g*h+h*f!=0,error("conic"));
A=[f*g,f*h,g*h]; B=[h^2,g^2,f^2]; sc=1/polcoef(B[1],0,x);B=sc*B;
delta(v)=concat(vector(13,i,polcoef(v[1]-v[2],i-1,x)),vector(13,i,polcoef(v[1]-v[3],i-1,x)));
ci(j)=vector(3,i,if(i==1+(j-1)\5,x^((j-1)%5),0));
L=Mat(vector(15,j,my(v=ci(j));concat(delta(vector(3,i,A[i]^2*v[i])),polcoef(v[1],0,x))~));
rhs=concat(-delta(vector(3,i,A[i]*B[i]^2)),0)~;
cv=matinverseimage(L,rhs);
if(#cv!=15,error("C incompatible"));
C=sum(j=1,15,cv[j]*ci(j)); K0=1/sc^2;
ratio1(j)={my(k=j%3+1,i=k%3+1);(-A[j]*B[j]+K0*(B[k]*C[i]+B[i]*C[k]))/(B[k]*B[i])};
K1=ratio1(1);if(poldegree(K1,x)!=0 || denominator(K1,x)!=1 || #Set(vector(3,j,ratio1(j)))!=1,error("K1 incompatible"));
ratio2(j)={my(k=j%3+1,i=k%3+1);(-A[j]*C[j]+K1*(B[k]*C[i]+B[i]*C[k])-K0*C[k]*C[i])/(B[k]*B[i])};
K2=ratio2(1);if(poldegree(K2,x)!=0 || denominator(K2,x)!=1 || #Set(vector(3,j,ratio2(j)))!=1,error("K2 incompatible"));
print("Exact collapsed centre in Q(sqrt(-2)); K0,K1,K2 ",[K0,K1,K2]);
/* Exact jets in the remaining (T,T^2) basis, as in collapsed_product.py. */
pack(v,n)=concat(vector(#v,j,vector(n,i,polcoef(v[j],i-1,x))));
z=concat([pack(A,5),pack(B,5),pack(C,5),[0,0,K0,K1,K2]]);
unpack(z,base)=vector(3,j,sum(i=0,4,z[base+5*(j-1)+i]*x^i));
fun(z)={
  my(a=unpack(z,1),b=unpack(z,16),c=unpack(z,31),d=3*z[46],e=9*z[47],kk=z[48..50]);
  my(ret=[z[16]-1,z[31]],q1=vector(3),q2=vector(3),R=vector(7));
  R[2]=[1,0];R[3]=[0,1];
  for(n=4,7,my(zp=R[n-1]);R[n]=[-e*zp[2],zp[1]+d*zp[2]]);
  for(j=1,3,
    my(v=a[j],w=b[j],u=c[j],i=j%3+1,k=i%3+1);
    my(S=v+d/3*w+(d^2-2*e)/3*u);
    my(N=v^2+d*v*w+(d^2-2*e)*v*u+e*w^2+d*e*w*u+e^2*u^2+(d^2-4*e)/3*(w+d*u)^2);
    my(H=[(b[i]+d*c[i])*(b[k]+d*c[k]),-(b[i]+d*c[i])*c[k]-(b[k]+d*c[k])*c[i],c[i]*c[k]]);
    my(P=vector(5,n,sum(i=max(1,n-2),min(3,n),kk[i]*H[n+1-i])));
    my(q=[v^2*w,v^2*u+v*w^2,2*v*w*u+w^3/3,v*u^2+w^2*u,w*u^2,u^3/3]);
    ret=concat(ret,pack([N-P[1],-S*w-sum(n=1,4,R[n+1][1]*P[n+1]),-S*u-sum(n=1,4,R[n+1][2]*P[n+1])],9));
    q1[j]=sum(n=1,6,R[n+1][1]*q[n]);
    q2[j]=sum(n=1,6,R[n+1][2]*q[n])
  );
  concat([ret,delta(q1),delta(q2)])
};
if(vecmax(apply(v->v!=0,fun(z))),error("centre fails"));
fixed=[2,3,4,9]; ids=select(i->!setsearch(fixed,i),vector(50,i,i));
/* Total degree at most seven along a line; interpolation is exact. */
interp=matrix(9,9,i,j,(i-1)^(j-1))^-1;
jet(v,n)=sum(i=1,9,interp[n+1,i]*fun(z+(i-1)*v))~;
J=Mat(vector(#ids,i,jet(vector(50,j,j==ids[i]),1)));
print("Jacobian rank/columns ",[matrank(J),#ids]);
ker=matker(J); print("tangent node coordinates ",vecextract(ker,[setsearch(ids,46),setsearch(ids,47)],".."));
iv=setsearch(ids,46); ie=setsearch(ids,47);
if(matsize(ker)[2]!=1 || ker[iv,1]==0 || ker[ie,1]!=0,error("kernel"));
v=ker[,1]/ker[iv,1]; bigv=vector(50,k,if(setsearch(ids,k),v[setsearch(ids,k)],0));
Q=jet(bigv,2); W=vecextract(J,"..",select(i->i!=iv,vector(#ids,i,i)));
print("rank with quadratic ",matrank(concat(W,Q)));
corr=matinverseimage(W,-Q);if(#corr==0 || corr[ie-1]!=1/3,error("quadratic correction"));print("quadratic e0 ",corr[ie-1]);

l3=select(v->valuation(v,3)>=0,polrootspadic(24*y^2+16*y+3,3,60))[1];
ev(w)=subst(lift(w),y,l3);
print("valuations of v and correction ",[vecmin(apply(w->valuation(ev(w),3),Vec(v))),vecmin(apply(w->valuation(ev(w),3),Vec(corr)))]);
Wt=mattranspose(lift(apply(w->ev(w)+O(3^30),W)));
hh=mathnf(concat(Wt,3^30*matid(matsize(Wt)[1])));print("largest 3-adic invariant ",vecmax(apply(w->valuation(w,3),Vec(matsnf(hh)))));
if(vecmin(apply(w->valuation(ev(w),3),Vec(v)))<0 || vecmax(apply(w->valuation(w,3),Vec(matsnf(hh))))!=1,error("lattice bound"));
print("centre mod 81 ",apply(w->lift(ev(w)+O(3^4)),z));
quit
