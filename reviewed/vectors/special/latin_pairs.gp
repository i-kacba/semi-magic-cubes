aa=[0,r,s]; bb=aa+vector(3,i,1); all=concat(aa,bb);
vd=prod(i=1,6,prod(j=i+1,6,all[i]-all[j]));
hh=vector(6,i,vd/prod(j=1,6,if(j==i,1,all[i]-all[j])));
A=vector(3,i,hh[i]*(x-aa[i])^3); B=vector(3,i,-hh[i+3]*(x-bb[i])^3); D=A-B; P=vecsum(A);
if(vecsum(D)!=0 || sum(i=1,3,aa[i]*D[i])!=P,error("interpolation"));
bad=r*s*(r-s)*(r-1)*(r+1)*(s-1)*(s+1)*(r-s-1)*(r-s+1);
strip(f)={my(m=factor(f),g,v=1);for(i=1,matsize(m)[1],g=m[i,1];if(gcd(bad,g)==1 && (poldegree(g,r)>0 || poldegree(g,s)>0),v*=g));v};
/* Use homogeneous cubic resultants. All six directions are distinct. */
cond(j,i)={my(v='v, res=polresultant(D[j],P+v*A[i],x), derivative=polcoef(res,1,v), norm=polcoef(res,0,v),k=6-i-j); if(j==i,strip(derivative-norm),strip((aa[i]-aa[k])*(derivative-norm)-norm))};
eq=vector(3,i,cond(i,i));
rr=polresultant(eq[1],eq[2],r);
for(j=1,3,for(i=1,3,if(j!=1 || i!=1,rr=gcd(rr,polresultant(eq[1],cond(j,i),r)))));
print("s factors: ",factor(rr)[,1]~);
k=Mod('y,'y^2-3)/3;
a0=[-k,0,k]; z=concat(a0,a0+vector(3,i,1)); ht=vector(6,i,1/prod(j=1,6,if(i==j,1,z[i]-z[j])));
ds=vector(3,i,ht[i]*(x-z[i])^3+ht[i+3]*(x-z[i+3])^3);
print("common factor at real AP: ",gcd(ds[1],ds[2])/pollead(gcd(ds[1],ds[2])));
quit
