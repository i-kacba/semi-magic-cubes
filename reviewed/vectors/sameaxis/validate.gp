\\ Run from this directory. The PARI prime table is untouched.
default(realprecision,72);
default(parisizemax,256000000);
nfW=nfinit(w^2+w+1);
om=Mod(w,w^2+w+1);
vp(x,p)=if(x==0,10^8,valuation(x,p));
vn(x,p)=vp(norm(x),p)/2;
local_t(t,v)=max(0,-v)/6;
logdepth(t)=log(max(1,abs(t)))/6;
xi2(r)=max(0,2-max(0,r))/6;
xi3(r,m)=if(r!=0,0,-min(m,3/2)/6);
vk(t,p)=if(type(t)=="t_POLMOD",vn(t,p),vp(t,p));
xf(t)=xi2(vk(t,2))*log(2)+xi3(vk(t,3),vk(t+1,3))*log(3);
xc(t)={
  my(u=t+0.,v=1.,n=max(abs(u),1),ans=0.);
  u/=n;v/=n;
  for(j=1,117,
    my(A=u*(u-8*v)^3,B=64*v*(u+v)^3);
    n=max(abs(A),abs(B));
    ans+=log(n/64)/(6*4^j);
    u=A/n;v=B/n;
  );
  ans;
};
heightQ(t)=log(max(abs(numerator(t)),denominator(t)))/6+xf(t)+xc(t);
xt(P,D)=P[1]^3/(16*D);
absmax(v)=vecmax(apply(abs,v));
delta_rule(u,v,G,D,p)={
  my(U=vp(u,p),W=vp(v,p),V=vp(D,p),e=max(0,(V-3*U)/6),f=max(0,(V-3*W)/6));
  if(e!=f,return([0,0]));
  my(g=max(0,vp(G,p)+V/2-3*min(U,W)-3*e), typ=0);
  if(g,typ=if(vp(u-v,p)>min(U,W),1,2));
  [g,typ];
};
fin_exact(t0,t1,p)={
  my(h0=max(0,-vp(t0,p))/6, K=idealprimedec(nfW,p));
  (sum(i=1,#K,K[i].e*K[i].f/2*max(0,-idealval(nfW,t1,K[i])/K[i].e)/6)-h0)*2/3;
};
fin_small(t0,t1,p)=2/3*(max(0,-vn(t1,p))-max(0,-vp(t0,p)))/6;
approx_arch(u,v,L,M,D)={
  my(C=abs(D)^(1/3),a=u*4^(1/3)/C,b=v*4^(1/3)/C,Y=L/sqrt(abs(D)),Z=M/sqrt(abs(D)));
  if(a<b,[a,b]=[b,a]);
  if(b>=4,
    if(Y*Z<0,return(0.));
    return(log(sqrt(a+b+sqrt(a*b))/abs(sqrt(a)-sqrt(b))));
  );
  if(a>16,return(0.));
  my(J1=(a*a+a*b+b*b)^2/(Y-Z)^2, Jo=(Y+Z)^2/(a*a+a*b+b*b));
  log(max(1,J1)/max(1,Jo))/2;
};
Lplus=(log(2)+log(11/10)/2)/3;
LC=log(10/3)/3;
U=log(3/2)/3;
lo=-2*log(2)/9-log(3)/6-2*(LC+U)/3;
hi=2*log(2)/9+log(3)/6+2*(Lplus+U)/3;
ct=0; extra=0; lct=0; stats=Map(); validation_ok=0; cubic_ok=0;
max_direct=0.;max_balanced=0.; max_arch=0.; min_err=0.;max_err=0.;
arch_min=0.;arch_max=0.;
count(key)={my(x=0);mapisdefined(stats,key,&x);mapput(stats,key,x+1)};
one(E,D,tag,row)={
  my(u=row[3],L=row[4],v=row[5],M=row[6],F=row[7],G=row[8]*row[9], P=[4*u,4*L],Q=[4*v,4*M]);
  if(!G || L-M!=2*G || L+M!=2*F || u^3-v^3!=F*G,error("grid data ",[tag,row]));
  if(!ellisoncurve(E,P) || !ellisoncurve(E,Q),error("mark off curve"));
  my(R=ellsub(E,P,Q), tP=xt(P,D), tQ=xt(Q,D), t0=xt(R,D));
  my(N(z)=(u^2+z*u*v+z^2*v^2)^2-(u+z*v)*G^2);
  my(t1=4*N(om)^3/(D*G^6), xr=N(1)*4/G^2);
  if(R[1]!=xr || R[1]^3/(16*D)!=4*N(1)^3/(D*G^6),error("rational difference"));
  my(K=ellsub(E,P,[om*Q[1],Q[2]]));
  if(xt(K,D)!=t1,error("CM difference"));
  my(pari=ellheight(E,P,Q), direct=heightQ(tP)+heightQ(tQ)-heightQ(t0));
  max_direct=max(max_direct,abs(direct-pari));
  if(abs(direct-pari)>1e-60,error("direct ",[tag,direct,pari]));
  my(ps=factor(abs(G)),lead=0.);
  if(prod(i=1,matsize(ps)[1],ps[i,1]^ps[i,2])!=abs(G),error("bad factorization"));
  for(i=1,matsize(ps)[1],
    my(p=ps[i,1]);
    if(!isprime(p),error("composite factor"));
    if(p<5,next);
    my(T=delta_rule(u,v,G,D,p), pred=if(T[2]==1,-2/3,1/3)*T[1], vexact=fin_exact(t0,t1,p));
    if(pred!=vexact,error("finite mismatch ",[tag,p,T,pred,vexact,row]));
    if(T[1],
      lct++;
      count(Str("type ",T[2]," p|d=",valuation(D,p)%6!=0," e=",max(0,(valuation(D,p)-3*vp(u,p))/6)>0));
      if(valuation(D,p)==0,count("v(D)=0"));
      if(3*min(vp(u,p),vp(v,p))>valuation(D,p),count("X small"));
    );
    lead+=pred*log(p);
  );
  my(a2=fin_small(t0,t1,2),a3=fin_small(t0,t1,3));
  lead+=a2*log(2)+a3*log(3);
  my(z= subst(lift(t1),w,(-1+sqrt(-3.))/2), aa=2/3*(logdepth(z)-logdepth(t0)));
  my(res=2/3*(xf(t1)-xf(t0)+xc(z)-xc(t0)), balanced=lead+aa+res);
  if(res<lo || res>hi,error("violated residual bounds ",[tag,res,lo,hi]));
  max_balanced=max(max_balanced,abs(balanced-pari));
  min_err=min(min_err,res);max_err=max(max_err,res);
  if(abs(balanced-pari)>1e-60,error("balanced ",[tag,balanced,pari,t0,t1]));
  my(aa0=-2/3*approx_arch(u,v,L,M,D), ae=aa-aa0);
  if(abs(ae)>2*log(33)/3,error("arch bound ",[tag,aa,aa0]));
  arch_min=min(arch_min,ae);arch_max=max(arch_max,ae);
  max_arch=max(max_arch,abs(ae+res));
  if(type(tag)=="t_INT",ct++,extra++);
};
grid(tag,D,rows)={
  my(E=ellinit([0,0,0,0,16*D]));
  foreach(rows,r,one(E,D,tag,r));
};
read("inputs.gp");
{
if(ct!=1596 || extra<8,error("missing pairs ",[ct,extra]));
print("archived grids=399, same-axis pairs=",ct,"; constructed pairs=",extra);
print("max abs discrepancy, rational polarization: ",max_direct);
print("max abs discrepancy, CM balanced: ",max_balanced);
print("correction interval (proved): ",[lo,hi]);
print("correction range (checked, with zero): ",[min_err,max_err]);
print("real approximation discrepancy range (checked, with zero): ",[arch_min,arch_max]);
print("max abs discrepancy for leading real approximation plus correction: ",max_arch);
print("nonzero finite bonus incidences at p>=5=",lct,"; branches ",Mat(stats));
validation_ok=1;
}
read("cubic.gp");
if(validation_ok && cubic_ok,print("PASS"),error("incomplete validation"));
quit
