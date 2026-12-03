\\ Run in this directory with gp -fq validate.gp < /dev/null.
\\ All factors of |D*a*b*c| are certified. The PARI prime table stays empty.
\\ Height prediction starts from actual elliptic sums and a homogeneous map.
\\ Finite local pairing values are tested as exact rational multiples of log(p).
default(realprecision, 65);
default(parisizemax, 128000000);
nextuv(u,v) = [u*(u-8*v)^3, 64*v*(u+v)^3];
vp(n,p) = if(n==0, 10^9, valuation(n,p));
gx(t,p) = max(0,-vp(t,p))/6;
hr(t) = log(max(abs(numerator(t)),denominator(t)))/6;
xi2(t) = {my(v=vp(t,2)); if(v<=0,1/3,v==1,1/6,0)};
xi3(t) = {if(vp(t,3)!=0,return(0)); my(m=vp(t+1,3)); if(m==0,0,m==1,-1/6,-1/4)};
\\ Exact first eight terms via primitive rational coordinates. Tail is
\\ constant or zero on the invariant valuation classes, checked separately.
xip(t,p) = {
  my(X=0, w=1, u=numerator(t), v=denominator(t));
  for(j=1,8,
    my(B=nextuv(u,v), e=min(vp(B[1],p),vp(B[2],p)));
    w/=4; X+=w*(vp(64,p)-e)/6;
    if(B[2]==0,return(X+w*vp(64,p)/18));
    my(z=B[1]/B[2]);
    if(p==2 && (vp(z,p)<=0 || vp(z,p)>=2),return(X+w*if(vp(z,p)<=0,1/3,0)));
    if(p==3,
      if(vp(z,p)!=0 || vp(z+1,p)==0,return(X));
      if(vp(z+1,p)==1,return(X-w/6)));
    u=numerator(z);v=denominator(z));
  error("finite series needs more terms");
};
xir(t) = {
  my(u=numerator(t),v=denominator(t),S=0.,w=1.);
  for(j=1,108,
    my(B=nextuv(u,v), norm=max(abs(B[1]),abs(B[2])));
    w/=4; S+=w*log(norm/(64*max(abs(u),abs(v))^4))/6;
    u=B[1]/norm;v=B[2]/norm;
    if(j==1,u*=1.;v*=1.));
  S;
};
qcor(t) = {
  my(x2=xip(t,2),x3=xip(t,3));
  if(x2!=xi2(t) || x3!=xi3(t),error("p-adic closed form ",t));
  x2*log(2)+x3*log(3)+xir(t);
};
lt = [2,3,1]; rt=[3,1,2];
counts=Map(); examples=Map(); r2s=List(); r3s=List();
stat(key,record) = {
  my(n=0); if(mapisdefined(counts,key,&n),n++ , n=1); mapput(counts,key,n);
  if(!mapisdefined(examples,key),mapput(examples,key,record));
};
total=0; worst=0.; worstg=0.; maxdep=Map();
update(p,x) = {my(z=0); mapisdefined(maxdep,p,&z);mapput(maxdep,p,max(z,x))};
check(co,tag) = {
  my(A=apply(z->z^3,co),D=2*norml2(A)-vecsum(A)^2);
  my(P=vector(3,i,[4*co[lt[i]]*co[rt[i]],4*(2*A[i]-vecsum(A))]));
  my(E=ellinit([0,0,0,0,16*D]),G=vector(3,i,elladd(E,P[lt[i]],P[rt[i]])));
  my(F=factor(abs(D*prod(i=1,3,co[i]))), allp=Set(concat([2,3],Vec(F[,1]))));
  if(prod(i=1,matsize(F)[1],F[i,1]^F[i,2])!=abs(D*prod(i=1,3,co[i])),error("incomplete factorization"));
  if(!vecmin(apply(isprime,allp)),error("non-prime factor"));
  my(t=apply(z->z[1]^3/(16*D),P), s=apply(z->if(#z==1,error("unexpected O"),z[1]^3/(16*D)),G));
  my(X=apply(qcor,t),Y=apply(qcor,s), h=apply(hr,t)+X, H=vector(3,i,ellheight(E,P[i])/2));
  my(pred=vector(3,i,hr(s[i])+Y[i]-h[lt[i]]-h[rt[i]]));
  my(gram=vector(3,i,ellheight(E,P[lt[i]],P[rt[i]])));
  for(i=1,3,
    my(a=co[lt[i]],b=co[rt[i]],c=co[i],N=(a^2+a*b+b^2)^2-c^3*(a+b));
    if(G[i][1]!=4*N/c^2,error("chord formula ",co));
    if(t[i]==-1 || s[i]==-1,stat("finite 2-torsion",[co,i,t[i],s[i]])));
  my(lead=vector(3), V, ev, x, f, finite=vector(3));
  for(j=1,#allp,
    my(p=allp[j]); V=vp(D,p); f=vp(4,p); ev=apply(z->gx(z,p),t); x=apply(z->z-vecmin(ev),ev);
    if(sum(i=1,3,x[i]==0)<2,error("finite tropical"));
    if(vecmin(ev)>0 && p>=5,stat("all three poles",[co,p,ev,V]));
    for(i=1,3,
      my(a=co[lt[i]],b=co[rt[i]],c=co[i], g=vp(c,p));
      my(e_mu=gx(s[i],p)-ev[lt[i]]-ev[rt[i]]+(V-6*g)/6, predmu, delta=0);
      if(p==2,
        delta=if(sum(k=1,3,co[k]%2==0)==1,1/3, c%2==0 && sum(k=1,3,co[k]%2==0)==2,-1/3,0);
        my(R=delta+xi2(s[i])-xi2(t[lt[i]])-xi2(t[rt[i]])); listput(r2s,R);
        predmu=2*x[i]+delta; update("2 common",vecmin(ev)); update("2 excess",x[i]);
       ,p==3,
        delta=if(x[i]>0,-1,0);
        my(R=delta+xi3(s[i])-xi3(t[lt[i]])-xi3(t[rt[i]]));listput(r3s,R);
        predmu=2*x[i]+delta;update("3 common",vecmin(ev)); update("3 excess",x[i]);
       ,
        my(type1=(a-b)%p==0);predmu=if(type1,2*x[i],-x[i]);
        if(x[i]>0,
          if((a^3-b^3)%p!=0 || c%p!=0 || a%p==0 || b%p==0,error("excess type"));
          my(key=Str(if(vecmin(ev)==0,"one-pole","unequal three-pole"),if(type1," type 1"," type omega"),if(V%6," p|d"," p does not divide d")));
          stat(key,[co,p,ev,V]);
          if(vecmin(ev)==0 && g>2*x[i],stat("one pole with gamma > 2x",[co,p,ev,V]));
          if(V%6,update("p|d excess",x[i]);update("p|d common",vecmin(ev))));
       );
      if(predmu!=e_mu,error("local mismatch ",[co,p,i,e_mu,predmu,ev]));
      finite[i]+=predmu*log(p);
    ));
  for(i=1,3,
    my(c=co[i], L=log(abs(D))/6);
    my(arch=log(max(1,abs(s[i])))/6-log(max(1,abs(t[lt[i]])))/6-log(max(1,abs(t[rt[i]])))/6+log(abs(c))-L);
    lead[i]=finite[i]+arch+Y[i]-X[lt[i]]-X[rt[i]];
    worst=max(worst,max(abs(H[i]-h[i]),abs(gram[i]-pred[i])));
    worstg=max(worstg,abs(gram[i]-lead[i]));
  );
  stat(Str("sample ",tag),co);total++;
};
{
my(lines=readstr("sample.txt"));
for(i=1,#lines,
  my(parts=strsplit(lines[i]," "));
  check(vector(3,j,eval(parts[j])),parts[4]);
);
if(total!=#lines || total<500 || worst>1e-53 || worstg>1e-53,error("validation did not pass"));
print("lines=",total,"; unique Gram entries=",6*total,"; matrices including symmetry=",9*total);
print("max residual, direct series vs PARI: ",worst);
print("max residual, Theorem B plus arch/corrections vs PARI: ",worstg);
print("R2/log(2) = ",Set(Vec(r2s)),"; R3/log(3) = ",Set(Vec(r3s)));
print("coverage maxima in depth units: ",maxdep);
my(rows=Mat(counts));for(i=1,matsize(rows)[1],print(rows[i,1],": ",rows[i,2],"; example ",mapget(examples,rows[i,1])));
my(E2=ellinit([0,0,0,0,-64]), E3=ellinit([0,0,0,0,16]));
if(abs(qcor(-1))>1e-60 || abs(qcor(0))>1e-60 || ellheight(E2,[4,0]) || ellheight(E3,[0,4]),error("torsion test"));
print("order-two and order-three standalone tests passed");
print("PASS");
}
quit
