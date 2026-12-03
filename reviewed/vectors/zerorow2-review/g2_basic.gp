\\ Referee check 5a: basic facts for the three genus-two curves y^2 = f(x) = x^6 - 2L x^3 + D,
\\ the residue disks allowed by the two global x-T classes, and the logarithm digits at 5.
default(parisizemax,"1G");
cases=[[-23,-45,-23,3,56],[-107,370,-6848,12,1304],[96,-272,69984,9,999]];
\\ ---- facts
{for(i=1,#cases,my(c=cases[i],L=c[2],D=c[3],a=c[4],h=c[5],f=x^6-2*L*x^3+D,K=nfinit(f));
  print("facts|",c[1],"|irreducible=",polisirreducible(f),"|point on curve=",h^2==subst(f,x,a),"|L^2-D=",factor(L^2-D),"|disc f=",factor(poldisc(f)),"|field disc=",factor(K.disc),"|Galois group order=",polgalois(f)[1]);
  foreach(Vec(factor(2*abs(poldisc(f)))[,1]),p,my(dec=idealprimedec(K,p),degs=apply(P->P.e*P.f,dec),odd=vecmax(apply(z->z%2,degs)),k=#dec-1-odd+2*(p==2));
    print("   local|p=",p,"|local degrees e*f=",degs,"|[e,f]=",apply(P->[P.e,P.f],dec),"|expected dim of J(Q_p)/2J(Q_p)=",k)))}
\\ ---- disks: class of (j - theta) in prod F_q^*/squares modulo the scalar nonsquare, via Legendre symbols of g_i(j)
cls(f,fac,j,p)={my(u=vector(#fac,i,my(g=fac[i],v=subst(lift(g),x,j)%p);if(v==0,v=subst(deriv(f),x,j)%p;if(v==0,error("multiple root")));kronecker(v,p)==-1));
  my(sc=vector(#fac,i,poldegree(fac[i])%2),u2=(u+sc)%2);vecsort([u,u2])[1]};
disks(c,p)={my(L=c[2],D=c[3],a=c[4],f=x^6-2*L*x^3+D);if(poldisc(f)%p==0,error("bad prime"));
  my(fac=Vec(factormod(f,p)[,1]),C=cls(f,fac,a,p),Z=vector(#fac),S=List(),W=List());
  for(j=0,p-1,my(v=subst(f,x,j)%p);if(kronecker(v,p)>=0,if(v==0,listput(W,j));my(t=cls(f,fac,j,p));if(t==C || t==Z,listput(S,j))));
  print("disks|",c[1],"|p=",p,"|factor degrees mod p=",apply(poldegree,fac),"|class of the known point=",C,"|Weierstrass residues=",Vec(W),"|allowed affine residues=",Vec(S),"|known point residue=",a%p,"|h mod p=",c[5]%p)};
disks(cases[1],5);disks(cases[2],5);disks(cases[3],37);disks(cases[1],7);disks(cases[2],17);disks(cases[3],17);
\\ ---- logarithm of n(P-inf+) modulo p^2, by an exact function over Q:
\\ L(6 inf+) = <1, x^j (y + x^3 - L), j=0..3>; phi vanishing to order 4 at P; div(phi)=4P+R1+R2-6inf+,
\\ so 6(P-inf+) ~ 2P-R1-R2 and log = -(int_P^R1 + int_P^R2).
logdir(c,p)={my(L=c[2],D=c[3],a=c[4],h=c[5],f=x^6-2*L*x^3+D,t='t);
  my(yt=h*sqrt(subst(f,x,a+t)/h^2+O(t^9)),B=concat([1+O(t^9)],vector(4,j,(a+t)^(j-1)*(yt+(a+t)^3-L))));
  my(M=matrix(4,5,r,s,polcoef(B[s],r-1,t)),ker=matker(M));if(matsize(ker)[2]!=1,error("pencil"));
  my(cf=ker[,1],q=sum(j=1,4,cf[j+1]*x^(j-1)),nrm=cf[1]^2+2*cf[1]*q*(x^3-L)+(L^2-D)*q^2);
  if(poldegree(nrm)!=6 || nrm%((x-a)^4)!=0,error("norm"));
  \\ zero is at P and not at its hyperelliptic conjugate
  if(cf[1]+subst(q,x,a)*(h+a^3-L)!=0,error("sign"));
  my(Q2=nrm/(x-a)^4/pollead(nrm),tq=subst(Q2,x,a+t),S=-polcoef(tq,1,t),R=polcoef(tq,0,t));
  my(hp=subst(deriv(f),x,a)/(2*h));
  \\ the two residual zeros reduce to P: S and R divisible by p, and y=-c0/q-x^3+L reduces to h at x=a
  my(v0=-S/h-R*hp/h^2,v1=a*v0+R/h);
  print("log|",c[1],"|p=",p,"|n=6|residual quadratic in t=x-a: ",tq,"|v_p(S)=",valuation(S,p),"|v_p(R)=",valuation(R,p),"|v_p of the two coordinates=",[valuation(v0,p),valuation(v1,p)],"|digits (log/p mod p) in basis (dx/y, x dx/y)=",[lift(Mod(v0/p,p)),lift(Mod(v1/p,p))]);
  my(d0=lift(Mod(v0/p,p)),d1=lift(Mod(v1/p,p)));
  \\ annihilator alpha*w0+beta*w1 with alpha*d0+beta*d1=0: (alpha,beta)=(d1,-d0); zero at x=-alpha/beta = d1/d0
  print("   annihilating differential mod p ~ (",d1,") dx/y + (",(-d0)%p,") x dx/y ; zero at abscissa ",if(d0%p==0,"none finite... beta=0: vanishes at infinity only",lift(Mod(d1,p)/Mod(d0,p))),if(d1%p==0 && d0%p," (i.e. x=0)",""))};
logdir(cases[1],5);logdir(cases[2],5);
quit
