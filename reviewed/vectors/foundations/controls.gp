w=Mod(x,x^2+x+1);
P=[0,297-216*w,513+216*w]; Q=[1000,489+168*w,321-168*w];
M=[-10,-2+2*w,2-2*w;4-4*w,-7+w,-8+w;-4+4*w,1-8*w,1-7*w];
cells=Set(vector(9,i,M[(i-1)\3+1,(i-1)%3+1]^3));
if(#cells!=9 || cells!=Set(concat(vector(3,i,vector(3,j,P[i]-Q[j])))),error("Eisenstein cells"));
for(i=1,3,if(sum(j=1,3,M[i,j]^3)!=-1000 || sum(j=1,3,M[j,i]^3)!=-1000,error("Eisenstein sum")));
S=lift(sum(i=1,3,P[i]-Q[i])); B=lift(sum(i=1,2,sum(j=i+1,3,P[i]*P[j]-Q[i]*Q[j]))); C=lift(prod(i=1,3,P[i])-prod(i=1,3,Q[i])); S=polcoef(S,0); B=polcoef(B,0); C=polcoef(C,0); D=B^2-4*S*C;
print("Eisenstein S,B,C,D,d: ",[S,B,C,D,core(D)]);
Lpol=polcompositum(x^2+x+1,x^2-D,1)[1];
w=Lpol[2]; sq=Lpol[3];
P=[0,297-216*w,513+216*w]; Q=[1000,489+168*w,321-168*w];
m=vector(6,i,2*S*concat(P,Q)[i]-B);
lambda=4*S*(m-vector(6,i,sq));
L=nfinit(subst(Lpol[1],x,z));
lambda=vector(6,i,subst(lift(lambda[i]),x,Mod(z,subst(Lpol[1],x,z))));
iscube(a)=#nfroots(L,x^3-a)>0;
same=0; opposite=0; triv=0;
{for(i=1,6,
  triv+=iscube(lambda[i]);
  for(j=i+1,6,
    if(iscube(lambda[i]/lambda[j]),print("same: ",[i,j]);same++);
    if(iscube(lambda[i]*lambda[j]),print("opposite: ",[i,j]);opposite++);
  )
)};
print("Eisenstein counts [trivial,same,opposite] ",[triv,same,opposite]);
if (prod(i=1,3,lambda[i]) != prod(i=4,6,lambda[i]),error("triple product"));
rel=0;
{for(j=0,3^6-1,
  my(v=digits(j,3));
  v=concat(vector(6-#v),v);
  rel+=iscube(prod(i=1,6,lambda[i]^v[i]))
)};
Bnf=bnfinit(quadpoly(core(D)),1);
print("Eisenstein kernel size, Cl quadratic, certificate: ",[rel,Bnf.cyc,bnfcertify(Bnf)]);

b=Mod(x,x^2-2);
X=[18+17*b,18-17*b,-42]; XC=vector(3,i,X[i]^3);
Y=vector(3,i,X[i]*(XC[(i%3)+1]-XC[((i+1)%3)+1]));
M=matrix(3,3,i,j,(X[i]*Y[j])^3);
G=matrix(3,3,i,j,M[((i+2*j+1)%3)+1,((i+j+1)%3)+1]);
P=vector(3,i,G[i,1]); Q=vector(3,j,G[1,1]-G[1,j]);
S=sum(i=1,3,P[i]-Q[i]); B=sum(i=1,2,sum(j=i+1,3,P[i]*P[j]-Q[i]*Q[j])); C=prod(i=1,3,P[i])-prod(i=1,3,Q[i]);
print("Q(sqrt(2)) S,B, C=(first line product)^3: ",lift([S,B,C==prod(j=1,3,G[1,j])]));
