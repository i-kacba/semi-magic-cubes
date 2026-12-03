\\ Referee check 4: the three single positive lines of section 6, the two signed lines, the witnesses,
\\ and the algebraic identities behind the fixed-mark curves.
W=readvec("witnesses.gp")[1];
sixfree(D)={my(f=factor(abs(D)),r=sign(D),v=1);for(i=1,matsize(f)[1],r*=f[i,1]^(f[i,2]%6);v*=f[i,1]^(f[i,2]\6));[r,v]};
kummerzero(u,l)=#nfroots(,x^3-3*u*x-l)>0;   \\ class of (l+sqrt(D))/2, norm u^3, is a cube iff the trace cubic has a rational root
line(a,b,c,want)={my(A=a^3,B=b^3,C=c^3,D=(A+B-C)^2-4*A*B,sv=sixfree(D),F=c^3*(x^3+1)-(a*x+b)^3);
  my(cf=[a,b,c],cells=vector(3,i,my(o=[cf[i%3+1],cf[(i+1)%3+1]],u=o[1]*o[2],l=cf[i]^3-o[1]^3-o[2]^3);if(l^2-4*u^3!=D,error("cell"));kummerzero(u,l)));
  print([a,b,c],"|D=",D,"|d=",sv[1],"|v=",sv[2],"|scalene=",#Set(abs(cf))==3,"|irreducible=",polisirreducible(F),"|field=",polredabs(subst(F,x,y)),"|field matches certificate=",polredabs(subst(F,x,y))==want,"|zero cell classes (per coefficient)=",cells)};
line(2,3,4,y^3-6*y-3);
line(3,11,12,y^3-y^2-4*y+1);
line(1,9,10,y^3-3*y-10);
line(1,-8,9,y^3+6*y-1);
line(2,-1,1,y^3-y^2+y-3);
\\ witnesses: on the curve, not rational (hence nontorsion, torsion being Z/3 = rational points)
{my(n=0,ok=1);for(i=1,#data,if(W[i],n++;my(g=polredabs(data[i][3]),E=ellinit([0,0,1,0,-7],nfinit(g)));
   ok=ok && ellisoncurve(E,W[i]) && poldegree(lift(W[i][1]))>0 && ellmul(E,W[i],18)!=[0]));
 print(n," witnesses on C over their fields, irrational and with [18]G != O: ",ok)}
\\ identities of the fixed-mark curves (symbolic)
{my(u='u,l='l,B='B,a='a,b='b,c='c,t='t,s='s);
 print("W^3 = B^6+l B^3+u^3 from bc=u, a^3-b^3-c^3=l: ",subst(subst((a*b)^3-(b^6+(a^3-b^3-c^3)*b^3+(b*c)^3),a,a),c,c)==0);
 print("h^2 = a^6-2 l a^3+d with h=b^3-c^3, d=l^2-4u^3: ",(b^3-c^3)^2-(a^6-2*(a^3-b^3-c^3)*a^3+(a^3-b^3-c^3)^2-4*(b*c)^3)==0);
 my(n=t^2-u,ll=t^3-3*u*t,d=ll^2-4*u^3,w=s+t,X=12*n*a/w,Y=72*n^2/w-36*n*t);
 print("d = n^2 (t^2-4u): ",d==n^2*(t^2-4*u));
 \\ on a^3 = s^3-3us+l the map lands on Y^2 = X^3-432 d
 my(rel=Y^2-(X^3-432*d),num=numerator(rel),den=denominator(rel));
 print("phi maps a^3=s^3-3us+l to Y^2=X^3-432d: ",num%(a^3-(s^3-3*u*s+ll))==0);
 print("disc of B^6+l B^3+u^3 in B: ",factor(poldisc(B^6+l*B^3+u^3,B)));
 print("disc of a^6-2 l a^3+d in a (d free): ",factor(poldisc(a^6-2*l*a^3+'d,a)))}
quit
