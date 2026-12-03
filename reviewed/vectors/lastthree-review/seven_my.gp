\\ Referee: exact lines through the conjugates of iA+jB (my own test points) against the Vandermonde table.
\\ Arithmetic in Q[y]/(g) with my own addition law on Y^2=X^3-432 (no ellinit over the number field).
default(nbthreads,1);
ad(P,Q,g)={ if(P==0,return(Q)); if(Q==0,return(P));
  my(l); if(P[1]==Q[1], if(P[2]+Q[2]==0,return(0)); l=3*P[1]^2/(2*P[2]), l=(Q[2]-P[2])/(Q[1]-P[1]));
  my(x=l^2-P[1]-Q[1]); [x,l*(P[1]-x)-P[2]] };
ng(P)=if(P==0,0,[P[1],-P[2]]);
ml(P,n,g)={ if(n<0,return(ml(ng(P),-n,g))); my(R=0); while(n, if(n%2,R=ad(R,P,g)); P=ad(P,P,g); n\=2); R };
W=[[181,[3,6;5,0]~],[199,[4,5;6,1]~]];  \\ columns of digits (r,s)/7 for A and B, from the report
pred(d,i,j)={ my(M=if(d==181,[3,5;6,0],[4,6;5,1]),e=min(valuation(i,7),valuation(j,7)),v=M*[i/7^e,j/7^e]~*Mod(1,7),r=v[1],s=v[2]);
  if(s==0,return([6*(e+1),"deep: valuation 6(e+1)+2m, m>0"]));
  [6*(e+1),lift(4*s^2*((3*r/2)^2+s^2)^2/27)] };
tst(d,g,a,b,S)={
  my(A=[4*Mod(a[1],g),8*Mod(a[2],g)+4],B=[4*Mod(b[1],g),8*Mod(b[2],g)+4]);
  if(A[2]^2!=A[1]^3-432||B[2]^2!=B[1]^3-432,error("curve"));
  foreach(S,v,my(P=ad(ml(A,v[1],g),ml(B,v[2],g),g),F=[36-P[2],36+P[2],-6*P[1]]);
    my(M=matrix(3,3,i,j,polcoef(lift(F[j]),i-1)),K=matker(M)); if(matsize(K)[2]!=1,error("not a line"));
    my(L=K[,1]~); L=L/content(L);
    my(C=apply(z->z^3,L),D=(C[1]+C[2]-C[3])^2-4*C[1]*C[2],k=valuation(D,7),u=lift(Mod(D/7^k,7)));
    \\ sixth-power-free class of D must be d
    my(q=D/d,ok6=ispower(q,6));
    print([d,v,"coefficient valuations",apply(z->valuation(z,7),L),"v7(D)",k,"unit",u,"predicted",pred(d,v[1],v[2]),"D/d sixth power",ok6,"allowed",(k%6==0&&u==d%7)]));
};
{for(i=1,#pts-1,
 if(pts[i][1]==181&&pts[i][3]=="A",tst(181,pts[i][4],pts[i][5..6],pts[i+1][5..6],[[3,5],[6,3],[9,1],[21,14],[42,7],[21,0],[0,21]]));
 if(pts[i][1]==199&&pts[i][3]=="A",tst(199,pts[i][4],pts[i][5..6],pts[i+1][5..6],[[6,6],[21,42],[42,21],[63,21],[21,63],[21,-35]])));}
quit
