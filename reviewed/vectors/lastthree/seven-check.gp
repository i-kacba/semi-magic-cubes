\\ Exact line from a point in the cubic field, independent of the logarithm calculation.
rowcheck(d,g,a,b,S)={
 my(E=ellinit([0,0,1,0,-7],nfinit(g)),A=apply(x->Mod(x,g),a),B=apply(x->Mod(x,g),b));
 foreach(S,v,my(P=elladd(E,ellmul(E,A,v[1]),ellmul(E,B,v[2])),F=[36-(8*P[2]+4),36+(8*P[2]+4),-24*P[1]],M=matrix(3,3,i,j,polcoef(lift(F[j]),i-1)),K=matker(M));if(matsize(K)[2]!=1,error("trace"));
 my(L=K[,1],val=vecmin(apply(z->valuation(z,7),L)),C=apply(z->z^3,L/7^val),D=2*vecsum(apply(z->z^2,C))-vecsum(C)^2,k=valuation(D,7),unit=lift(Mod(D/7^k,7)),vs=apply(z->valuation(z,7)-val,L));
 print([d,v,Vec(vs),k,unit,k%6==0 && unit==d%7]));
};
{for(i=1,#pts-1,if(pts[i][1]==181 && pts[i][3]=="A",rowcheck(181,pts[i][4],pts[i][5..6],pts[i+1][5..6],[[3,-2],[0,7],[21,7],[-21,7],[21,-21],[0,14]]));
if(pts[i][1]==199 && pts[i][3]=="A",rowcheck(199,pts[i][4],pts[i][5..6],pts[i+1][5..6],[[3,3],[0,7],[-21,7],[21,7],[21,-7],[21,14],[21,-14]])));}
quit
