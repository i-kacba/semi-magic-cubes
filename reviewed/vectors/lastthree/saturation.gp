default(nbthreads,1);
cases=[[68,[[-8,24],[16,72]]],[181,[[12,68],[220/9,3572/27]]],[199,[[249/4,3955/8],[2041/225,211589/3375]]]];
sat(d,B,q)={
 my(C=vector(q+1,i,if(i==q+1,[1,0],[i-1,1])),seen=vector(q+1));
 forprime(p=5,3000,if((d*q*denominator(B))%p==0,next);
 my(E=ellinit([0,16*d],p),e=ellgroup(E)[1],b=B*Mod(1,p));if(e%q,next);
 for(i=1,#C,if(!seen[i] && ellmul(E,elladd(E,ellmul(E,b[1],C[i][1]),ellmul(E,b[2],C[i][2])),e/q)!=[0],seen[i]=p));if(vecmin(seen),break));
 if(!vecmin(seen),error("unsaturated"));print([d,q,seen]);
};
{foreach(cases,w,my(d=w[1],B=w[2],E=ellinit([0,16*d]));if(elltors(E)[1]!=1,error("torsion"));
 foreach([2,3,5,7,11,13],q,sat(d,B,q)))}
quit
