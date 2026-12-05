checkpacket(d,v,a,b,c,expected)={
 my(C=[a,b,c],A=apply(x->x^3,C),D=(A[1]+A[2]-A[3])^2-4*A[1]*A[2],L=apply(t->2*t-vecsum(A),A));
 if(D!=d*v^6 || #Set(A)!=3 || sum(i=1,3,L[i]*L[i%3+1])!=-D,error("packet"));
 my(U=vector(3,i,C[i%3+1]*C[(i+1)%3+1]),tests=vector(3,i,#nfroots(,x^3-3*U[i]*x-L[i])));
 for(i=1,3,if((4*L[i]/v^3)^2!=(4*U[i]/v^2)^3+16*d,error("cell")));
 if(vecsum(tests)!=1,error("one zero mark"));
 my(f=c^3*(x^3+1)-(a*x+b)^3);
 if(!polisirreducible(f) || polredabs(f)!=expected,error("line field"));
 print(d,"|",v,"|",C,"|",D,"|",tests,"|",expected)
};
checkpacket(-23,1,2,3,4,x^3-6*x-3);
checkpacket(-107,2,3,11,12,x^3-x^2-4*x+1);
checkpacket(96,3,1,9,10,x^3-3*x-10);
signedline(d,v,a,b,c,expected)={
 my(D=(a^3+b^3-c^3)^2-4*a^3*b^3,f=c^3*(x^3+1)-(a*x+b)^3);
 if(D!=d*v^6 || !polisirreducible(f) || polredabs(f)!=expected,error("signed line"));
 print("signed|",d,"|",v,"|",[a,b,c],"|",D,"|",expected)
};
signedline(33,6,1,-8,9,x^3+6*x-1);
signedline(68,1,2,-1,1,x^3-x^2+x-3);
quit
