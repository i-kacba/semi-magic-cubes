default(nbthreads,1);
default(parisizemax,"150M");
default(realbitprecision,48);
E0=ellinit([0,0,1,0,-7]);
lam(A,B,C)=A^2+B^2+C^2-2*(A*B+A*C+B*C);
line(a,b,c)=c^3*(x^3+1)-(a*x+b)^3;
row(a,b,c)={
 my(D=lam(a^3,b^3,c^3),g=polredabs(line(a,b,c)),df=nfdisc(g));
 [abs(df),a,b,c,quaddisc(D),quaddisc(-3*D),df,g]
};
rows=List();
for(a=1,10, for(b=a+1,11,for(c=b+1,12,if(gcd(gcd(a,b),c)==1,listput(rows,row(a,b,c))))));
candidates=vecsort(Vec(rows),1);
print("smallest candidate fields for analytic checks");
used=Map(); checked=[0,0];
{for(i=1,#candidates,
 my(r=candidates[i]); if(r[1]>10000,break); if(mapisdefined(used,r[8]),next); mapput(used,r[8],1);
 my(E=ellinit([0,0,1,0,-7],nfinit(r[8])),w=ellrootno(E),j=if(w>0,2,1)); if(checked[j]>=2,next);
  my(L=lfuncreate(E)); if(L[5]>5*10^9,next); my(data=lfuninit(L,[1,0,0],4));
 print(r," conductor=",L[5]," sign=",L[6]," central derivatives=",vector(5,j,lfun(data,1,j-1))," feq=",lfuncheckfeq(L));
 checked[j]++; if(checked==[2,2],break);
);}
quit
