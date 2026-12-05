/* Exact rank bounds for square directions and exact symbols for cyclic ones. */
default(nbthreads,1);
default(parisizemax,256000000);
w=Mod(x,x^2+x+1);
MS=msfromell(ellinit([0,0,1,0,-7]),1);
if(mseval(MS[1],MS[2],[oo,0])!=1/3,error("untwisted modular symbol"));

twistbounds(m) = {
  my(k=16*m^2, A=ellrank(ellinit([0,k]),2), B=ellrank(ellinit([0,-27*k]),2));
  [max(A[1],B[1]),min(A[2],B[2])];
};

charvalue(a,mods,roots,signs) = {
  my(e=0);
  for(i=1,#mods,
    my(l=mods[i], v);
    if(l==9, v=znlog(Mod(a,9),Mod(2,9),6)%3,
      v=lift(Mod(a,l)^((l-1)/3));
      v=if(v==1,0,if(v==roots[i],1,2));
    );
    e+=signs[i]*v;
  );
  e%3;
};

cyclicsymbol(P) = {
  if(!polisirreducible(P) || !issquare(poldisc(P)),error("not cyclic",P));
  my(T=polredabs(P), D=poldisc(T), f=sqrtint(nfdisc(T)), fa=factor(f),
     mods=vector(matsize(fa)[1],i,fa[i,1]^fa[i,2]), roots, candidates, exponents, S=0);
  if(f^2!=nfdisc(T) || !#mods,error("bad conductor",P));
  for(i=1,#mods,if(mods[i]!=9 && (!isprime(mods[i]) || mods[i]%3!=1),error("non-cubic conductor",f)));
  roots=apply(l->if(l==9,0,lift(znprimroot(l)^((l-1)/3))),mods);
  candidates=vector(2^(#mods-1),i,vector(#mods,j,if(j==1,1,1+bittest(i-1,j-2))));
  forprime(p=2,10000,
    if(#candidates==1,break);
    if(D%p==0,next);
    my(split=matsize(factormod(T,p))[1]==3);
    candidates=select(signs->(charvalue(p,mods,roots,signs)==0)==split,candidates);
  );
  if(#candidates!=1,error("character did not separate",T,candidates));
  exponents=candidates[1];
  for(a=1,f-1,if(gcd(a,f)==1,
    S+=w^charvalue(a,mods,roots,exponents)*mseval(MS[1],MS[2],[oo,a/f]);
  ));
  [f, exponents, lift(S)];
};

print("square\t2\t",twistbounds(2));
print("square\t3\t",twistbounds(3));
print("square\t4\t",twistbounds(4));
print("square\t5\t",twistbounds(5));
print("square\t6\t",twistbounds(6));
print("square\t7\t",twistbounds(7));
print("square\t9\t",twistbounds(9));
print("square\t10\t",twistbounds(10));
print("square\t11\t",twistbounds(11));
print("square\t12\t",twistbounds(12));
print("square\t13\t",twistbounds(13));
print("square\t15\t",twistbounds(15));
print("square\t17\t",twistbounds(17));
print("square\t18\t",twistbounds(18));
print("square\t19\t",twistbounds(19));
print("square\t20\t",twistbounds(20));
print("square\t22\t",twistbounds(22));
print("square\t25\t",twistbounds(25));
print("square\t26\t",twistbounds(26));
print("square\t28\t",twistbounds(28));
print("square\t30\t",twistbounds(30));
print("square\t31\t",twistbounds(31));
print("square\t33\t",twistbounds(33));
print("square\t34\t",twistbounds(34));
print("square\t35\t",twistbounds(35));
print("square\t36\t",twistbounds(36));
print("square\t37\t",twistbounds(37));
print("square\t42\t",twistbounds(42));
print("square\t43\t",twistbounds(43));
print("square\t44\t",twistbounds(44));
print("square\t45\t",twistbounds(45));
print("square\t49\t",twistbounds(49));
print("square\t50\t",twistbounds(50));
print("square\t60\t",twistbounds(60));
print("square\t68\t",twistbounds(68));
print("square\t75\t",twistbounds(75));
print("square\t90\t",twistbounds(90));
print("square\t98\t",twistbounds(98));
print("square\t99\t",twistbounds(99));
print("square\t100\t",twistbounds(100));
print("square\t121\t",twistbounds(121));
print("square\t150\t",twistbounds(150));
print("square\t169\t",twistbounds(169));
print("square\t180\t",twistbounds(180));
print("square\t225\t",twistbounds(225));
print("square\t242\t",twistbounds(242));
print("square\t252\t",twistbounds(252));
print("square\t289\t",twistbounds(289));
print("square\t294\t",twistbounds(294));
print("square\t300\t",twistbounds(300));
print("square\t361\t",twistbounds(361));
print("square\t363\t",twistbounds(363));
print("square\t450\t",twistbounds(450));
print("square\t484\t",twistbounds(484));
print("square\t578\t",twistbounds(578));
print("square\t676\t",twistbounds(676));
print("square\t900\t",twistbounds(900));
print("square\t961\t",twistbounds(961));
print("square\t1089\t",twistbounds(1089));
print("square\t1156\t",twistbounds(1156));
print("square\t1225\t",twistbounds(1225));
print("square\t1369\t",twistbounds(1369));
print("square\t1764\t",twistbounds(1764));
print("square\t1849\t",twistbounds(1849));
print("cyclic\t-1323:0\t",cyclicsymbol(x^3-(252)*x-(-1512)));
print("cyclic\t-1083:0\t",cyclicsymbol(x^3-(84)*x-(136)));
print("cyclic\t-867:0\t",cyclicsymbol(x^3-(156)*x-(712)));
print("cyclic\t-588:0\t",cyclicsymbol(x^3-(84)*x-(224)));
print("cyclic\t-507:0\t",cyclicsymbol(x^3-(156)*x-(728)));
print("cyclic\t-147:0\t",cyclicsymbol(x^3-(84)*x-(280)));
