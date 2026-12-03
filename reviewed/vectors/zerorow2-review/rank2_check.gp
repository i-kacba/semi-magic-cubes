\\ Referee check 6: the rank-two fields (68 direction 4, 181, 199).  Own code.
default(parisizemax,"2G");
get(d,k,nm)={for(i=1,#pts,if(pts[i][1]==d && pts[i][2]==k && pts[i][3]==nm,return(pts[i])));error("no point")};
\\ (a) independence: A, B, A+B not in 2E(N), by reduction at degree-one primes (any prime, any root)
indep(d,k)={my(a=get(d,k,"A"),b=get(d,k,"B"),g=a[4],seen=vector(3),den=denominator(content(concat([Vec(a[5]),Vec(a[6]),Vec(b[5]),Vec(b[6])]))));
  forprime(p=5,2000,if(#select(z->z===0,seen)==0,break);if(poldisc(g)%p==0 || den%p==0,next);
    my(rs=polrootsmod(g,p));if(#rs==0,next);my(E=ellinit([0,0,1,0,-7],p),ex=ellgroup(E)[1]);if(ex%2,next);
    foreach(rs,r,my(A=[subst(a[5],y,r),subst(a[6],y,r)],B=[subst(b[5],y,r),subst(b[6],y,r)],C=[A,B,elladd(E,A,B)]);
      for(i=1,3,if(seen[i]===0 && ellmul(E,C[i],ex/2)!=[0],seen[i]=[p,lift(r),ex]))));
  \\ numerical regulator as a sanity value
  my(K=nfinit(g),EK=ellinit([0,0,1,0,-7],K),PA=[Mod(a[5],g),Mod(a[6],g)],PB=[Mod(b[5],g),Mod(b[6],g)],M=ellheightmatrix(EK,[PA,PB]));
  print("indep|",d,"|",k,"|witnesses [p, root, exponent] for A, B, A+B not in 2E(N): ",seen,"|height matrix determinant ~ ",precision(matdet(M),9))};
indep(68,4);indep(181,1);indep(199,1);
\\ (b) saturation at 2,3,5,7: no (x:y) in P^1(F_q) (and torsion shift for q=3) with xA+yB+tT in qE(N)
\\     here by reduction where possible (a point of qE(N) reduces into q*E(F_p)), with exact division as fallback
sat(d,k)={my(a=get(d,k,"A"),b=get(d,k,"B"),g=a[4],K=nfinit(g),EK=ellinit([0,0,1,0,-7],K),PA=[Mod(a[5],g),Mod(a[6],g)],PB=[Mod(b[5],g),Mod(b[6],g)],T=[3,4]);
  my(den=denominator(content(concat([Vec(a[5]),Vec(a[6]),Vec(b[5]),Vec(b[6])]))),out=List());
  foreach([2,3,5,7],q,
    my(combos=concat(vector(q,i,[i-1,1]),[[1,0]]),bad=0,how=List());
    foreach(combos,c,for(t=0,if(q==3,2,0),
      \\ reduction test first
      my(found=0);
      forprime(p=5,3000,if(found,break);if(poldisc(g)%p==0 || den%p==0,next);my(rs=polrootsmod(g,p));if(#rs==0,next);
        my(E=ellinit([0,0,1,0,-7],p),ex=ellgroup(E)[1]);if(ex%q,next);
        foreach(rs,r,my(A=[subst(a[5],y,r),subst(a[6],y,r)],B=[subst(b[5],y,r),subst(b[6],y,r)],R=elladd(E,elladd(E,ellmul(E,A,c[1]),ellmul(E,B,c[2])),ellmul(E,[Mod(3,p),Mod(4,p)],t)));
          if(ellmul(E,R,ex/q)!=[0],found=p;break)));
      if(found,listput(how,found),
        \\ fallback: exact division over the number field
        my(R=elladd(EK,elladd(EK,ellmul(EK,PA,c[1]),ellmul(EK,PB,c[2])),ellmul(EK,T,t)));
        if(ellisdivisible(EK,R,q),bad++;listput(how,"DIVISIBLE"),listput(how,"exact"))))); 
    listput(out,[q,bad,#how,#select(z->type(z)=="t_INT",Vec(how))]));
  print("sat|",d,"|",k,"|[q, divisible combinations, combinations tested, of which settled by a reduction]: ",Vec(out))};
sat(68,4);sat(181,1);sat(199,1);
\\ (c) every line over F_7 has D in {0,1,4,5}; splitting type of the cubic at 7; C(F_7)
{my(vals=Set());for(a=0,6,for(b=0,6,for(c=0,6,if(a||b||c,my(A=a^3,B=b^3,C=c^3);vals=setunion(vals,[(A^2+B^2+C^2-2*A*B-2*A*C-2*B*C)%7])))));
 print("F7|values of D on all lines of P^2(F_7): ",vals,"|d mod 7 for the twelve classes: ",apply(d->[d,d%7],[-182,-157,-109,-107,-23,33,68,96,173,181,182,199]));
 my(E=ellinit([0,-432],7));print("F7|C(F_7) group ",ellgroup(E),"|order ",ellcard(E));
 foreach([[181,1],[199,1],[68,4],[68,2]],v,my(g=get(v[1],v[2],"A")[4]);print("F7|",v,"|",g,"|factor degrees mod 7: ",apply(poldegree,Vec(factormod(g,7)[,1])),"|disc mod 7=",poldisc(g)%7))}
\\ (d) residues of the line coordinates (i,j) at 7 (181,199) and at 19 (68 direction 4): own enumeration
res(d,k,p)={my(a=get(d,k,"A"),b=get(d,k,"B"),g=a[4],fa=factormod(g,p),deg=vecmax(apply(poldegree,fa[,1]~)),t=ffgen([p,deg],'w));
  my(rs=Vec(polrootsmod(g,t)),E=ellinit([0,-432],t),m=ellgroup(E)[1]);
  my(den=denominator(content(concat([Vec(a[5]),Vec(a[6]),Vec(b[5]),Vec(b[6])]))));if(den%p==0,return("chart"));
  if(deg==2,rs=concat(select(s->s^p==s,rs),select(s->s^p!=s,rs)));
  my(A=apply(s->[4*subst(a[5],y,s),8*subst(a[6],y,s)+4],rs),B=apply(s->[4*subst(b[5],y,s),8*subst(b[6],y,s)+4],rs));
  my(tr=(W->elladd(E,elladd(E,W[1],W[2]),W[3])),S=List(),typ=Map(),R=vector(3,i,[0]));
  for(i=0,m-1,my(P=R);for(j=0,m-1,
    if(tr(P)==[0],
      my(nd=#Set(P),ok,ty);
      if(nd==1,ok=1;ty="triple",nd==2,ok=1;ty="double",
        my(F=apply(Q->if(#Q==1,[1,-1,0],[36-Q[2],36+Q[2],-6*Q[1]]),P),l=[F[1][2]*F[2][3]-F[1][3]*F[2][2],F[1][3]*F[2][1]-F[1][1]*F[2][3],F[1][1]*F[2][2]-F[1][2]*F[2][1]],C=apply(z->z^3,l),D=C[1]^2+C[2]^2+C[3]^2-2*C[1]*C[2]-2*C[1]*C[3]-2*C[2]*C[3]);
        \\ D is defined up to sixth powers of the scaling; the scaling lives in F_p
        my(ix=1);while(l[ix]==0,ix++);D=D/l[ix]^6;if(D^p!=D,error("D not rational"));
        ok=(D!=0 && (D/d)^((p-1)/6)==1);ty="regular");
      if(ok,listput(S,[i,j]);mapput(typ,ty,1+if(mapisdefined(typ,ty),mapget(typ,ty),0))));
    P=vector(3,r,elladd(E,P[r],B[r])));R=vector(3,r,elladd(E,R[r],A[r])));
  my(V=Vec(S));
  print("res|",d,"|",k,"|p=",p,"|type degree=",deg,"|exponent m=",m,"|group=",ellgroup(E),"|allowed (i,j) mod m: ",#V," of ",m^2,"|by reduction type: ",Mat(typ)~);
  print("   i mod 3: ",Set(apply(v->v[1]%3,V)),"|j mod 3: ",Set(apply(v->v[2]%3,V)),"|(i,j) mod 3: ",Set(apply(v->[v[1]%3,v[2]%3],V)));
  if(m%7==0,print("   (i,j) mod 7: ",Set(apply(v->[v[1]%7,v[2]%7],V))));
  if(m==9,print("   (i,j) mod 9 rejected: ",setminus(Set(concat(vector(9,i,vector(9,j,[i-1,j-1])))),Set(V))))};
res(181,1,7);res(199,1,7);res(68,4,19);
quit
