default(nbthreads, 1);
default(parisizemax, "160M");

make_pair(q, family) = {
  my(t = if(family == 2, q^3, q^2-1), k=t^2*(t+1)^3);
  my(P=[t*(t+1),t*(t+1)^2], T=if(family==2,[-q^2*(t+1),0],[0,t*q^3]));
  [ellinit([0,k]), k, P, T]
};

equation(k, P) = k + P[1][2]*P[2][2]+P[1][2]*P[3][2]+P[2][2]*P[3][2];

{
  my(Y='z, F=(Y-3)/(Y+1), F2=(F-3)/(F+1), F3=(F2-3)/(F2+1));
  if(F2!=(-Y-3)/(Y-1) || F3!=Y || Y*F+Y*F2+F*F2!=-9, error("Mobius identity"));
  my(x0='X, e='e, y0='Z, k=-e^3, x1=(x0^3+k)/(x0-e)^2-x0-e);
  if(x1!=e*(x0+2*e)/(x0-e) || y0*(e-x1)/(x0-e)!=-3*e^2*y0/(x0-e)^2, error("2-translate"));
  print("Symbolic identities from the chord law verified");
  my(E, P);
  my(A=make_pair(2,3));
  E=A[1]; P=A[3];
  my(T=A[4], Q=vector(3,j,elladd(E,P,ellmul(E,T,j-1))));
  if(ellmul(E,P,6)==[0] || equation(A[2],Q)!=-8*A[2], error("3-orbit check"));
  print("3-orbit over Q: ",Q, ", k=",A[2],", ordinate-product sum=",-9*A[2]);
  E=ellinit([0,512]); P=[8,-32]; T=[-8,0];
  Q=[P,P,elladd(E,P,T)];
  if(ellmul(E,P,6)==[0] || Q[3]!=[4,24] || equation(512,Q)!=0,error("isosceles case"));
  print("Line (1,1,2), k=512: ",Q,", [6]P!=O, equation holds");
  E=ellinit([0,6912]); P=[24,144]; Q=vector(3,j,ellmul(E,P,j));
  if(Q!=[[24,144],[-12,72],[-8,-80]] || ellmul(E,P,6)==[0] || equation(6912,Q)!=0,error("exception"));
  print("Line (1,-2,-3), k=6912: ",Q,", [6]P!=O, equation holds");
}

{
  my(words=eval(readstr("small_words.gpinput")[1]), q='q);
  foreach([2,3], family,
    my(A=make_pair(q,family), E=A[1], k=A[2], P=A[3], T=A[4]);
    my(table=matrix(13,family,j,l,elladd(E,ellmul(E,P,j-7),ellmul(E,T,l-1))));
    my(tests=0, rootcount=0, rejected_t=List());
    foreach(words,w,
      forvec(o=vector(3,j,[0,family-1]),
        if(o==[0,0,0],next);
        my(marks=vector(3,j,table[w[j]+7,o[j]+1]));
        if(vecmin(apply(length,marks))!=2,error("generic pole"));
        my(f=equation(k,marks)/k);
        if(!f,error("identically zero"));
        tests++;
        if(poldegree(numerator(f))>0,
          foreach(nfroots(,numerator(f)), r0,
            my(t0=if(family==2,r0^3,r0^2-1));
            rootcount++; listput(rejected_t,t0);
            if(t0==0||t0==-1,next);
            my(B=make_pair(r0,family));
            if(ellmul(B[1],B[3],6)!=[0],error("unexpected nontorsion rational root ",[family,w,o,r0]));
          )
        )
      )
    );
    print("Order ",family,": ",tests," symbolic cases, ",rootcount," rational root occurrences, only t in ",Set(Vec(rejected_t)));
  );
}
{
  foreach([2,3], family,
    my(A=make_pair(family,family));
    if(ellmul(A[1],A[3],6)!=[0],error("t=8 torsion check"));
  );
  my(t='t, k=t^2*(t+1)^3, E=ellinit([0,k]), P=[t*(t+1),t*(t+1)^2]);
  my(R=ellmul(E,P,2), S=ellmul(E,P,3), outcomes=List());
  forstep(i=-1,1,2, forstep(j=-1,1,2,
    my(marks=[P,[R[1],i*R[2]],[S[1],j*S[2]]], f=equation(k,marks)/k);
    my(roots=List());
    foreach(nfroots(,numerator(f)), u,
      if(u==0 || u==-1,next);
      my(K0=u^2*(u+1)^3, E0=ellinit([0,K0]), P0=[u*(u+1),u*(u+1)^2]);
      if(ellmul(E0,P0,6)==[0],next);
      my(Q=[P0,ellmul(E0,P0,2*i),ellmul(E0,P0,3*j)]);
      if(equation(K0,Q)!=0,error("pure root verification"));
      listput(roots,u);
    );
    listput(outcomes, [i,j,Vec(roots)]);
  ));
  if(Vec(outcomes)!=[[-1,-1,[]],[-1,1,[]],[1,-1,[]],[1,1,[2]]],error("pure-word replay"));
  print("Pure word (1,+/-2,+/-3), signs and nontorsion rational roots ",Vec(outcomes));
}
print("PASS");
quit
