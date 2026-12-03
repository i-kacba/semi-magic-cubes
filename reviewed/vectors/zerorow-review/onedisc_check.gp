\\ Referee check: "six copies of one discriminant".  For an additive grid M_ij = P_i - Q_j and a transversal
\\ pi, the cubed line coefficients are U_i^3 = M[j,pi(k)]*M[k,pi(j)] ({i,j,k}={1,2,3}; lines report section 1),
\\ and lambda(U_1^3,U_2^3,U_3^3) is the same polynomial for all six transversals, namely the discriminant of
\\ prod(T-Q_j) - prod(T-P_i).
{my(P=['p0,'p1,'p2],Q=['q0,'q1,'q2],M=matrix(3,3,i,j,P[i]-Q[j]),T='T,h=prod(j=1,3,T-Q[j])-prod(i=1,3,T-P[i]),D0=poldisc(h,T),ok=1,ok2=0);
 forperm(3,s,
   my(U=vector(3,i,my(j=i%3+1,k=(i+1)%3+1);M[j,s[k]]*M[k,s[j]]),m=vector(3,i,M[i,s[i]]),V=[m[2]*m[3],m[1]*m[3],m[1]*m[2]]);
   ok=ok && ((U[1]+U[2]-U[3])^2-4*U[1]*U[2]==D0);
   ok2+=((V[1]+V[2]-V[3])^2-4*V[1]*V[2]==D0));
 print("lambda(off-transversal pair products) == disc for all six transversals: ",ok,"; (own-cell products agree for ",ok2," of 6, as expected not the right triple)")}
quit
