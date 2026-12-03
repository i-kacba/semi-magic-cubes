\\ Referee: good primes p with exponent of E_d(F_p) dividing m. A point of m*E_d(Q) reduces to O at each of them.
default(nbthreads,1);
{foreach([68,181,199],d,foreach([72,360],m,my(L=List());forprime(p=5,20000,if((6*d)%p==0,next);
  if(m%ellgroup(ellinit([0,16*d],p))[1]==0,listput(L,p)));print([d,m,Vec(L)])))}
quit
