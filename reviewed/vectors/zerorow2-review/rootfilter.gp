\\ Referee check 7: at p = 1 mod 3, a line over F_p with D != 0 has its three intersection points with
\\ X^3+Y^3+Z^3=0 rational  <=>  (expected) every trace cubic t^3 - 3 a_j a_k t - (a_i^3-a_j^3-a_k^3) has a root in F_p.
\\ Brute force over all lines of P^2(F_p).
{forprime(p=7,80,if(p%3!=1,next);my(cnt=Map(),lines=List());
  for(b=0,p-1,for(c=0,p-1,listput(lines,[1,b,c])));for(c=0,p-1,listput(lines,[0,1,c]));listput(lines,[0,0,1]);
  foreach(lines,l0,my(l=l0*Mod(1,p),C=apply(z->z^3,l),D=C[1]^2+C[2]^2+C[3]^2-2*C[1]*C[2]-2*C[1]*C[3]-2*C[2]*C[3]);
    if(D==0,next);
    \\ number of rational intersection points
    my(U,V);if(l[3]!=0,U=[l[3],0,-l[1]];V=[0,l[3],-l[2]],l[2]!=0,U=[l[2],-l[1],0];V=[0,0,1],U=[0,1,0];V=[0,0,1]);
    my(f3=sum(j=1,3,(x*U[j]+V[j])^3),nr=#polrootsmod(lift(f3),p)+(poldegree(f3)==2));
    my(rooted=vector(3,i,my(j=i%3+1,k=(i+1)%3+1);#polrootsmod(x^3-3*lift(l[j]*l[k])*x-lift(C[i]-C[j]-C[k]),p)>0));
    my(key=[nr,vecsum(rooted)]);mapput(cnt,key,1+if(mapisdefined(cnt,key),mapget(cnt,key),0)));
  print("p=",p,"|[rational intersection points, arms with a rooted trace cubic] => number of nonsingular lines: ",Mat(cnt)~))}
quit
