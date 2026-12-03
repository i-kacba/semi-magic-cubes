\\ Referee check 5: falsification search.  Any rational line aX+bY+cZ=0 with a,b,c pairwise distinct has
\\ D = lambda(a^3,b^3,c^3), three rational points on E_{16D}, and its Fermat point lies in the cubic field
\\ of a direction of the 3-descent image.  So an excluded class (or excluded direction) must contain NO
\\ such line at all, with any signs.  Search all integer triples -B <= a < b < c <= B.
cls=[-199,-188,-182,-157,-156,-139,-118,-109,-107,-104,-87,-83,-59,-38,-31,-29,-23,29,33,60,68,74,82,83,96,105,109,117,137,148,172,173,181,182,199];
excl=[-199,-188,-156,-139,-118,-104,-87,-83,-59,-38,-31,-29,29,60,74,82,83,105,109,117,137,148,172];
openf=Map();mapput(openf,68,[y^3-y^2+y-3,y^3-6*y-10]);
{my(B=110,ps=primes([2,2*B+50]),p6=apply(p->p^6,ps),n=0,hits=0,badhits=0,S=Set(cls));
 for(a=-B,B,for(b=a+1,B,for(c=b+1,B,
   my(A=a^3,Bb=b^3,C=c^3,D=(A+Bb-C)^2-4*A*Bb);
   if(D==0,next);n++;
   \\ cheap prefilter: the sixth-power-free part has absolute value <= 199
   my(D1=D,v=1);
   for(i=1,#p6,if(abs(D1)<p6[i],break);while(D1%p6[i]==0,D1/=p6[i];v*=ps[i]));
   if(abs(D1)>199 || !setsearch(S,D1),next);
   hits++;
   my(F=c^3*(x^3+1)-(a*x+b)^3,g=if(poldegree(F)==3 && polisirreducible(F),polredabs(subst(F,x,y)),0));
   my(isex=setsearch(Set(excl),D1)>0);
   if(isex,badhits++);
   if(D1==68 && g!=0 && !setsearch(Set(mapget(openf,68)),g),badhits++;print("68 in an excluded direction!"));
   print([a,b,c],"|d=",D1,"|v=",v,"|field=",g,if(isex,"|EXCLUDED CLASS HAS A LINE",""));
 )));
 print("triples examined: ",n,"; lines found in the 35 classes: ",hits,"; lines in excluded classes or excluded directions: ",badhits)}
quit
