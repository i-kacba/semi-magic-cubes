\\ Check the field at every all-pole reduction (independent of the Kummer-map proof).
default(nbthreads,1);
here=[5,7,11,13,19,23,37,43,73,373,463];allp=0;good=0;
{foreach(inputs,r,my(a=r[5..7],b=apply(z->z^3,a),D=2*vecsum(apply(z->z^2,b))-vecsum(b)^2);
 foreach(here,p,if(valuation(D,p)%6 || valuation(D,p)==0,next);
 my(e=valuation(D,p)/6,arms=vector(3,i,valuation(a[i%3+1]*a[(i+1)%3+1],p)-2*e));
 if(vecmax(arms)>=0,next);allp++;
 my(f=a[3]^3*(x^3+1)-(a[1]*x+a[2])^3,g=polredabs(f),K=nfinit(g),dec=idealprimedec(K,p));if(#dec==1 && dec[1].f==3,error("inert all-pole packet"));good++));}
print([allp,good]);
{foreach([6,3],unit,my(p=7,q=p^13,e=lift(Mod(unit/4,p)),target=(1+p^3)^2+p^9*e,b=Mod(1,q));
 for(i=1,5,b-= (b^3-target)/(3*b^2));b=lift(b);
 my(a=1,c=p^2,D=(a^3+b^3-c^3)^2-4*a^3*b^3,cut=valuation(D,p)/6,arms=[a*b,b*c,c*a]);
 if(cut!=2||lift(Mod(D/p^12,p))!=unit||vecmax(apply(z->valuation(z,p),arms))>=2*cut,error("synthetic depth"));
 my(f=c^3*(x^3+1)-(a*x+b)^3,g=polredabs(f),K=nfinit(g),dec=idealprimedec(K,p),degrees=vecsort(apply(v->v.f,dec)));
 if(degrees!=[1,2],error("synthetic field"));print(["synthetic",b,unit,degrees]));}
quit
