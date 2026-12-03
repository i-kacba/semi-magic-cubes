\\ Referee check 1: the sixteen catalogue points lie on y^2+y=x^3-7 over Q[y]/(g) and are nontorsion.
\\ Independent of the authors' verifier: plain polynomial arithmetic modulo g for the curve equation,
\\ reduction orders at degree-one primes for nontorsion, and an exact [3]P, [18]P as a second test.
default(parisizemax,"1G");
find(d,k)={for(i=1,#data,if(data[i][1]==d && data[i][2]==k,return(i)));error("no row")};
{for(i=1,#pts,my(r=pts[i],d=r[1],k=r[2],g=r[4],X=Mod(r[5],g),Y=Mod(r[6],g),g0=data[find(d,k)][3]);
  my(same=#nfisisom(g,g0)>0,red=(g==polredabs(g0)),irr=polisirreducible(g));
  my(on=(Y^2+Y-X^3+7==0));
  \\ reduction orders at the first four primes that split completely, are prime to disc and to denominators
  my(den=denominator(content(concat(Vec(r[5]),Vec(r[6])))),ords=List(),cnt=0);
  forprime(p=5,10^5,if(cnt>=4,break);if(poldisc(g)%p==0 || den%p==0,next);my(rs=polrootsmod(g,p));if(#rs!=3,next);
    my(E=ellinit([0,0,1,0,-7],Mod(1,p)),o=apply(s->ellorder(E,[subst(r[5],y,s),subst(r[6],y,s)]),rs));
    cnt++;listput(ords,[p,o]));
  \\ a torsion point of order n (n | 18 by the refereed bound; any n prime to p suffices) has reduction order n at every such p in every embedding
  my(allo=Set(concat(apply(v->v[2],Vec(ords)))),nontors=(#allo>1 || vecmax(allo)>18));
  my(K=nfinit(g),E=ellinit([0,0,1,0,-7],K),P=[X,Y],P3=ellmul(E,P,3),P18=ellmul(E,P3,6));
  \\ canonical height (numerical, as a sanity value only)
  my(h=ellheight(E,P));
  print(d,"|",k,"|",r[3],"|field isomorphic to input cubic=",same,"|polredabs form=",red,"|irreducible=",irr,"|on curve=",on,"|[3]P!=O:",P3!=[0],"|[18]P!=O:",P18!=[0],"|reduction orders=",Vec(ords),"|nontorsion by reduction=",nontors,"|height~",precision(h,9)))}
quit
