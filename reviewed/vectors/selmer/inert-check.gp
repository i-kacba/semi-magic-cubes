default(nbthreads,1);
/* All projective lines. Swap coordinates on charts where the first coefficient
   vanishes: permutations preserve the 2-part of the order (sign and 3-torsion).
   A cubic irreducible intersection has no point on Z=0 in the chosen chart. */
inertcheck(d,g,p)={if(!polisirreducible(Mod(1,p)*g),error("expected inert field"));
 my(t=ffgen([p,3],'a),E=ellinit([0,-432],t),m=Map(),ng=0,reg=0);
 my(lines=concat([concat(vector(p,b,vector(p,c,[b-1,c-1]))),vector(p,c,[0,c-1]),[[0,0]]]));
 for(j=1,#lines,my(b=lines[j][1],c=lines[j][2],D=(1+b^3-c^3)^2-4*b^3);if(D%p==0 || Mod(D/d,p)^((p-1)/6)!=1,next);
  my(F=Mod(1,p)*((1-b^3)*x^3-3*b^2*c*x^2-3*b*c^2*x+1-c^3));if(poldegree(F)!=3 || !polisirreducible(F),next);
  ng++;my(rs=polrootsff(t^0*lift(F)));if(#rs!=3,error("intersection"));
  for(i=1,3,my(s=rs[i],r=-(b*s+c),P=[-12/(r+s),-36*(r-s)/(r+s)]);if(!ellisoncurve(E,P),error("point"));
    my(e=valuation(ellorder(E,P),2));mapput(m,e,1);reg++));
 my(inv=ellgroup(E),cs=Vec(m));print(d,"|",p,"|",inv,"|",ng,"|",reg,"|",cs,"|",setunion(cs,[0]));
};
inertcheck(181,y^3-y^2+2*y-5,13);
inertcheck(-546,y^3 - 66*y - 184,19);
inertcheck(-914,y^3 - 81*y - 274,19);
inertcheck(-914,y^3 - 81*y - 274,37);
quit
