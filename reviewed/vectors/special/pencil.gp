trpair(g,h,f,u)={my(x='x,v='v,p=g-u*h);polcoef(polresultant(p,h+v*f,x),1,v)/polresultant(p,h,x)};
x='x; a='a; u='u;
g=1-2*x^3; h=-(9*x+3*a*x^2+a^2*x^3);
w=3*x^2-a; z=-x^3-1;
q=trpair(g,h,w,u); r=trpair(g,h,z,u);
print("trace-projective mean w: ",factor(q)," ; ",factor(r));
print("det numerator: ",factor(numerator(polcoef(q,1,u)*polcoef(r,0,u)-polcoef(r,1,u)*polcoef(q,0,u))));
quit
