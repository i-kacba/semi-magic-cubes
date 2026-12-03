default(nbthreads,1);
default(realprecision,30);
default(parisizemax,"500M");
point(r,s)=[-3*s/(r+1),(-9*(r-1)/(r+1)-1)/2];
height_line(F,a,b,c)={
  my(g=c^3*(x^3+1)-(a*x+b)^3, lc=pollead(g), pg=g/lc);
  my(fs=nffactor(F,pg), results=List());
  for(i=1,matsize(fs)[1],
    my(q=fs[i,1], rel=rnfequation(F,q,1), n=poldegree(rel[1]), lead=pollead(rel[1]));
    my(g=lead^(n-1)*subst(rel[1],x,x/lead), nf=nfinit(g), theta=Mod(x,g)/lead);
    my(base=subst(lift(rel[2]),x,theta), r=theta-rel[3]*base, A=subst(lift(a),t,base), B=subst(lift(b),t,base), C=subst(lift(c),t,base));
    my(s=-(A*r+B)/C, E=ellinit([0,0,1,0,-7],nf), P=point(r,s));
    if(r^3+1+s^3||!ellisoncurve(E,P),error("point"));
    listput(results,[poldegree(q),n,ellheight(E,P)]);
  );
  Vec(results)
};

grid(label,F,C)={
  my(perms=[[1,2,3],[1,3,2],[2,1,3],[2,3,1],[3,1,2],[3,2,1]]);
  for(i=1,#perms,
    my(p=perms[i],a=C[2,p[3]]*C[3,p[2]],b=C[1,p[3]]*C[3,p[1]],c=C[1,p[2]]*C[2,p[1]]);
    print(label," ",p," ",height_line(F,a,b,c));
  );
};
J=543202659; u=Mod(t,t^3-J);
P=[0,1147627,307173627]; Q=[-373248,-4492125,-236029032];
C=matrix(3,3,i,j,if(P[i]-Q[j]==J,u,sqrtnint(P[i]-Q[j],3)));
grid("real cubic base",nfinit(t^3-J),C);
e=Mod(t,t^2+t+1); P=[0,297-216*e,513+216*e]; Q=[1000,489+168*e,321-168*e];
roots=[-10,-2+2*e,2-2*e,4-4*e,-7+e,-8+e,-4+4*e,1-8*e,1-7*e];
C=matrix(3,3,i,j,select(a->a^3==P[i]-Q[j],roots)[1]);
grid("Eisenstein base",nfinit(t^2+t+1),C);
quit
