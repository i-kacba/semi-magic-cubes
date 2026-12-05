/* Return the valuation and first digit of the abelian logarithm of G at one embedding. */
logdigit(G,g,p,t,r,L)={
 my(H=t.mod, k=7, u=Mod(r.pol,H));
 for(j=1,3,u=truncNF(u-subst(g,y,u)/subst(deriv(g,y),y,u),H,p,k));
 if(valuation(content(lift(subst(g,y,u))),p)<k,error("Hensel lift"));
 my(X=truncNF(4*subst(G[1],y,u),H,p,k),Y=truncNF(8*subst(G[2],y,u)+4,H,p,k));
 my(red=a->subst(lift(a),variable(H),t),R=[red(X),red(Y)],n=ellorder(L,R),z);
 if(n==2,z=2*Y/(3*X^2),
   my(s=truncNF(3*X^2/(2*Y),H,p,k),xk=truncNF(s^2-2*X,H,p,k),yk=truncNF(s*(X-xk)-Y,H,p,k),nx);
   for(j=3,n-1,s=truncNF((yk-Y)/(xk-X),H,p,k);nx=truncNF(s^2-xk-X,H,p,k);yk=truncNF(s*(X-nx)-Y,H,p,k);xk=nx);
   z=(xk-X)/(yk-Y)
 );
 my(e=valuation(content(lift(z)),p));if(e<1,error("formal depth"));if(e>=k,return([k-valuation(n,p),0*t^0]));
 [e-valuation(n,p),red(z/p^e)/(n/p^valuation(n,p))]
};
flexok(d,g,G,p,t,rs,L)={
 my(dig=apply(r->logdigit(G,g,p,t,r,L),rs),e=vecmin(apply(z->z[1],dig)),c=apply(z->if(z[1]==e,z[2],0*t^0),dig));
 if(sum(i=1,#dig,dig[i][1]==e && !dig[i][2]),return(1));if(vecsum(c),error("conjugate trace"));if(#Set(c)<3,return(1));
 my(delta=-(c[1]-c[2])^2*(c[2]-c[3])^2*(c[3]-c[1])^2/27);
 (delta/d)^((p-1)/6)==1
};
