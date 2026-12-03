smooth(E, P, p)={
  if(#P==1 || valuation(P[1],p)<0, return(1));
  my(x=Mod(P[1],p), y=Mod(P[2],p));
  return(3*x^2+2*E.a2*x+E.a4-E.a1*y != 0 || 2*y+E.a1*x+E.a3 != 0);
};
reduction(E, marks, p)={
  my(l=elllocalred(E,p), C=l[3], E0=ellchangecurve(E,C), good=0, neq=0);
  for(i=1,#marks, good+=smooth(E0,ellchangepoint(marks[i],C),p));
  for(i=1,#marks,for(j=i+1,#marks,
    neq+=!smooth(E0,ellchangepoint(ellsub(E,marks[i],marks[j]),C),p)
  ));
  [l[2],l[4],good,neq];
};
evaluate(P,Q,S,B,D,v,m)={
  my(K=16*S^2*D, E=ellinit([0,K]), marks=vector(#v,i,[4*S*v[i],4*S*m[i]]));
  my(d=coredisc(D), F=factor(4*S*prod(i=1,#v,v[i])), entries=List(), local=List());
  for(i=1,matsize(F)[1],
    my(p=F[i,1]); 
    if(S%p==0, listput(local,[p,valuation(S,p),reduction(E,marks,p)]));
    if((2*S*D)%p==0 && kronecker(d,p)==1,
      my(prec=1+valuation(4*S,p)+3*vecmax(vector(#v,j,valuation(v[j],p))), root=sqrt(D+O(p^prec)));
      listput(entries,vector(#v,j,Mod(valuation(4*S*(m[j]-root),p),3)));
    );
  );
  my(r=if(#entries,matrank(Mat(Vec(entries)~)),0));
  [d,r,Vec(local)];
};
