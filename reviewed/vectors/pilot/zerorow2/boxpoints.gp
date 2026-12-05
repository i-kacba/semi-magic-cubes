coverout(row,par,v)={
 my(d=row[1],s=Mod(y,y^2-d),pairs=vector(5,i,v[2*i-1]+v[2*i]*s),a=pairs[1],b=pairs[2],U=pairs[3],Z=pairs[4],V=pairs[5],alpha=par[1]+par[2]*s,K=nfinit(s.mod));
 if(a*U^3+alpha*Z^3!=b*V^3,error("cover"));
 my(w=nfroots(K,x^3-a*b)[1],P=[w*U*V/Z^2,a*(U/Z)^3]);
 print("point|",d,"|",row[2],"|1|",apply(lift,P),"|",tracepoint(row,par,P,1));
};
