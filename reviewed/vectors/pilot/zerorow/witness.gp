/* Find a nontorsion rational point of the Fermat curve over each cubic. */
pointfromline(g,a,b,c)={
 my(f=c^3*(x^3+1)-(a*x+b)^3,roots=nfroots(g,f));if(!#roots,return(0));
 my(r=roots[1],s=-(a*r+b)/c);[-3*s/(r+1),(-9*(r-1)/(r+1)-1)/2]
};
findpoint(K,lim,k=-27)={
  for(h=1,lim,forvec(z=[[-h,h],[-h,h],[-h,h]],
    if(vecmax(abs(z))!=h || !(z[2]||z[3]),next);
    my(X=nfbasistoalg(K,z~));
    for(m=1,4,my(dis=4*X^3+k*m^6);if(!issquare(nfeltnorm(K,dis)),next);
      my(s=nfroots(K,x^2-dis));if(#s,return([X/m^2,(s[1]/m^3-1)/2]));
    );
  ));0
};
findfraction(K,k,lim)={
 my(den=List());forvec(z=[[-1,1],[-1,1],[-1,1]],if(lex(z,vector(3))>0 && (z[2]||z[3]),listput(den,nfbasistoalg(K,z~))));
 for(h=1,lim,forvec(z=[[-h,h],[-h,h],[-h,h]],if(vecmax(abs(z))!=h,next);
   my(a=nfbasistoalg(K,z~),C=4*a^3);for(j=1,#den,my(b=den[j],u=C+k*b^6);if(!issquare(nfeltnorm(K,u)),next);
     my(s=nfroots(K,x^2-u));if(#s,my(P=[a/b^2,(s[1]/b^3-1)/2]);if(poldegree(lift(P[1]),y)>0 || poldegree(lift(P[2]),y)>0,return(P))));
 ));0
};
coverpts=[[-199,1,[-10, 0, 3],[-28, -9, -3],[1,-1,0],[-7,-3,8],[-6,0,-4]],[117,1,[1, -3, 0],[28, 3, 9],[4,0,2],[-8,-8,1],[-6,-5,-2]],[-118,1,[156725, 56817, 7917],[-97793, 27249, -17709],[-516, 145, -96],[-876, 72, 202],[-8, 0, -3]],[117,2,[-1, 0, -9],[-730, -405, -72],[-18, -10, -2],[4, -1, -2],[-1, -2, -1]],[-139,1,[10, -3, 3],[-10, 3, -6],[-62, 8, 20],[-21, -14, -4],[-5, -3, -3]]];
fromcover(K,v)={
 my(j=apply(i->nfbasistoalg(K,i~),v[3..7]),a=j[1],b=j[2],X=j[3],Y=j[4],Z=j[5]);
 if(a*X^3+Z^3!=b*Y^3,error("cover witness"));
 my(w=nfroots(K,x^3-a*b)[1],u=4*w*X*Y/Z^2,vv=8*a*(X/Z)^3+4);
 [(u^3+64)/(4*u^2),(vv*(u^3-128)/u^3-4)/8]
};
getw(row)={
 my(d=row[1],id=row[2],g=polredabs(row[3]),K=nfinit(g),L=ellinit([0,0,1,0,-7],K),P=0,abc=[]);
 for(i=1,#lines,my(v=lines[i]);if(issquare(d/v[1]),P=pointfromline(K,v[2],v[3],v[4]);if(P,abc=v[2..4];break)));
 for(i=1,#coverpts,if([d,id]==coverpts[i][1..2],P=fromcover(K,coverpts[i])));
 if(!P,P=findpoint(K,8));
 if(!P,my(Q=findpoint(K,12,1));if(!Q && setsearch([-199,-182,-157,-139,-118,-109,60,117,173,182],d),Q=findfraction(K,1,16));if(Q,my(a=4*Q[1],b=8*Q[2]+4);P=[(a^3+64)/(4*a^2),(b*(a^3-128)/a^3-4)/8]));
 if(P && (!ellisoncurve(L,P) || ellmul(L,P,18)==[0]),error("witness"));
 print(d,"|",id,"|",g,"|",abc,"|",if(P,apply(lift,P),[]));
};
for(i=1,#data,getw(data[i]));
quit
