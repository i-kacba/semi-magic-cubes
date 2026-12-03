covertrace(row,basis)={
 my(g=polredabs(row[3]),K=nfinit(g),E=ellinit([0,0,1,0,-7],K),j=apply(i->nfbasistoalg(K,i~),basis),a=j[1],b=j[2],X=j[3],Y=j[4],Z=j[5]);
 if(a*X^3+Z^3!=b*Y^3,error("cover"));
 my(w=nfroots(K,x^3-a*b)[1],u=4*w*X*Y/Z^2,v=8*a*(X/Z)^3+4);
 my(P=[(u^3+64)/(4*u^2),(v*(u^3-128)/u^3-4)/8]);
 if(!ellisoncurve(E,P) || ellmul(E,P,18)==[0],error("cubic point"));
 print("cover|",row[1],"|1|",basis,"|",apply(lift,P));
};
