default(nbthreads,1);
default(parisizemax,"160M");
fieldrow(row)={
 my(P=row[3]);if(!polisirreducible(P),error("noncubic direction"));
 my(g=polredabs(P),K=nfinit(g),E=ellinit([0,0,1,0,-7],K),T=elltors(E));
 print(row[1],"|",row[2],"|",g,"|",K.disc,"|",ellrootno(E),"|",T[1],"|",(g==y^3-2 || nfisisom(g,y^3-2)!=0));
};
