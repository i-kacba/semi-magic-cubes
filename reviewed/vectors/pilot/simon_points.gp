/* Use Simon's descent solely as an exact point finder, as in the older search. */
default(nbthreads,1);
default(parisizemax,"180M");
DEBUGLEVEL_ell=0;LIM1=4;LIM3=6;LIMTRIV=2;MAXPROB=12;LIMBIGPRIME=30;
simonpoints(row,upper)={
 my(g=polredabs(row[3]),K=bnfinit(g,1),E=ellinit([0,0,1,0,-7],K));
 for(i=1,2,
   my(A=bnfellrank(K,[0,0,1,0,if(i==1,-7,0)]));
   for(j=1,#A[3],my(P=A[3][j]);
     if(#P==2 && (i==1 || P[1]),
       if(i==2,P=shortimage(P));
       if(ellisoncurve(E,P) && ellmul(E,P,18)!=[0],print("point|Simon 2-cover|",checkpoint(E,P));if(upper==1,return())))));
};
