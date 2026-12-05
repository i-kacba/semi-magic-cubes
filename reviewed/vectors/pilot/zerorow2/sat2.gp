/* Saturate a known full-rank subgroup modulo the rational torsion. */
sat2(d,g,U,V)={
 my(K=nfinit(g),E=ellinit([0,0,1,0,-7],K),A=apply(z->Mod(z,g),U),B=apply(z->Mod(z,g),V),T=[3,4],R);
 forprime(q=2,7,my(done=0);while(!done,done=1;for(i=0,q,
    my(k=if(i>q/2,i-q,i),P=if(i==q,A,elladd(E,B,ellmul(E,A,k))));
    for(t=0,if(q==3,2,0),if(ellisdivisible(E,elladd(E,P,ellmul(E,T,t)),q,&R),
      if(i==q,A=R,B=R);done=0;print("enlarge|",d,"|",q,"|",i,"|",t);break));if(!done,break))));
 print("basis|",d,"|",g,"|",apply(lift,A),"|",apply(lift,B));
};
