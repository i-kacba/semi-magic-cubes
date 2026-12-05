/* Select the class-group character by its splitting data, then use cm.gp's
   Fourier primitive and exact recognition in the target cubic field. */
an=ellan(EE,60000);
forms(D,g)={
 my(Q=quadclassunit(D),ord=Q.cyc,gen=Q.gen,sub=select(i->ord[i]%3==0,[1..#ord]),h=#sub);
 if(!h || Q.no>1800,return([]));
 my(F0=Qfb(1,D%2,(D%4-D)/4),V=List(),ex=Map(),chars=List());
 forvec(w=vector(#ord,i,[0,ord[i]-1]),
   my(F=F0);for(i=1,#ord,F=qfbcomp(F,qfbpow(gen[i],w[i])));
   F=qfbred(F);my(v=apply(i->w[i]%3,sub));mapput(ex,Vec(F),v);listput(V,[Vec(F),v]));
 forvec(w=vector(h,i,[0,2]),
   if(w!=vector(h) && select(z->z!=0,w)[1]==1,listput(chars,w)));
 chars=Vec(chars);
 forprime(p=5,211,
   if(#chars<=1,break);
   if(poldisc(g)%p && kronecker(D,p)==1,
     my(v=mapget(ex,Vec(qfbred(qfbprimeform(D,p)))),split=(#polrootsmod(g,p)==3));
     chars=select(w->(sum(i=1,h,v[i]*w[i])%3==0)==split,chars)));
 [Vec(V),chars]
};
cmextra(row,fielddisc,maxq)={
 my(d=row[1],g=polredabs(row[3]),D0=quaddisc(-3*d),f);
 if(!issquare(fielddisc/D0,&f),error("nonintegral relative conductor"));
 my(r=polrootsreal(g)[1],K=nfinit(g),EK=ellinit([0,0,1,0,-7],K),om=EE.omega[1]);
 for(factoridx=1,3,
   my(D=D0*(f*[1,3,9][factoridx])^2,Bs=select(b->(b*b-D)%108==0,[0..53]));if(!#Bs,next);
   my(Fs=forms(D,g));if(!#Fs || !#Fs[2],next);
   for(h=1,#Bs,
     my(B0=Bs[h],terms=List(),fitted=1);
     for(fi=1,#Fs[1],
       my(F=Fs[1][fi][1],a=F[1],b=F[2],c=F[3]);
       if(a%3==0,if(c%3,a=F[3];b=-F[2],a=F[1]+F[2]+F[3];b=F[2]+2*F[3]));
       if(a%3==0 || (b-B0)%2,error("form"));
       b+=2*a*lift(Mod((B0-b)/2,27)/a);
       if((b*b-D)%(108*a),error("cyclic chart"));
       my(q=exp(2*Pi*I*(-b+sqrt(D+0.*I))/(54*a)),n=ceil(-270/log(abs(q))),z=0);
       if(n>#an,fitted=0;break);
       forstep(i=n,1,-1,z=(z+an[i]/i)*q);listput(terms,z));
     if(!fitted,next);
     for(chi=1,#Fs[2],
       my(V=vector(3),w=Fs[2][chi]);
       for(j=1,#terms,my(v=Fs[1][j][2],i=sum(k=1,#w,w[k]*v[k])%3+1);V[i]+=terms[j]);
       for(i=1,3,for(q=1,maxq,for(j=0,q-1,
         my(t=(2*real(V[i])+j*om)/q,P=ellztopoint(EE,t));
         if(#P!=2 || abs(real(P[1]))>10^22,next);
         my(X=recognize(real(P[1]),r,g));
         if(#X,my(R=nfroots(K,x^2+x+7-X[1]^3));if(#R,
           my(G=[X[1],R[1]]);
           if(ellisoncurve(EK,G)&&ellmul(EK,G,18)!=[0],
             print("cm|",d,"|",[D,B0,w,i,q,j],"|",apply(lift,G));return())));
       ))));
   ));
 print("miss|",d)
};
