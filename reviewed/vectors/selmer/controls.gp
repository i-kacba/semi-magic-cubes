/* Reconstruct the genuine cubic point of each signed line in the input grid. */
preff(P,t,n)={if(#P==1,return([0]));my(rs=polrootsff(t^0*(x^3-P[1]*x^2+64)));
 for(i=1,#rs,my(a=rs[i],b);if(a^n!=a || !issquare(a^3+16,&b) || b^n!=b,next);for(j=1,2,my(Q=[a,(-1)^j*b]);if(phi(Q,16,1)==P,return(Q))));[]};
controlsel(v,p)={my(a=v[5],b=v[6],c=v[7],D=(a^3+b^3-c^3)^2-4*a^3*b^3,d=D/p^valuation(D,p),F=c^3*(x^3+1)-(a*x+b)^3,red=polredabs(F,1),g0=subst(red[1],x,y));
 if(poldisc(g0)%p==0 || valuation(D,p)%6,return());
 my(r=Mod(subst(lift(red[2]),x,y),g0),s=-(a*r+b)/c,X=-12*s/(r+1),Y=-36*(r-1)/(r+1),K=nfinit(g0),pv=idealprimedec(K,p),f=vecmax(apply(v->v.f,pv)),t=ffgen([p,f],'a),E=ellinit([0,-432],t),roots=Vec(polrootsff(t^0*subst(g0,y,x))));
 if(f==2,roots=concat(select(a->a^p==a,roots),select(a->a^p!=a,roots)));
 my(W=vector(3,i,[0]),ids=List(),labs=List(),cv=List(),sizes=List(),wr=lift(polrootsmod(x^2+x+1,p)[1]),tab=List(),goodplus=1,T=[12*t^0,36*t^0]);
 for(i=1,#pv,my(v=pv[i],n=p^v.f,u=lift(nfbasistoalg(K,v.gen[2])),ix=select(i->subst(u,y,roots[i])==0,vector(3,j,j))[1],q=pointred(K,v,[X,Y]),P=[0],s0=nfmodpr(K,Mod(y,g0),v),emb=ffembed(s0,t),sr=ffmap(emb,s0));
   if(#q==2,P=ffmap(emb,q));while(sr!=roots[ix],sr=sr^p;P=frob(P,p));
   my(yroot=sr,Q=P);for(j=1,v.f,W[select(k->roots[k]==yroot,[1,2,3])[1]]=Q;Q=frob(Q,p);yroot=yroot^p);
   my(rr=select(r->r^n==r,Vec(polrootsff(t^0*(x^3-432)))));for(j=1,#rr,listput(ids,ix);listput(labs,rr[j]);listput(cv,lchar(P,rr[j],n));listput(sizes,n));
   my(ch=dchar(P,-432,wr*t^0,n),plus=preff(P,t,n));if((ch==0)!=(#plus>0),error("control fibre"));
   if(!#plus,goodplus=0);listput(tab,[ix,n,[ch],[if(#plus,dchar(plus,16,wr*t^0,n),0)],dchar(T,-432,wr*t^0,n)]));
 if(elladd(E,W[1],elladd(E,W[2],W[3]))!=[0] || !physical(W,d,p),error("lost actual line"));
 my(mask=screentwo(d,p,f,t,E,ids,labs,cv,sizes,1));if(!bittest(mask[2][1],0),error("actual 2 class"));
 my(bs=if(goodplus,[[0,[1]],[1,[1]]],[[0,[1]]]),row=row3(d,p,[0,wr,f,t,Vec(tab)],bs,vector(#bs)));
 if(vecmin(apply(z->bittest(z,0),row[2]))!=1,error("actual 3 class"));
 ctrl[1]++;ctrl[2]+=goodplus;ctrl[2+f]++;
};
for(j=1,2,my(p=[7,13][j]);ctrl=vector(5);for(i=1,#inputs,controlsel(inputs[i],p));print(p,"|",ctrl));
quit
