/* One common column gap, five rows, and exact characteristic-zero jets. */
z12=Mod(y,y^4-y^2+1); ii=z12^3; om=z12^4;
w=vector(3,j,x*om^(j-1)); Y=vector(3,j,w[j]-1/w[j]); B=vector(3,j,ii*(w[j]+1/w[j]));
rows=[vector(3,j,x^2*(Y[j]^2+2)),vector(3,j,x^2*(1+Y[j])),vector(3,j,x^2*(1-Y[j])),vector(3,j,x^2*(-1+B[j])),vector(3,j,x^2*(-1-B[j]))];
for(i=2,5,for(j=2,3,if(rows[1][1]^3-rows[1][j]^3!=rows[i][1]^3-rows[i][j]^3,error("gap"))));
rect(v)=[v[1]-v[2]-v[4]+v[5],v[1]-v[3]-v[4]+v[6],v[1]-v[2]-v[7]+v[8],v[1]-v[3]-v[7]+v[9]];
flatten(v)=vector(52,i,polcoef(v[1+(i-1)\13],(i-1)%13,x))~;
jet(P)={
 my(J=Mat(vector(45,k,my(m=1+(k-1)\5,v=vector(9,j,if(j==m,3*P[j]^2*x^((k-1)%5),0)));flatten(rect(v)))));
 my(r=matrank(J));if(r!=40,error("characteristic-zero Jacobian rank"));print("Jacobian rank ",r);
};
jet(concat([rows[1],rows[2],rows[3]]));
jet(concat([rows[1],rows[2],rows[4]]));
gcdlist(v)={my(d=0);for(j=1,#v,d=gcd(d,v[j]));d};
homgcd(v,n)=poldegree(gcdlist(v),x)+n-vecmax(apply(q->poldegree(q,x),v));
contact(q,n)={
 my(f=q/gcd(q,deriv(q,x)),un=q,m=0,ret=List());
 while(poldegree(f,x)>0,
   m++;un=un/f;
   my(r=gcd(f,un),ct=poldegree(f,x)-poldegree(r,x));
   if(ct,listput(ret,[m,ct]));f=r
 );
 if(n>poldegree(q,x),listput(ret,[n-poldegree(q,x),1]));
 Vec(ret)
};
P=concat([rows[1],rows[2],rows[3]]);
R=vector(3,i,P[3*i-2]^3); Q=vector(3,i,P[1]^3-P[i]^3);
e2(v)=v[1]*v[2]+v[1]*v[3]+v[2]*v[3];
disc=(e2(Q)-e2(R))^2-4*(vecsum(R)-vecsum(Q))*(vecprod(R)-vecprod(Q));
lines()={
 forperm(3,pp,
   my(v=List());
   for(i=1,3,for(j=i+1,3,listput(v,P[3*i-3+pp[j]]*P[3*j-3+pp[i]])));
   my(t=Vec(v),d=homgcd(t,8),rk=matrank(matrix(9,3,i,j,polcoef(t[j],i-1,x))));
   my(h=gcdlist(t),u=t/h,base=apply(q->subst(q,x,2),u));
   my(delta=disc/h^6,fl=gcd(delta,vecprod(u)),num=poldegree(fl/gcd(fl,deriv(fl,x)),x));
   if(d!=2 || rk!=3 || num!=8 || contact(delta,36)!=[[1,12],[2,12]] || homgcd(vector(2,i,u[i+1]*base[1]-u[1]*base[i+1]),6)!=1,error("line contacts/degree/fibre"));
   print("line ",pp," degree ",8-d," linear span rank ",rk," flex points ",num)
 )
};
lines();
gaps()={
 for(dir=0,1,for(i=1,3,for(j=i+1,3,
   my(aa=vector(3,k,if(dir,P[3*k-3+i],P[3*i-3+k])),bb=vector(3,k,if(dir,P[3*k-3+j],P[3*j-3+k])));
   my(q=aa[1]^3-bb[1]^3,v=vector(3,k,aa[k]*deriv(bb[k],x)-bb[k]*deriv(aa[k],x)));
   my(rk=matrank(matrix(7,3,i,j,polcoef(v[j],i-1,x))));
   print("gap ",[dir,i,j]," (multiplicity,count) ",contact(q,12)," degrees ",vector(3,k,4-homgcd([aa[k],bb[k]],4))," diff rank ",rk)
 )))
};
gaps();
elliptic_contacts()={
 my(G=1,inf=0);
 forperm(3,r,forperm(3,c,for(tr=0,1,
   my(v=matrix(3,3,i,j,if(tr,P[3*c[j]-3+r[i]],P[3*r[i]-3+c[j]])^3));
   my(H=(v[2,1]-v[1,1])/(om-1),T=v[1,1]-H,U=v[1,3]-H);
   my(e1=v[3,1]-v[1,1]-(om^2-1)*H,e2=v[1,2]-H-om*T,e3=H^3+T^3+U^3);
   G=lcm(G,gcdlist([e1,e2,e3]));if(poldegree(e1,x)<12 && poldegree(e2,x)<12 && poldegree(e3,x)<36,inf=1)
 )));
 print("elliptic-model intersections, finite support polynomial degree ",poldegree(G,x)," infinity ",inf);
 if(poldegree(G,x)!=0 || inf,error("elliptic intersection"))
};
elliptic_contacts();
conicgrid(s,t)=concat([vector(3,j,t[j]^2+2*s^2),vector(3,j,s*(s+t[j])),vector(3,j,s*(s-t[j]))]);
root15=Mod(y,y^2+15); col=conicgrid(1,[11,(-11+5*root15)/2,(-11-5*root15)/2]);
if(col[1..9]!=[123,(-123-55*root15)/2,(-123+55*root15)/2,12,(-9+5*root15)/2,(-9-5*root15)/2,-10,(13-5*root15)/2,(13+5*root15)/2],error("column twist"));
val=apply(q->q^3,col);if(#Set(val)!=9 || vecprod(val)==0 || rect(val)!=[0,0,0,0],error("column twist cells"));
gg=conicgrid(7,[11*I,-13*I,2*I]);
small=[49+77*I,-71,49-14*I;49+91*I,49+14*I,-23;94,49-77*I,49-91*I];
if(small!=[gg[4],gg[2],gg[9];gg[8],gg[6],gg[1];gg[3],gg[7],gg[5]],error("Gaussian specialization"));
cubegrid=apply(v->v^3,small);
if(#Set(concat(Vec(cubegrid)))!=9 || vecprod(concat(Vec(cubegrid)))==0,error("Gaussian distinctness"));
for(j=1,3,if(vecsum(cubegrid[j,])!=-1022988 || vecsum(cubegrid[,j])!=-1022988,error("Gaussian sums")));
print("Small Gaussian square, nine distinct cubes, common sum -1022988.");
quit
