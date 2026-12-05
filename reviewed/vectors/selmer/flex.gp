/* A trace-zero direction producing the identity disk at every archived prime. */
flexcert(d,p,f)={
 if(f==3,my(t=ffgen([p,3],'a),tr=z->z+z^p+z^(p^2),a=t-tr(t)/3,b=t^2-tr(t^2)/3);
  for(i=0,p,my(c=if(i==p,a,i*a+b),u=c^p,v=u^p,D=-((c-u)*(u-v)*(v-c))^2/27);
   if(!D || tr(c)!=0,error("trace basis"));
   if((D/d)^((p-1)/6)==1,my(j=0);while(j<p && D!=j,j++);if(j==p,error("nonrational unit"));return([if(i==p,[1,0],[i,1]),j])));error("missing inert direction"));
 my(h=1);if(f==2,while(kronecker(h,p)!=-1,h++));
 my(u=Mod(d,p)/(-12*h));if(!issquare(u),error("resolvent squareclass"));
 my(b=lift(sqrt(u)));if(Mod(-12*h*b^2-d,p)!=0,error("deeper digit"));[[h,b],lift(Mod(d,p))]
};
