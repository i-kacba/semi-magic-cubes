\\ Referee experiment for the question beyond the report: rational lines (any sextic class) whose zero-class
\\ mark is divisible by 2 or 3 in E_d(Q), d not a square and -3d not a square. Such a mark is congruent to O
\\ modulo 2 or 3 without being O.
\\ Tests: P=2Q iff x^4-4*xP*x^3-8k*x-4k*xP has a rational root (k=16d);
\\        P=phihat(W), W=(12n,36nt) on Y^2=X^3-432d, and P in 3E(Q) iff the class of W vanishes, i.e. T^3-36nT-72nt has a rational root.
default(nbthreads,1);
sfree6(D)={my(f=factor(abs(D)),v=1);for(i=1,matsize(f)[1],v*=f[i,1]^(f[i,2]\6));[D/v^6,v]};
{my(H=40,cnt=0,c2=0,c3=0,c6=0,ex=List());
 for(a=-H,H,if(a==0,next);for(b=a+1,H,if(b==0,next);for(c=b+1,H,if(c==0||gcd([a,b,c])>1,next);
   if(lex([a,b,c],[-c,-b,-a])>0,next);
   my(A=a^3,B=b^3,C=c^3,D=(A+B-C)^2-4*A*B);if(D==0,next);
   my(w=sfree6(D),d=w[1],v=w[2],n=[a,b,c]/v,q=apply(z->z^3,n),k=16*d);
   if(issquare(d)||issquare(-3*d),next);
   for(i=1,3,my(u=n[i%3+1]*n[(i+1)%3+1],l=2*q[i]-vecsum(q),r=nfroots(,T^3-3*u*T-l));
     if(#r==0,next);
     cnt++;my(t=r[1],m=t^2-u,xP=4*u);
     if(m^2*(4*m-3*t^2)!=d||(36*m*t)^2!=(12*m)^3-432*d,error("zero mark identities"));
     my(d2=#nfroots(,x^4-4*xP*x^3-8*k*x-4*k*xP)>0,d3=#nfroots(,T^3-36*m*T-72*m*t)>0);
     if(d2,c2++);if(d3,c3++);if(d2&&d3,c6++);
     if((d2||d3)&&#ex<10,listput(ex,[[a,b,c],"d",d,"v",v,"mark",[4*u,4*l],"divisible by",if(d2,2,1)*if(d3,3,1)]))))));
 print("lines up to height ",H,": zero-class marks ",cnt,"; divisible by 2: ",c2,"; by 3: ",c3,"; by 6: ",c6);
 foreach(ex,e,print(e));}
quit
