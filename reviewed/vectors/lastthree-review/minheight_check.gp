\\ Referee: (1) all points with H(t) <= 2^m, t=x^3/(16d); (2) the inequality h(t)/6-0.62 <= hhat <= h(t)/6+0.37 on samples.
default(nbthreads,1); default(realprecision,38);
ht(t)=log(max(abs(numerator(t)),denominator(t)));
cases=[[68,22/100,8,[[-8,24],[16,72]]],[181,93/100,14,[[12,68],[220/9,3572/27]]],[199,28/10,30,[[249/4,3955/8],[2041/225,211589/3375]]]];
{foreach(cases,w,my(d=w[1],L=w[2],m=w[3],P=w[4],k=16*d,E=ellinit([0,k]),N=2^m,found=List());
  if(6*(L+62/100)>=m*log(2),error("cut"));
  for(b=1,sqrtnint(N,6),my(amax=sqrtnint(k*N,3));for(a=-amax,amax,if(gcd(a,b)>1,next);
    my(v=a^3+k*b^6,y);if(v<0||!issquare(v,&y),next);my(x=a/b^2,t=x^3/k);if(max(abs(numerator(t)),denominator(t))>N,next);
    listput(found,[x,y/b^3,ellheight(E,[x,y/b^3])/2])));
  print("d=",d," L=",L," points with H(t)<=2^",m,": ",apply(v->[v[1],v[2],precision(v[3],6)],Vec(found)));
  print("   all have hhat > L: ",vecmin(apply(v->v[3],Vec(found)))>L);
  \\ sample inequality
  my(lo=10.,hi=-10.);for(i=-7,7,for(j=-7,7,if(i==0&&j==0,next);my(Q=elladd(E,ellmul(E,P[1],i),ellmul(E,P[2],j)),e=ellheight(E,Q)/2-ht(Q[1]^3/k)/6);lo=min(lo,e);hi=max(hi,e)));
  print("   hhat-h(t)/6 over 224 points: min ",precision(lo,6)," max ",precision(hi,6)," (claimed range [-0.62,0.37])");
)}
quit
