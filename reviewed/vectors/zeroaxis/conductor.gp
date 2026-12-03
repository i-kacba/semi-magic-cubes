default(nbthreads,1);
read("disc-input.gp");
candidate(D,n)={
  my(u=(n-D/n^2)/3,t2=u+n);
  type(u)=="t_INT" && u>0 && t2>=0 && issquare(t2);
}
{my(real=0,real_bound=0,no_axis=0,no_zero=0,zero_norms=0);
for(i=1,#disc_data,
  my(D=disc_data[i],D0=quaddisc(D),f=sqrtint(D/D0),V=divisors(f),cnt=0);
  if(f^2*D0!=D,error("discriminant conductor"));
  if(D>0, real++; if(f<=27*D0,real_bound++));
  for(j=1,#V, cnt+=candidate(D,V[j])+candidate(D,-V[j]));
  no_axis+=(cnt<3); no_zero+=(cnt==0); zero_norms+=cnt;
);
print("Positive inputs meeting f <= 27 D0: ",real_bound,"/",real);
print("Inputs with fewer than three candidate signed divisors: ",no_axis,"/",#disc_data);
print("Inputs with zero candidates: ",no_zero,"/",#disc_data,", total candidates: ",zero_norms);
}
quit
