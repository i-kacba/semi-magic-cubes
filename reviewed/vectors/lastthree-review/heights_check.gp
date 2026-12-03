\\ Referee: canonical heights with PARI (ellheight = 2 * the report's normalisation), basis index, classes.
default(nbthreads,1); default(realprecision,38);
cases=[[68,[[-8,24],[16,72]]],[181,[[12,68],[220/9,3572/27]]],[199,[[249/4,3955/8],[2041/225,211589/3375]]]];
{foreach(cases,w,my(d=w[1],P=w[2],E=ellinit([0,16*d]),A=P[1],B=P[2]);
  if(!ellisoncurve(E,A)||!ellisoncurve(E,B),error("curve"));
  my(a=ellheight(E,A)/2,b=ellheight(E,B)/2,s=ellheight(E,elladd(E,A,B))/2,h=(s-a-b)/2);
  print("d=",d," torsion=",elltors(E)[1]," hA=",precision(a,9)," hB=",precision(b,9)," <A,B>=",precision(h,9)," (a+b)/4=",precision((a+b)/4,9)," reg(half-norm)=",precision(a*b-h^2,9));
  \\ independent generators from ellrank, and index of <A,B> in <generators>
  my(R=ellrank(E),G=R[4]);
  print("   ellrank bounds ",R[1..3]," generators ",G);
  if(#G==2,my(M=ellheightmatrix(E,G)/2,rg=matdet(M));print("   regulator of ellrank generators ",precision(rg,9)," ratio sqrt = index ",precision(sqrt((a*b-h^2)/rg),9)));
  my(S=ellsaturation(E,[A,B],200));print("   ellsaturation(.,200) returns ",S, " same lattice: ",precision(matdet(ellheightmatrix(E,S))/4/(a*b-h^2),9));
  \\ shortest vectors of the form a m^2+2hmn+b n^2
  my(L=List());for(m=-6,6,for(n=0,6,if((n>0||m>0),listput(L,[a*m^2+2*h*m*n+b*n^2,m,n]))));L=vecsort(Vec(L),1);
  print("   five smallest heights (value,m,n): ",apply(v->[precision(v[1],6),v[2],v[3]],L[1..5]));
)}
quit
