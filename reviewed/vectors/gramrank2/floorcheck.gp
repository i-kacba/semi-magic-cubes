\\ Sanity check of the local depth statements used as floors (Theorem 5), on constructed
\\ one-pole lines: a = zeta*b mod p^3, c = p^2*u  (pole at c of depth 1, others integral).
\\ depth_p(Q) = -v_p(x(Q))/2 on y^2 = x^3 + 16 D  (p >= 5, p not dividing the 6th-power-free part).
default(parisize, 400000000);
Dd(a,b,c) = (a^3-b^3-c^3)^2-4*b^3*c^3;
dep(E,Q,p,sh) = if(Q==[0], oo, max(0, sh-valuation(Q[1],p)/2));  \\ depth on the model with p^6 removed
chk(a,b,c,p,ty) = {
  my(D=Dd(a,b,c), E=ellinit([0,0,0,0,16*D]), Pa, Pb, Pc, S, W2, W1, s6=valuation(D,p));
  Pa=[4*b*c,4*(a^3-b^3-c^3)]; Pb=[4*c*a,4*(b^3-c^3-a^3)]; Pc=[4*a*b,4*(c^3-a^3-b^3)];
  \\ rescale to the model where p^6 is removed: depth shifts by v_p(D)/6 (uniformly)
  my(sh = s6/6);
  S = elladd(E,Pa,Pb); W2 = ellsub(E,S,ellmul(E,Pc,2)); W1 = ellsub(E,S,Pc);
  print(ty, " p=",p,"  v_p(D)/6=",sh,"  depths: Pa ",dep(E,Pa,p,sh)," Pb ",dep(E,Pb,p,sh)," Pc ",dep(E,Pc,p,sh),
        " | Pa+Pb ",dep(E,S,p,sh)," | Pa+Pb-Pc ",dep(E,W1,p,sh)," | Pa+Pb-2Pc ",dep(E,W2,p,sh));
};
setrand(11);
{
forprime(p=1000,1060,
  my(b=random(10^6)+10^5, a=b+p^3*(random(50)+1), c=p^2*(random(50)+1));
  if(gcd(a,gcd(b,c))==1, chk(a,b,c,p,"type 1 ")));
}
quit
