\\ Section 1 identities with s^2 -> D done by substpol (variable-priority safe)
A=a^3; B=b^3; C=c^3; n=a*b^2*c;
Dl=(A+B-C)^2-4*A*B;
red(e)=substpol(e, s^2, Dl);
z2=(A+B-C+s)/2; z0=(B+C-A+s)/2; z0b=(B+C-A-s)/2;
mu=red(z2*z0b);
trmu=2*polcoef(mu,0,s); normmu=red(mu*subst(mu,s,-s));
print("Tr mu - (B(C+A)-(C-A)^2) = ", trmu-(B*(C+A)-(C-A)^2));
print("N mu - n^3 = ", normmu-n^3, "   N z2 - AB = ", red(z2*subst(z2,s,-s))-A*B, "   N z0 - BC = ", red(z0*z0b)-B*C);
f=c^3*(t^3+1)-(a*t+b)^3;
g=subst(f,t,(c*T+a^2*b)/(C-A))*(C-A)^2;
print("(C-A)^2 f(t(T)) - C*(T^3-3nT-Tr mu) = ", simplify(g-C*(T^3-3*n*T-trmu)));
print("A=C: mu - (ab)^3 = ", red(subst(mu,c,a)) - (a*b)^3);
\\ z2 - B = -conj z0  (section 2, side ratios)
print("z2 - B + conj z0 = ", z2 - B + z0b);
quit
