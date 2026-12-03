B = 784;
psi3(x) = 3*x^4 + 12*B*x;
phi3(x) = x^9 - 96*B*x^6 + 48*B^2*x^3 + 64*B^3;
\\ check tripling formula on G = (-7,21): x(3G) = 73*17/19^2
E = ellinit([0,0,0,0,B]); P3 = ellmul(E, [-7,21], 3); print(P3[1] == phi3(-7)/psi3(-7)^2);
a = g1^3 + g2^3 - 3*g1*g2^2; b = 3*g1^2*g2 - 3*g1*g2^2; N = g1^2 - g1*g2 + g2^2;
xq = g1^2 - g1*g2;
F = 9*N^2*phi3(xq) + (a+b)*(2*b-a)*psi3(xq)^2;
C = g1*g2*(g1-g2) - 56;
dr = divrem(F, C, g1); print("remainder: ", dr[2]);
Q = dr[1]; print("cofactor terms: ", #Strprintf("%s", Q), " chars");
write("cofactor.txt", Q);
\\ check: is Q polynomial (no denominators)?
print(type(Q), " ", denominator(content(Q)));
