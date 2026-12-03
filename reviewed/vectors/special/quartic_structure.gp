/* Match the intrinsic conic and its quadratic embedding to the section 13 grid. */
a=Mod(y,3*y^2+3*y+2);
p0=86*x^4-52*x^3+54*x^2-8*x+1;
p1=55*x^4-60*x^3+5*x;
p2=(77*x^4+136*x^3-42*x^2-11*x+2)/3;
v0(b)=(40*b-23)*x^4+(-148*b-48)*x^3+(42*b-6)*x^2+(-16*b-4)*x+b;
v1(b)=(-110*b-22)*x^4+(32*b+35)*x^3+(-3*b-12)*x^2+(-b-2)*x+b+1;
v2(b)=(110*b+308/3)*x^4+(-32*b-149/3)*x^3+(3*b-2)*x^2+(b+10/3)*x-b-1/3;
P=[p0,v0(a),v0(-1-a),p1,v1(a),v1(-1-a),p2,v2(a),v2(-1-a)];
s=vecsum(P[4..6])/3; Y=vector(3,j,P[3+j]-s);
if(vecsum(P[1..3]) || vecsum(Y),error("row sums"));
if(Y[1]*Y[2]+Y[2]*Y[3]+Y[3]*Y[1]!=3*s^2,error("conic"));
for(j=1,3,if(P[6+j]!=s-Y[j] || s*P[j]!=Y[j]^2+2*s^2,error("quadratic reconstruction")));
print("All linear, conic and reconstructed top coordinates of section 13 verified.");
quit
