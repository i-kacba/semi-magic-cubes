\\ Independent check of the nonsplit rational quartic of ../special/REPORT.md section 13.
\\ Nine quartic polynomials over Q(sqrt(-15)) whose cubes form an additive grid M_ij = P_i - Q_j.
a = Mod(y, 3*y^2+3*y+2); ab = -1-a;
p0 = 86*t^4-52*t^3+54*t^2-8*t+1;
p1 = 55*t^4-60*t^3+5*t;
p2 = (77*t^4+136*t^3-42*t^2-11*t+2)/3;
v0(b) = (40*b-23)*t^4-(148*b+48)*t^3+(42*b-6)*t^2-(16*b+4)*t+b;
v1(b) = (-110*b-22)*t^4+(32*b+35)*t^3-(3*b+12)*t^2-(b+2)*t+b+1;
v2(b) = (110*b+308/3)*t^4-(32*b+149/3)*t^3+(3*b-2)*t^2+(b+10/3)*t-b-1/3;
R = [p0, v0(a), v0(ab); p1, v1(a), v1(ab); p2, v2(a), v2(ab)];
M = matrix(3,3,i,j, R[i,j]^3);
\\ additive grid: every 2x2 rectangle M[i,j] - M[i,l] - M[k,j] + M[k,l] vanishes identically
bad = 0;
for(i=1,3, for(k=i+1,3, for(j=1,3, for(l=j+1,3, if(M[i,j]-M[i,l]-M[k,j]+M[k,l] != 0, bad++)))));
print("rectangle identities violated: ", bad, " of 9");
\\ semi-magic arrangement: rows and columns of A are the transversals of M; all six sums agree
S = vector(6); n=0; forperm(3, s, n++; S[n] = M[1,s[1]]+M[2,s[2]]+M[3,s[3]]);
print("six transversal sums equal: ", #Set(S)==1);
\\ values at t = 2: distinct and nonzero
V = Set(concat(Vec(subst(M,t,2))));
print("distinct nonzero values at t=2: ", #V, "  zero present: ", setsearch(V,0)!=0);
\\ descent identity: (1-10t)^4 P((1-t)/(1-10t)) = 81 * conj(P)(t), with columns 2,3 swapped by conjugation
ok = 1;
tw(f) = (1-10*t)^4*subst(f, t, (1-t)/(1-10*t));
for(i=1,3, if(tw(R[i,1]) != 81*R[i,1], ok=0); if(tw(R[i,2]) != 81*R[i,3], ok=0); if(tw(R[i,3]) != 81*R[i,2], ok=0));
print("descent identity holds: ", ok);
quit
