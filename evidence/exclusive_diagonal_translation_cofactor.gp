\\ Exploration for ExclusiveDiagonalTranslation.lean: finds the linear_combination cofactors (Lean re-checks them).
F = t^3 - v^3 - 56*w^3;
third(P, N) = { my(Dp = P[1]*3*N[1]^2 - P[2]*3*N[2]^2 - P[3]*168*N[3]^2,
  En = N[1]*3*P[1]^2 - N[2]*3*P[2]^2 - N[3]*168*P[3]^2);
  [Dp*P[1] - En*N[1], Dp*P[2] - En*N[2], Dp*P[3] - En*N[3]] };
neg(M) = [-M[2], -M[1], M[3]];
ev3(f, Q) = substvec(f, [t,v,w], Q);
zz = Mod(z, z^2+z+1);
P = [t, v, w];
for (k = 1, 2, { N = if(k == 1, [4,2,1], [-2,-4,1]); yN = if(k == 1, 36, -36);
  R = neg(third(P, N)) / 6;
  print("N=", N, " R=", R);
  print("  F(R) rem: ", divrem(ev3(F, R), F, t)[2], "  quotient: ", divrem(ev3(F, R), F, t)[1]);
  PE = ((t^3+v^3-2*yN*w^3)^2 - 4*(t*v-8*w^2)^2*(t*v+8*w^2))*R[3]^2 - 4*w^2*(t*v-8*w^2)^2*R[1]*R[2];
  dE = divrem(PE, F, t); print("  E rem: ", dE[2]); write(Str("cofE", k, ".txt"), dE[1]);
  nN = [-N[2], -N[1], N[3]]; Tp = [zz, 1, 0];
  lA = matdet([t, v, w; nN[1], nN[2], nN[3]; Tp[1], Tp[2], Tp[3]]);
  X3 = third(Tp, nN); TmN = neg(X3);
  lB = matdet([t, v, w; 1, 1, 0; TmN[1], TmN[2], TmN[3]]);
  print("  lA=", lift(lA), "  lB=", lift(lB));
  XR = R[1] - zz*R[2]; AR = R[1] - R[2]; XP = t - zz*v; AP = t - v;
  s = [73,17,19];
  c = ev3(XR*AP*lA^3, s) / ev3(XP*AR*lB^3, s);
  print("  c=", c);
  D = XR*AP*lA^3 - c*XP*AR*lB^3;
  dK = divrem(D, F, t); print("  K rem: ", dK[2]);
  write(Str("cofK", k, ".txt"), lift(dK[1]));
  \\ cofactor for z^2+z+1 after lifting
  D2 = lift(XR*AP*lA^3) - lift(c)*lift(XP*AR*lB^3) - lift(dK[1])*F;
  dz = divrem(D2, z^2+z+1, z); print("  z rem: ", dz[2]); write(Str("cofZ", k, ".txt"), dz[1]);
});

tR1 = 4*t^2 - 8*t*v + 28*v*w - 56*w^2; vR1 = 2*t*v + 28*t*w - 4*v^2 - 112*w^2; wR1 = -2*t^2 + 8*t*w + v^2 - 2*v*w;
lA1 = -t + z*v + (4*z - 2)*w; lB1 = (-6*z - 18)*t + (6*z + 18)*v + 84*z*w;
cK = read("cofK1.txt");
D = 10584*(tR1 - z*vR1)*(t - v)*lA1^3 - (3*z + 1)*(t - z*v)*(tR1 - vR1)*lB1^3 - 10584*cK*F;
dz = divrem(D, z^2 + z + 1, z); print("rem: ", dz[2]);
print("den K: ", denominator(content(10584*cK)), " den Z: ", denominator(content(dz[1])));
write("cofK1s.txt", 10584*cK); write("cofZ1s.txt", dz[1]);
\\ qF for H_R and the E cofactor
print("qF: ", divrem(substvec(F, [t,v,w], [tR1,vR1,wR1]), F, t)[1]);
