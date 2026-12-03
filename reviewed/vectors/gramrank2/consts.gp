\\ Constants of the three open classes: basis heights, regulator (form with <P,P> = hhat(P),
\\ i.e. half of PARI's ellheight), lattice minima, and the thresholds used in REPORT.md.
default(realprecision, 38);
dat = [[68, [-8,24], [16,72]], [181, [12,68], [220/9,3572/27]], [199, [249/4,3955/8], [2041/225,211589/3375]]];
{
for(i=1,3,
  my(d=dat[i][1], A=dat[i][2], B=dat[i][3], E=ellinit([0,0,0,0,16*d]), a, b, c, reg, lb, hmin);
  a = ellheight(E,A)/2; b = ellheight(E,B)/2; c = ellheight(E,A,B)/2;
  reg = a*b-c^2;
  lb = [0.39, 2.18, 4.31][i];            \\ refereed lower bound for points outside {O, +-A}
  hmin = 72^2*lb;                        \\ refereed lower bound for one zero-row cell (zero-axis case)
  print("d=", d, "  hhat(A)=", precision(a,9), " hhat(B)=", precision(b,9), " <A,B>=", precision(c,9), "  Reg=", precision(reg,9));
  print("     lower bound 72^2*b for a zero-row cell: ", precision(hmin,9));
  \\ dichotomy thresholds for a block whose four cells have height <= h: hhat(S) <= 4h
  forvec(v=[[1,3]], my(h=[hmin, 10*hmin, 10^6][v[1]]);
     print("     h=", precision(h,6), ":  4 m00 <= log(16h^2/Reg) = ", precision(log(16*h^2/reg),6), "   2 m_zz' <= ", precision(log(16*h^2/reg),6), "   |n*| <= h/sqrt(Reg) = ", precision(h/sqrt(reg),6)));
);
}
quit
