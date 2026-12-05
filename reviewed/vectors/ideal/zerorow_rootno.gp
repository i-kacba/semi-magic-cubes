\\ Global root number of the Fermat cubic C : y^2 + y = x^3 - 7 over the common cubic line field N of each
\\ direction in ../zerorow/certificates.csv, compared with the certified rank bounds over N.
\\ Parity (for the 3-primary Selmer corank, Dokchitser-Dokchitser) : w = +1 forces even corank, w = -1 odd.
rn(pol) = { my(nf = nfinit(pol), E = ellinit([0,0,1,0,-7], nf)); [ellrootno(E), nf.r1, nf.disc] };
print("-199;1;1;1;1;relative index;", rn(y^3 - 21*y - 24));
print("-188;1;1;1;1;relative index;", rn(y^3 - y^2 - 5*y + 3));
print("-182;1;0;1;1;open;", rn(y^3 - 27*y - 2));
print("-157;1;0;1;1;open;", rn(y^3 - 39*y - 56));
print("-156;1;0;2;0;rank zero;", rn(y^3 - 12*y - 10));
print("-139;1;1;1;1;relative index;", rn(y^3 - 15*y - 19));
print("-118;1;1;1;1;relative index;", rn(y^3 - 21*y - 30));
print("-109;1;0;1;1;open;", rn(y^3 - 15*y - 8));
print("-107;1;1;1;1;open;", rn(y^3 - y^2 - 4*y + 1));
print("-104;1;1;1;1;relative index;", rn(y^3 - 9*y - 2));
print("-87;1;0;2;0;rank zero;", rn(y^3 - 12*y - 13));
print("-83;1;1;1;1;relative index;", rn(y^3 - 9*y - 5));
print("-59;1;1;1;1;relative index;", rn(y^3 - 9*y - 7));
print("-38;1;1;1;1;relative index;", rn(y^3 - 18*y - 16));
print("-31;1;1;1;1;maximal exponent;", rn(y^3 - 6*y - 1));
print("-29;1;1;1;1;relative index;", rn(y^3 - 15*y - 6));
print("-23;1;1;1;1;open;", rn(y^3 - 6*y - 3));
print("29;1;1;1;1;relative index;", rn(y^3 - y^2 + 2*y + 1));
print("33;1;1;1;1;open;", rn(y^3 + 6*y - 1));
print("60;1;1;1;1;relative index;", rn(y^3 - 3*y - 8));
print("68;1;0;2;0;rank zero;", rn(y^3 + 6*y - 6));
print("68;2;1;1;1;open;", rn(y^3 - y^2 + y - 3));
print("68;3;0;0;0;rank zero;", rn(y^3 + 3*y - 8));
print("68;4;1;2;2;open;", rn(y^3 - 6*y - 10));
print("74;1;1;1;1;relative index;", rn(y^3 - y^2 + 9*y + 3));
print("82;1;0;0;0;rank zero;", rn(y^3 - y^2 - 12));
print("83;1;1;1;1;relative index;", rn(y^3 - y^2 - 6));
print("96;1;1;1;1;open;", rn(y^3 - 3*y - 10));
print("105;1;1;1;1;relative index;", rn(y^3 - 12*y - 19));
print("109;1;0;0;0;rank zero;", rn(y^3 - y^2 - 2*y - 3));
print("117;1;1;1;1;relative index;", rn(y^3 + 9*y - 3));
print("117;2;1;1;1;relative index;", rn(y^3 - 9*y - 15));
print("117;3;0;0;0;rank zero;", rn(y^3 + 3*y - 3));
print("117;4;1;1;1;relative index;", rn(y^3 - 9*y - 24));
print("137;1;1;1;1;relative index;", rn(y^3 - y^2 + 5*y - 2));
print("148;1;0;0;0;rank zero;", rn(y^3 + 3*y - 12));
print("172;1;0;0;0;rank zero;", rn(y^3 - y^2 + y - 9));
print("173;1;0;1;1;open;", rn(y^3 - y^2 - 4*y + 7));
print("181;1;1;2;2;open;", rn(y^3 - y^2 + 2*y - 5));
print("182;1;0;1;1;open;", rn(y^3 - y^2 + 13*y - 9));
print("199;1;1;2;2;open;", rn(y^3 - y^2 + 13*y + 3));
quit
