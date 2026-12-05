\\ Primitive form of the Gaussian-integer square found in gaussian_square_1.gp, with a self-contained exact check.
ggcd(x,y) = { while(y!=0, my(q=round(x/y)); [x,y]=[y,x-q*y]); x };
R = [7589138, -3285109 - 5182320*I, -4304029 + 5182320*I; -2963635 - 5059600*I, 205124 + 3201080*I, -4384846 + 2967320*I; -1798603 + 5798800*I, -4967362 - 2461880*I, -377392 - 2228120*I];
g = 0; for(i=1,3,for(j=1,3, g = ggcd(g, R[i,j])));
C = R/g;
print("common Gaussian factor: ", g, "  norm ", norm(g));
print("primitive root grid c_ij (additive grid M_ij = c_ij^3 = P_i - Q_j):"); for(i=1,3, print(C[i,]));
M = matrix(3,3,i,j, C[i,j]^3);
ok=1; for(i=1,3,for(k=i+1,3,for(j=1,3,for(l=j+1,3, if(M[i,j]-M[i,l]-M[k,j]+M[k,l]!=0, ok=0)))));
print("additive grid exactly: ", ok);
Ar = matrix(3,3,r,s, C[(1+(r-1)+2*(s-1))%3+1, ((r-1)+(s-1))%3+1]);
print("semi-magic square, roots:"); for(r=1,3, print(Ar[r,]));
A = matrix(3,3,r,s, Ar[r,s]^3);
print("row sums:    ", vector(3,r, A[r,1]+A[r,2]+A[r,3]));
print("column sums: ", vector(3,s, A[1,s]+A[2,s]+A[3,s]));
print("nine cubes distinct: ", #Set(concat(Vec(A)))==9, "; all nonzero: ", !setsearch(Set(concat(Vec(A))),0));
print("norms of the nine roots: ", apply(norm, concat(Vec(Ar))));
quit
