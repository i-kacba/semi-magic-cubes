default(nbthreads,1);
default(realprecision,40);
E=ellinit([0,0,1,0,-7]);
v=msfromell(E,1); print("L(E,1) divided by real period: ",mseval(v[1],v[2],[oo,0]));
for(i=1,2,m=2^i;E=ellinit([0,0,0,0,-432*m^2]); print("twist ",m," rank bounds: ",ellrank(E)[1..2]));
f=1000*(x^3+1)-(x+9)^3;g=x^3-27*x+270;
print("(1,9,10), coincident line and cell fields: ",polredabs(f)," ",polredabs(g)," ",nfisisom(f,g));
v=polredabs(1728*(x^3+1)-(3*x+11)^3,1);r=v[2];z=-(3*r+11)/12;
P=[-3*z/(r+1),(-9*(r-1)/(r+1)-1)/2];E=ellinit([0,0,1,0,-7],nfinit(v[1]));
print("absolute doubled height: ",ellheight(E,P)/3);
{for(k=1,4, R=ellmul(E,P,2^k); u=charpoly(R[1],y); V=polroots(u); den=lcm(vector(4,j,denominator(polcoeff(u,j-1))));
 print("naive height limit term ",k,": ",(log(den)+sum(i=1,3,log(max(1,abs(V[i])))))/(3*4^k)));}
quit
