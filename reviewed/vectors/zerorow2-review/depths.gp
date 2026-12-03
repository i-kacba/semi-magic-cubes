find(d,k)={for(i=1,#data,if(data[i][1]==d && data[i][2]==k,return(i)));error("no row")};
wit(d,k)={for(i=1,#pts,if(pts[i][1]==d && pts[i][2]==k && pts[i][3]=="A",return(pts[i])));error("no point")};
setup(d,k,p,prec)={my(r=wit(d,k),g=r[4],rs=polrootspadic(g,p,prec));
  my(G=vector(3,i,[4*subst(r[5],y,rs[i]),8*subst(r[6],y,rs[i])+4]),Ep=ellinit([0,-432],p));
  my(N=lcm(apply(P->ellorder(Ep,redpt(P,p)),G)),zz=apply(P->-P[1]/P[2],apply(P->ellmul(EQ,P,N),G)));
  [N,apply(z->valuation(z,p),zz),ellgroup(Ep)]};
foreach([[-182,1,1483],[-182,1,74257],[-107,1,2179],[-23,1,151],[33,1,907],[96,1,1123],[-157,1,1483],[68,2,463],[173,1,367],[182,1,367]],v,my(s=setup(v[1],v[2],v[3],40));print("depths|",v[1],"|p=",v[3],"|p mod 3=",v[3]%3,"|N=",s[1],"|group C(F_p)=",s[3],"|v_p(z([N]G)) in the three embeddings=",s[2]));
quit
