\\ The field basis is 1,w with w^2=-1 at 7.
row7(d,g,A,B)={
 my(p=7,t=ffgen(Mod(1,7)*(x^2+1),'w),R=Vec(polrootsff(t^0*subst(g,y,x))),rr=select(r->r^7==r,R)[1],ss=select(r->r^7!=r,R)[1],rs=[rr,ss,ss^7],L=ellinit([0,-432],t));
 my(co=(a->vector(2,i,lift(polcoef(a.pol,i-1)))),V=List(),depths=List());
 for(j=1,2,my(G=[A,B][j],Z=apply(r->logdigit(G,g,p,t,r,L),rs),e=vecmin(apply(z->z[1],Z)),C=apply(z->if(z[1]==e,z[2],t^0*0),Z));
 if(vecsum(C),error("trace"));listput(V,[co(C[1])[1],co(C[2])[2]]);listput(depths,e));
 my(W=Mat(apply(Col,Vec(V))));if(matsize(W)!=[2,2]||matdet(W)%7==0||depths[1]!=depths[2],error("lattice"));
 my(rows=List());for(i=0,7,my(ij=if(i==7,[1,0],[i,1]),D=W*Col(ij)*Mod(1,7),r=D[1],s=D[2],v=-4*(-1)*s^2*((3*r/2)^2+s^2)^2/27);
 listput(rows,[ij,lift(r),lift(s),if(!s,"deep",if(v==Mod(d,7),"allowed","rejected"))]));
 print([d,apply(co,rs),Vec(depths),Vec(V),Vec(rows)]);
};
{for(i=1,#pts-1,if(pts[i][1]>=181 && pts[i][3]=="A" && pts[i+1][3]=="B",row7(pts[i][1],pts[i][4],pts[i][5..6],pts[i+1][5..6])))}
quit
