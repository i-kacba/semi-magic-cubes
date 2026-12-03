{for(i=1,#pts,if((pts[i][1]==181 || pts[i][1]==199) && pts[i][3]=="B",my(g=pts[i][4],L=ellinit([0,-432],7),r=polrootsmod(g,7)[1],b=[4*subst(pts[i][5],y,r),8*subst(pts[i][6],y,r)+4]);print([pts[i][1],lift(b),lift(ellmul(L,b,7))])));}
quit
