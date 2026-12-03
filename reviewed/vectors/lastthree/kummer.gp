cases=[[68,[[-8,24],[16,72]]],[181,[[12,68],[220/9,3572/27]]],[199,[[249/4,3955/8],[2041/225,211589/3375]]]];
{foreach(cases,w,my(d=w[1],P=w[2],s=Mod(y,y^2-16*d),A=P[1][2]+s,B=P[2][2]+s,r=[A,B,A*B,A*B^2],n=[P[1][1],P[2][1],P[1][1]*P[2][1],P[1][1]*P[2][1]^2],roots=vector(4,i,#nfroots(,x^3-3*n[i]*x-trace(r[i]))>0));
 if(roots!=if(d==68,[0,0,0,0],[0,0,1,0]),error("class basis"));
 print([d,roots]));}
quit
