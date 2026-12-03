{foreach([[-23,1,151],[68,2,463]],w,my(r=select(v->v[1]==w[1] && v[2]==w[2] && v[3]=="A",pts)[1],C=mypair(w[1],r[4],r[5..6],w[3]));
 if(C[4] || #C[6] || #C[10] || C[8]!=C[9] || C[15]!=C[16],error("rank-one control"));
 print([w,C[1],C[7],C[8],C[9],C[10],C[15],C[16]]));}
quit
