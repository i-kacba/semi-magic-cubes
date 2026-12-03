find(d,k)={for(i=1,#data,if(data[i][1]==d && data[i][2]==k,return(i)));error("no row")};
wit(d,k)={for(i=1,#pts,if(pts[i][1]==d && pts[i][2]==k && pts[i][3]=="A",return(pts[i])));error("no point")};
run(d,k,p)={my(r=wit(d,k),t0=getabstime(),res=mypair(d,r[4],[r[5],r[6]],p));
  if(type(res)=="t_STR",print(d,"|",k,"|",p,"|",res);return);
  print(d,"|",k,"|",p,"|e=",res[1],"|N=",res[2],"|depth=",res[3],"|flex allowed=",res[4],"|triple j=",res[5],"|double j=",res[6],"|regular j with a zero mark=",res[7],"|raw=",res[8],"|diag=",res[9],"|survivors=",res[10],"|entries(all tau, all j)=",res[11],"|non-unit entries=",res[12],"|pairs=",res[13],"|killed=",res[14],"|regular trace-zero residues j mod e=",res[17],"|of them in the sextic class=",res[15],"|of them with a rooted mark=",res[16],"|ms=",getabstime()-t0)};
