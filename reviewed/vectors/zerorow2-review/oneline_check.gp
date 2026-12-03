\\ Referee check 2: the seven one-line rows, recomputed with the previous referee's independently written
\\ sieve (../zerorow-review/mysieve.gp: all lines of P^2(F_p), EDS logarithm) fed with the new witnesses.
find(d,k)={for(i=1,#data,if(data[i][1]==d && data[i][2]==k,return(i)));error("no row")};
wit(d,k)={for(i=1,#pts,if(pts[i][1]==d && pts[i][2]==k && pts[i][3]=="A",return(pts[i])));error("no point")};
row(d,p)={my(i=find(d,1),r=wit(d,1),g=r[4]);if(g!=polredabs(data[i][3]),error("poly"));
  my(res=sieverow(d,data[i][3],[Mod(r[5],g),Mod(r[6],g)],p));print(d,"|",p,"|type f=",res[1],"|flex allowed=",res[2],"|g=",res[3],"|possible h=",res[4],"|admissible separable lines=",res[5])};
row(-157,13);row(-109,67);row(173,43);row(173,67);row(182,19);row(182,31);row(182,61);
quit
