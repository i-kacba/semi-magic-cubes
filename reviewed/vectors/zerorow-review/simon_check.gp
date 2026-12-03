\\ Referee check 2a: Denis Simon's ell.gp (independent implementation of 2-descent over number fields),
\\ applied to both isogenous models over each cubic field. Output: [rank lower, 2-Selmer rank bound, points found].
default(parisizemax,"1G");
setrand(1);
DEBUGLEVEL_ell=0;LIM1=3;LIM3=8;LIMTRIV=2;MAXPROB=20;LIMBIGPRIME=30;
one(row)={my(g=polredabs(row[3]),K=bnfinit(g,1),t0=getabstime());
  my(a=bnfellrank(K,[0,0,1,0,-7]),b=bnfellrank(K,[0,0,1,0,0]));
  print(row[1],"|",row[2],"|",g,"|C: ",a[1..2],"|C+: ",b[1..2],"|ms ",getabstime()-t0)};
{for(i=1,#data,iferr(one(data[i]),E,print("ERROR|",data[i][1],"|",data[i][2],"|",E)))}
quit
