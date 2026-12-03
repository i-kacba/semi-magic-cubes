setrand(20261203);
W=readvec("witnesses.gp")[1];
{for(i=1,#data,iferr(sel2(data[i],W[i]),E,print("ERROR|",data[i][1],"|",data[i][2],"|",E)))}
quit
