setrand(67123);
for(i=1,#data,iferr(tworun(data[i]),E,print("ERROR|",data[i][1],"|",data[i][2],"|",Str(E))));
quit
