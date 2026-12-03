find(d,k)={for(i=1,#data,if(data[i][1]==d && data[i][2]==k,return(i)));error("no row")};
wit(d,k)={for(i=1,#pts,if(pts[i][1]==d && pts[i][2]==k && pts[i][3]=="A",return(pts[i])));error("no point")};
setrand(20261203);
testA(-23,1,151,1,320);testA(-23,1,151,10,320);
testA(96,1,1123,1,60);testA(-107,1,2179,5,40);testA(33,1,907,4,40);
testA(-182,1,1483,13,40);testA(-182,1,1483,4,40);
testB(-23,1,151,1,7);testB(-23,1,151,1,8);testB(-23,1,151,10,13);testB(-23,1,151,1,10);
testB(96,1,1123,1,10);testB(96,1,1123,1,3);
quit
