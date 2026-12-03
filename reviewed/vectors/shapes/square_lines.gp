/* Twists needed for possible line directions in the square-D image. */
default(nbthreads,1);
default(parisizemax,128000000);
setrand(11);
{
  for(i=1,8,
    m=[2,3,6,7,9,12,13,18][i];
    a=ellrank(ellinit([0,-432*m^4]),2);
    b=ellrank(ellinit([0,16*m^4]),2);
    print(m," ",max(a[1],b[1])," ",min(a[2],b[2]));
  );
}
quit
