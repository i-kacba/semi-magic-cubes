default(nbthreads,1);
read("certs.gp");
{
for(i=1,matsize(C)[1], my(d=C[i,1]);
  if(setsearch(Set([5,-112,13,32,49,169,170,-180,3,-18,8,112,-60,183]),d),
    my(E=ellinit([0,16*d]),G=[C[i,2],C[i,3]],h=ellheight(E,G)/2);
    printf("d=%d G=%s hhat=%.5f enclosure=[%.3f,%.3f] ellrank=%s tors=%s\n",d,G,h,C[i,5]/1000.,C[i,6]/1000.,ellrank(E)[1..3],elltors(E)[1])));
}
quit
