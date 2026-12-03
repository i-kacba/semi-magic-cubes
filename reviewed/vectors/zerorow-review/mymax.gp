\\ Referee check 3c: the "maximal exponent" residues used for d = -31 (independent code; uses mysieve.gp helpers).
fermw(P)=if(#P==1,[1,-1,0],[36-P[2],36+P[2],-6*P[1]]);
myresidues(d,g0,Gw,p,M)={
  my(g=polredabs(g0),K=nfinit(g),G=[4*Gw[1],8*Gw[2]+4]);
  if(p%3!=1 || d%p==0 || poldisc(g)%p==0 || #polrootsmod(g,p)!=3,error("hypotheses"));
  if(denominator(content(concat(Vec(lift(G[1])),Vec(lift(G[2])))))%p==0,error("integrality"));
  my(t=ffgen([p,1],'a),E=ellinit([0,-432],t),T=[12*t^0,36*t^0],rs=Vec(polrootsmod(g,t)));
  my(GG=apply(s->[subst(lift(G[1]),y,s),subst(lift(G[2]),y,s)],rs),gord=qord(E,GG,T),ex=ellgroup(E)[1]);
  my(sm=elladd(E,elladd(E,GG[1],GG[2]),GG[3]));   \\ reduction of the trace of the witness, an element of T
  if(gord!=ex || gord%M,error("not maximal ",[gord,ex]));
  my(fl=flexallowed(d,g,K,G,p),res=[],V=[[0],[0],[0]]);
  for(j=0,gord-1,
    \\ the physical reduction is V + (u,u,u), u in T; its three points must sum to zero: j*sm = 0
    if(ellmul(E,sm,j)==[0],
      my(ok);
      if(V[1]==V[2] && V[2]==V[3],ok=fl[1],
         V[1]==V[2] || V[2]==V[3] || V[1]==V[3],ok=1,
         my(u=fermw(V[1]),v=fermw(V[2]),w=fermw(V[3]),l=[u[2]*v[3]-u[3]*v[2],u[3]*v[1]-u[1]*v[3],u[1]*v[2]-u[2]*v[1]]);
         if(l*w~!=0,error("not collinear"));
         my(A=l[1]^3,B=l[2]^3,C=l[3]^3,D=(A+B-C)^2-4*A*B);if(D==0,error("D"));
         ok=(D/d)^((p-1)/6)==1);
      if(ok,res=setunion(res,[j%M])));
    V=tadd(E,V,GG));
  if(!isdiagtors(V,T),error("order"));
  [gord,ex,fl[1],sm!=[0],res]};
W=readvec("witnesses.gp")[1];
{my(i=15,R=List());
 foreach([[211,3],[2179,42],[2341,42]],v,my(r=myresidues(data[i][1],data[i][3],W[i],v[1],v[2]));listput(R,r[5]);print(data[i][1],"|",v[1],"|g=",r[1],"|exponent=",r[2],"|flex=",r[3],"|trace of witness nonzero mod p=",r[4],"|M=",v[2],"|residues=",r[5]));
 my(common=setintersect(R[2],R[3]));
 print("common residues mod 42 at 2179, 2341: ",common);
 print("of these, odd and nonzero mod 3 with allowed class mod 3 at 211: ",select(j->j%2==1 && setsearch(R[1],j%3),common));
 print("row at 19: ",sieverow(data[i][1],data[i][3],W[i],19));
 print("row at 211 (full line enumeration): ",sieverow(data[i][1],data[i][3],W[i],211))}
quit
