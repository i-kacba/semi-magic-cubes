\\ Referee check 8: falsification attempts on the 400 eight-cube control grids (800 rational lines,
\\ 400 genuine pairs through a shared cell; different cubic fields, no zero marks).
\\ Only steps that use neither the zero-mark nor the common-field hypothesis are tested:
\\  S1  both lines of a pair give the same set of six normalised keys (u,l) at the shared arm, mod p;
\\  S2  a line with a double collision mod p is never paired with a line that is regular mod p;
\\  S3  the two coefficient triples are projectively inequivalent as unordered triples;
\\  S4  injectivity lemma on each single line with the simulated witness G=P (its own point):
\\      if v_p(J_a((1+N)P)-J_a(P)) = delta (unit derivative) then v_p(J_a((1+mN)P)-J_a(P)) = delta+v_p(m) for all m.
default(parisizemax,"2G");
prim(v)=my(c=content(v));v/c;
c1=vector(4);c2=vector(3);c3=0;c4=vector(5);
{forstep(i=1,#inputs,2,my(v=inputs[i],w=inputs[i+1],A=prim(v[5..7]),B=prim(w[5..7]),ii=select(k->v[1+k]==w[1+k],[1,2,3])[1],jj=ii%3+1,kk=(ii+1)%3+1);
  my(DA=Dl(A),DB=Dl(B));
  \\ S3
  if(vecsort(A)==vecsort(B),c3++);
  \\ exact shared J
  if(A[jj]^3*A[kk]^3*DB!=B[jj]^3*B[kk]^3*DA,error("J not shared"));
  forprime(p=5,200,
    my(ra=(DA%p!=0),rb=(DB%p!=0));
    \\ S2: classify singular reductions
    if(ra!=rb,c2[1]++;my(S=if(ra,B,A),allnz=(S[1]%p && S[2]%p && S[3]%p));if(allnz,c2[2]++,c2[3]++));
    if(p%3!=1 || !ra || !rb,next);
    \\ S1: key sets
    c1[1]++;
    my(a=A*Mod(1,p),b=B*Mod(1,p),ka=polrootsmod(x^6-1,p),q=polrootsmod(x^6-lift(Mod(DA,p)/Mod(DB,p)),p));
    if(#q==0,c1[2]++;next);
    my(KA=Set(apply(k->lift([k^2*a[jj]*a[kk],k^3*(a[ii]^3-a[jj]^3-a[kk]^3)]),ka)),KB=Set(apply(k->lift([k^2*b[jj]*b[kk],k^3*(b[ii]^3-b[jj]^3-b[kk]^3)]),q)));
    if(KA==KB,c1[3]++,c1[4]++)))}
print("S1|pair-prime cases with both lines regular (p=1 mod 3, p<200): ",c1[1],"|D ratio not a sixth power: ",c1[2],"|equal key sets: ",c1[3],"|different key sets: ",c1[4]);
print("S2|pair-prime cases with exactly one line singular (5<=p<200): ",c2[1],"|singular line has all coefficients nonzero (double collision; would contradict the valuation argument): ",c2[2],"|singular line is a flex tangent or has p-divisible coefficient: ",c2[3]);
print("S3|pairs with projectively equal unordered triples: ",c3," of ",#inputs/2);
\\ S4
lemma(v,p,prec=50)={my(A=prim(v[5..7]),a=A[1],b=A[2],c=A[3]);
  if(Dl(A)%p==0 || c%p==0,return(0));
  my(f=c^3*(x^3+1)-(a*x+b)^3);if(poldegree(f)!=3 || pollead(f)%p==0 || #polrootsmod(f,p)!=3,return(0));
  my(rs=polrootspadic(f,p,prec),P=apply(r->my(s=-(a*r+b)/c);if(valuation(r+1,p)>0,0,[-12*s/(r+1),-36*(r-1)/(r+1)]),rs));
  if(#select(z->z===0,P),return(0));
  my(Ep=ellinit([0,-432],p),N=lcm(apply(Q->ellorder(Ep,redpt(Q,p)),P)),NP=apply(Q->ellmul(EQ,Q,N),P));
  my(vz=apply(Q->valuation(-Q[1]/Q[2],p),NP),dl=vecmin(vz));
  my(J0=linedata(P,p)[3],M=p+2,res=vector(3));
  my(J1=linedata(apply(Q->ellmul(EQ,Q,1+N),P),p)[3],unit=vector(3,k,J1[k]!=J0[k] && valuation(J1[k]-J0[k],p)==dl));
  for(k=1,3,if(J1[k]!=J0[k] && valuation(J1[k]-J0[k],p)<dl,error("shallower than the step")));
  for(m=2,M,my(Jm=linedata(apply(Q->ellmul(EQ,Q,1+m*N),P),p)[3]);
    for(k=1,3,if(unit[k] && (Jm[k]==J0[k] || valuation(Jm[k]-J0[k],p)!=dl+valuation(m,p)),res[k]=1)));
  [vecsum(unit),3-vecsum(unit),vecsum(res),#Set(vz)>1]};
{foreach([7,13,19,31],p,my(n=0,u=0,nu=0,bad=0,dd=0);for(i=1,#inputs,my(r=lemma(inputs[i],p));if(r,n++;u+=r[1];nu+=r[2];bad+=r[3];dd+=r[4]));
  print("S4|p=",p,"|split regular control lines: ",n,"|arms with unit derivative: ",u,"|arms with non-unit derivative: ",nu,"|arms violating v=delta+v_p(m) for some m<=p+2: ",bad,"|lines whose three embeddings have different depths: ",dd))}
quit
