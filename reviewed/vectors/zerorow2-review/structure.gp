\\ Diagnostic: how the matching entries are distributed (which residues j share a key), per certificate.
find(d,k)={for(i=1,#data,if(data[i][1]==d && data[i][2]==k,return(i)));error("no row")};
wit(d,k)={for(i=1,#pts,if(pts[i][1]==d && pts[i][2]==k && pts[i][3]=="A",return(pts[i])));error("no point")};
struct(d,k,p,prec=40)={my(r=wit(d,k),g=r[4],rs=polrootspadic(g,p,prec),G=vector(3,i,[4*subst(r[5],y,rs[i]),8*subst(r[6],y,rs[i])+4]));
  my(Ep=ellinit([0,-432],p),Gb=apply(P->redpt(P,p),G),N=lcm(apply(P->ellorder(Ep,P),Gb)),e=N,Tp=[Mod(12,p),Mod(36,p)]);
  my(t3=apply(P->ellmul(Ep,P,N/3),Gb));if(N%3==0 && t3[1]==t3[2] && t3[2]==t3[3] && (t3[1]==[0]||t3[1]==Tp||t3[1]==ellneg(Ep,Tp)),e=N/3);
  my(M=Map(),lines=List());
  for(j=0,e\2,my(jb=apply(P->redpt(P,p),apply(P->ellmul(EQ,P,j),G)));
    if(elladd(Ep,elladd(Ep,jb[1],jb[2]),jb[3])!=[0] || #Set(jb)<3,next);
    my(F=apply(P->fv(P)*Mod(1,p),jb),l=pn(cr(F[1],F[2])),C=apply(z->z^3,l),D=Dl(l),k0=polrootsmod(x^6-lift(d/D),p));
    if(#k0==0,next);listput(lines,[j,lift(l),lift(C),lift(D)]);
    for(arm=1,3,my(a=arm%3+1,b=(arm+1)%3+1);for(q=1,#k0,my(key=lift([k0[q]^2*l[a]*l[b],k0[q]^3*(C[arm]-C[a]-C[b])]));
      mapput(M,key,concat(if(mapisdefined(M,key),mapget(M,key),[]),[[j,arm]])))));
  my(K=Vec(M),pat=Map());for(i=1,#K,my(v=vecsort(mapget(M,K[i])),s=apply(z->z[1],v));mapput(pat,s,1+if(mapisdefined(pat,s),mapget(pat,s),0)));
  print(d,"|",p,"|e=",e,"|group=",ellgroup(Ep),"|lines [j, coefficients, cubes, D]:");for(i=1,#lines,print("    ",lines[i]));
  print("   keys by the list of residues j occurring in them => number of keys: ",Mat(pat)~)};
struct(-23,1,151);struct(-107,1,2179);struct(96,1,1123);struct(-182,1,1483);struct(33,1,907);
quit
