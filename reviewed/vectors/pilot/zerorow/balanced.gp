/* Balance the three diagonal cubic summands at their archimedean embeddings. */
balanced(K,a)={
 my(s=K.r1,e=nfeltembed(K,a),B=matrix(3,3),v);
 for(i=1,3,v=nfeltembed(K,K.zk[i]);
   for(j=1,s,B[j,i]=abs(e[j])^(1/3)*real(v[j]));
   if(s==1,B[2,i]=abs(e[2])^(1/3)*real(v[2]);B[3,i]=abs(e[2])^(1/3)*imag(v[2]))
 );
 my(U=qflll(round(2^80*B)));if(abs(matdet(U))!=1,error("lattice basis"));U
};
coeff(K,a,U)={
 my(coeffs=List(),z=vector(3,i,nfbasistoalg(K,U[,i])));
 for(i=1,3,for(j=i,3,for(k=j,3,my(q=if(i==k,1,if(i==j||j==k,3,6)));
    listput(coeffs,Vec(nfalgtobasis(K,q*a*z[i]*z[j]*z[k]))))));Vec(coeffs)
};
prepare(row,va,vb)={
 my(K=nfinit(polredabs(row[3])),co=[nfbasistoalg(K,va~),nfbasistoalg(K,vb~),1],
    U=apply(a->balanced(K,a),co));
 print(row[1],"|",row[2],"|",apply(u->vector(3,i,Vec(u[,i])),U),"|",vector(3,i,coeff(K,co[i],U[i])))
};

