/* These controls verify the precise applicability of the common-field hypothesis. */
same=0;zero=0;both=0;
fieldpoly(v)={my(a=v[5],b=v[6],c=v[7]);c^3*(x^3+1)-(a*x+b)^3};
checkfields(v,w)={
 my(C=v[5..7],i=select(k->v[1+k]==w[1+k],[1,2,3])[1],j=i%3+1,k=(i+1)%3+1);
 my(u=C[j]*C[k],l=C[i]^3-C[j]^3-C[k]^3,z=#nfroots(,x^3-3*u*x-l)>0);
 my(f=polredabs(fieldpoly(v)),h=polredabs(fieldpoly(w)),s=f==h);
 same+=s;zero+=z;both+=z*s;
};
forstep(i=1,#inputs,2,checkfields(inputs[i],inputs[i+1]));
print("pairs|",#inputs/2,"|same field|",same,"|shared zero class|",zero,"|both|",both);
quit
