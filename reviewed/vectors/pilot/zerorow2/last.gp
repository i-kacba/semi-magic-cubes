/* A modular two-coordinate search hit in the unweighted LLL basis. */
lastpoint()={
 my(K=nfinit(polredabs(data[4][3])),U=[[3,2,0],[12,3,1],[16,-4,3]],vec=[28,-42,37],xx=sum(i=1,3,vec[i]*U[i]),zz=[80,106,26]);
 my(ab=[[68347,3378,-19221],[523,96,51]],a=nfbasistoalg(K,ab[1]~),b=nfbasistoalg(K,ab[2]~),X=nfbasistoalg(K,xx~),Z=nfbasistoalg(K,zz~));
 my(ys=nfroots(K,x^3-(a*X^3+Z^3)/b));if(#ys!=1,error("no cube"));
 covertrace(data[4],concat(ab,[xx,Vec(nfalgtobasis(K,ys[1])),zz]));
};
lastpoint();
quit
