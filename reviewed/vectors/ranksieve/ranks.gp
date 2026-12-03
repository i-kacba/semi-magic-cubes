/* Certified 2-descent bounds. Pass the file to gp -fq. */
default(nbthreads, 1);
default(parisizemax, 128000000);
setrand(1);
sixthfree(n) = { my(f = factor(abs(n))); return(prod(i=1,matsize(f)[1],f[i,2]<6)) };
{
    for(d=-200,200,
        if(d && sixthfree(d),
            R=ellrank(ellinit([0,16*d]),2);
            Q=ellrank(ellinit([0,-432*d]),2);
            lo=max(R[1],Q[1]); hi=min(R[2],Q[2]);
            if(lo>hi, error("Isogenous rank bounds are disjoint at ", d));
            print(d,",",lo,",",hi);
        );
    );
}
