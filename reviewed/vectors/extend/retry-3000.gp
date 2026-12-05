default(nbthreads, 1);
default(parisizemax, 256000000);
setrand(1);
sixthfree(d) = abs(d)==1 || vecmax(factor(abs(d))[,2]) < 6;
iso(k, P, scale) = {
  my(x=P[1], y=P[2]);
  [(x+4*k/x^2)/scale^2, y*(1-8*k/x^3)/scale^3];
};
rankrow(d) = {
  my(k=16*d, E=ellinit([0,k]), F=ellinit([0,-27*k]), R, S, lo, hi, U, V);
  my(A=ellrankinit(E), B=ellrankinit(F));
  R=ellrank(A,2); S=ellrank(B,2);
  lo=max(R[1],S[1]); hi=min(R[2],S[2]);
  if(lo<hi || max(#R[4],#S[4])<lo,
    R=ellrank(A,5,R[4]); S=ellrank(B,5,S[4]);
    lo=vecmax([lo,R[1],S[1]]); hi=vecmin([hi,R[2],S[2]]);
  );
  U=R[4]; V=S[4];
  if(#U<#V, U=apply(P->iso(-27*k,P,3),V));
  if(#V<#U, V=apply(P->iso(k,P,1),U));
  if(lo>hi, error("inconsistent rank bounds ",d));
  if(lo==hi && lo>0 && #U==lo && #V==lo,
    U=ellsaturation(E,U,4); V=ellsaturation(F,V,4);
  );
  print(d,"\t",lo,"\t",hi,"\t",[R[1],R[2]],"\t",[S[1],S[2]],"\t",U,"\t",V,"\t",elltors(E));
};

setrand(43);
{
          d=2123; k=16*d; E=ellinit([0,k]); F=ellinit([0,-27*k]);
          R=ellrank(E,8); U=R[4];
          if(#U, V=apply(P->iso(k,P,1),U),
            S=ellrank(F,8); V=S[4]; U=apply(P->iso(-27*k,P,3),V));
          if(#U,
            U=ellsaturation(E,U,4); V=ellsaturation(F,V,4);
            print(d,"\t1\t1\t[1, 1]\t[1, 1]\t",U,"\t",V,"\t",elltors(E));
          );
        }
{
          d=2131; k=16*d; E=ellinit([0,k]); F=ellinit([0,-27*k]);
          R=ellrank(E,8); U=R[4];
          if(#U, V=apply(P->iso(k,P,1),U),
            S=ellrank(F,8); V=S[4]; U=apply(P->iso(-27*k,P,3),V));
          if(#U,
            U=ellsaturation(E,U,4); V=ellsaturation(F,V,4);
            print(d,"\t1\t1\t[1, 1]\t[1, 1]\t",U,"\t",V,"\t",elltors(E));
          );
        }
{
          d=2222; k=16*d; E=ellinit([0,k]); F=ellinit([0,-27*k]);
          R=ellrank(E,8); U=R[4];
          if(#U, V=apply(P->iso(k,P,1),U),
            S=ellrank(F,8); V=S[4]; U=apply(P->iso(-27*k,P,3),V));
          if(#U,
            U=ellsaturation(E,U,4); V=ellsaturation(F,V,4);
            print(d,"\t1\t1\t[1, 1]\t[1, 1]\t",U,"\t",V,"\t",elltors(E));
          );
        }
{
          d=2383; k=16*d; E=ellinit([0,k]); F=ellinit([0,-27*k]);
          R=ellrank(E,8); U=R[4];
          if(#U, V=apply(P->iso(k,P,1),U),
            S=ellrank(F,8); V=S[4]; U=apply(P->iso(-27*k,P,3),V));
          if(#U,
            U=ellsaturation(E,U,4); V=ellsaturation(F,V,4);
            print(d,"\t1\t1\t[1, 1]\t[1, 1]\t",U,"\t",V,"\t",elltors(E));
          );
        }
{
          d=2474; k=16*d; E=ellinit([0,k]); F=ellinit([0,-27*k]);
          R=ellrank(E,8); U=R[4];
          if(#U, V=apply(P->iso(k,P,1),U),
            S=ellrank(F,8); V=S[4]; U=apply(P->iso(-27*k,P,3),V));
          if(#U,
            U=ellsaturation(E,U,4); V=ellsaturation(F,V,4);
            print(d,"\t1\t1\t[1, 1]\t[1, 1]\t",U,"\t",V,"\t",elltors(E));
          );
        }
{
          d=2663; k=16*d; E=ellinit([0,k]); F=ellinit([0,-27*k]);
          R=ellrank(E,8); U=R[4];
          if(#U, V=apply(P->iso(k,P,1),U),
            S=ellrank(F,8); V=S[4]; U=apply(P->iso(-27*k,P,3),V));
          if(#U,
            U=ellsaturation(E,U,4); V=ellsaturation(F,V,4);
            print(d,"\t1\t1\t[1, 1]\t[1, 1]\t",U,"\t",V,"\t",elltors(E));
          );
        }
{
          d=2739; k=16*d; E=ellinit([0,k]); F=ellinit([0,-27*k]);
          R=ellrank(E,8); U=R[4];
          if(#U, V=apply(P->iso(k,P,1),U),
            S=ellrank(F,8); V=S[4]; U=apply(P->iso(-27*k,P,3),V));
          if(#U,
            U=ellsaturation(E,U,4); V=ellsaturation(F,V,4);
            print(d,"\t1\t1\t[1, 1]\t[1, 1]\t",U,"\t",V,"\t",elltors(E));
          );
        }
{
          d=2802; k=16*d; E=ellinit([0,k]); F=ellinit([0,-27*k]);
          R=ellrank(E,8); U=R[4];
          if(#U, V=apply(P->iso(k,P,1),U),
            S=ellrank(F,8); V=S[4]; U=apply(P->iso(-27*k,P,3),V));
          if(#U,
            U=ellsaturation(E,U,4); V=ellsaturation(F,V,4);
            print(d,"\t1\t1\t[1, 1]\t[1, 1]\t",U,"\t",V,"\t",elltors(E));
          );
        }
{
          d=2887; k=16*d; E=ellinit([0,k]); F=ellinit([0,-27*k]);
          R=ellrank(E,8); U=R[4];
          if(#U, V=apply(P->iso(k,P,1),U),
            S=ellrank(F,8); V=S[4]; U=apply(P->iso(-27*k,P,3),V));
          if(#U,
            U=ellsaturation(E,U,4); V=ellsaturation(F,V,4);
            print(d,"\t1\t1\t[1, 1]\t[1, 1]\t",U,"\t",V,"\t",elltors(E));
          );
        }
{
          d=2942; k=16*d; E=ellinit([0,k]); F=ellinit([0,-27*k]);
          R=ellrank(E,8); U=R[4];
          if(#U, V=apply(P->iso(k,P,1),U),
            S=ellrank(F,8); V=S[4]; U=apply(P->iso(-27*k,P,3),V));
          if(#U,
            U=ellsaturation(E,U,4); V=ellsaturation(F,V,4);
            print(d,"\t1\t1\t[1, 1]\t[1, 1]\t",U,"\t",V,"\t",elltors(E));
          );
        }
{
          d=2978; k=16*d; E=ellinit([0,k]); F=ellinit([0,-27*k]);
          R=ellrank(E,8); U=R[4];
          if(#U, V=apply(P->iso(k,P,1),U),
            S=ellrank(F,8); V=S[4]; U=apply(P->iso(-27*k,P,3),V));
          if(#U,
            U=ellsaturation(E,U,4); V=ellsaturation(F,V,4);
            print(d,"\t1\t1\t[1, 1]\t[1, 1]\t",U,"\t",V,"\t",elltors(E));
          );
        }
