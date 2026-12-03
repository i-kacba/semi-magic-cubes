# Quadratic height and the three difference labels

Fix a primitive positive row \(0<a<b<c\), \(w>0\), \(\gcd(a,w)=1\) with \(b^3-a^3=Hw^3\) and \(c^3-a^3=Kw^3\). Write \(P_i^3=\operatorname{den}(N_i)\) for the four exclusive label denominators in the order \(b-a,c-b,c-a,a+b+c\).

For each of the first three labels, the new unconditional bound is
\[
w<486K^3P_i^6.
\]
It applies at every prime support. The fourth pencil also gives a quadratic bound. Uniformly for all four indices, \(w<19683K^7P_i^6\).

## The primitive differences

Set \(h=\gcd(b-a,c-b)\), \(q=(b-a)/h\), \(t=(c-b)/h\), \(v=q+t\), and \(E=Kq-Hv\). The three positive labels are precisely \(3E/q,3E/t,3E/v\), so \(E>0\). The three slopes encode the same projective line through \((1:1:1)\). There are no poles among positive ordered rows.

Put \(s_0=q,s_1=t,s_2=v\) and \(G_0=H,G_1=K-H,G_2=K\). The exact coefficients \(u_i=\gcd(s_i,3G_i)\) give
\[
s_i=u_iP_i^3,\qquad
u_0P_0^3+u_1P_1^3=u_2P_2^3.
\]
Indeed \(s_i/u_i\) is the denominator of \(3E/s_i\). Coprimality of \(q,t,v\) in pairs gives \(\gcd(s_i,3E)=\gcd(s_i,3G_i)\). Thus the twist coefficients are positive and pairwise coprime. They respectively divide \(3H,3(K-H),3K\). For the two known integer rows \((24,55,206;1)\) and \((115,178,619;3)\), the primitive triples \((q,t,v)\) are \((31,151,182)\) and \((1,7,8)\).

For \(d_i=P_i^3\), one has \(v\le9Kd_i\). For \(i=0\), use \(Hv<Kq\) and \(q\le3Hd_0\). For \(i=2\), use \(v\le3Kd_2\). For \(i=1\), \(N_1\le6K\) gives \(E\le2Kt\), hence \((K-H)v=E+Kt\le3Kt\). Now \(t\le3(K-H)d_1\).

## The quadratic and its height

Write \(g=\gcd(a,h)\), \(m=a/g\) and \(y=h/g\). Then \(g^3\mid\gcd(H,K)\), \(\gcd(m,y)=1\), and \(A=a/h=m/y\) satisfies
\[
3EA^2+3(Kq^2-Hv^2)A+Kq^3-Hv^3=0.
\]
With \(B=m+qy\), \(C=m+vy\), the same equation is
\[
E(C^2+Cm+m^2)=Kqty(m+B+C).
\]
Reducing modulo \(y\) gives \(y\mid3Em^2\), hence \(y\mid3E\). Multiplying by \(C\) and using \(C(m+B+C)\le2(C^2+Cm+m^2)\) gives \(EC\le2Kqty\). Consequently \(C\le6Kqt\). The earlier primitive projection estimate yields \(w<b/\gcd(a,b)\le B\le C\). Together these give \(w<6Kqt\) and the displayed bound in terms of every \(d_i^2\).

## The fourth exclusive part

Let \(F=q^2+qt+t^2\). Then
\[
P_3^3\mid F,\qquad \gcd(E,F)\mid H^2-HK+K^2.
\]
In particular, \(P_3^3\) divides the sextic \(u_0^2P_0^6+u_0u_1P_0^3P_1^3+u_1^2P_1^6\) for the same coefficients as the diagonal cubic. To see the first divisibility, put \(S=a+b+c\). The cube \(P_3^3\) divides \(S\) and \(w^3\) and is coprime to \(b-a\). It therefore divides \(a^2+ab+b^2\). Use
\[
h^2F+3(a+b)S=S^2+3(a^2+ab+b^2)
\]
and \(\gcd(P_3,h)=1\). For the second divisibility, \(F=q^2-qv+v^2\) is coprime to \(q\). With \(R=H^2-HK+K^2\), the equality
\[
Rq^2+EHq=H^2F+E(Kq+Hv)
\]
shows that \(\gcd(E,F)\) divides \(Rq^2\).

## The fourth pencil

All fourth-label lines pass through \((H+K:K-2H:H-2K)\) on the projective cubic. At that point \(a+b+c=0\) and \(K(b-a)=H(c-a)\). This holds also when \(K=2H\).

The fourth label satisfies the explicit quadratic
\[
F N_3^2-3T N_3+9E^2=0,\quad T=2E(q+v)-3(Kq^2-Hv^2).
\]
For its height, write \(N_3=n/d\) in lowest terms, \(x=b-a,\ z=c-a,\ S=a+b+c\). The label line and first cubic gap give
\[
S=d\ell,\quad n\ell+3Hz=3Kx,\quad
n(3a^2+3ax+x^2)=3Hd\,z(z-x).
\]
With \(R=H^2-HK+K^2\), \(G=9HK(K-H)\), reduction modulo \(\ell\) gives \(\ell\mid9(nR-Gd)x^2\). Put \(k=\gcd(\ell,x)\). The first two linear equations imply \(k\mid9H\gcd(a,b)\), so \(k\le9H^2\). The preceding congruence gives \(\ell\mid9|nR-Gd|k^2\).

If \(nR=Gd\), coprimality yields \(d\mid R\), so the earlier cubic estimate in \(d\) becomes quadratic with a fixed factor \(R\). Otherwise \(0<\ell\le9(6KR+G)dk^2\), as \(n\le6Kd\). Using \(w<S=d\ell\) gives in both cases
\[
w<\big[(9H^2)^2\,9(6KR+G)+2187K^4R\big]d^2\le19683K^7d^2.
\]

## The remaining linear estimate

An effective bound \(w\le M P_i^3\) for even one difference of each row would suffice. For every other difference \(j\), one has \(P_i^3\le v\le9K P_j^3\). Multiplying the resulting three lower bounds on \(P_j^3\) and using \(\prod_j P_j\mid w\) gives \(P_3\le9KM\), hence \(w<2187K^4(9KM)^9\). The theorem `absolute_of_linear` proves this conditional implication. With the new fourth estimate the final height can also be taken as \(19683K^7(9KM)^6\). More generally, multiplying the four lower bounds for the \(P_i\) would give absolute finiteness if all four reduced-denominator exponents could be lowered below \(4/3\). If the fourth exponent stays at two, a common exponent below \(6/5\) for the first three suffices.

The rational-root divisibility and the real estimate alone permit quadratic growth. For \(H=1,K=4,q=k,t=k+1\), put \(y=E=2k-1\), \(m=1\) and \(w=k^2\), with \(k\ge2\). Then \(y\mid3E\), \(E(m+vy)\le2Kqty\) and \(w<m+qy\), although \(w/v\) is unbounded. This example tests only those inequalities. It supplies no row satisfying the two cubic equations. The simultaneous cubic and sextic restrictions above still leave open an effective linear bound for actual rows.
