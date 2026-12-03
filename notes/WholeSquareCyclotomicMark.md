# Cyclotomic marks and their root numbers

Let \(q\) be the level of any two oriented rectangles in a physical grid. Write \(q=a/b\) in lowest terms, \(b>0\). For \(h=3^k\) put \(F_k=a^{12h}-a^{6h}b^{6h}+b^{12h}=d c^3\), where \(d\) is the positive cube-free integer representative. Every prime of \(d\) is \(1\bmod 36h\), so \(d\equiv1\bmod36\). The latter congruence uses only multiplicativity and holds for every positive integer factor \(d\) in such a decomposition. [Prime support and mark in Lean](../lean/WholeSquareCyclotomicMark.lean)

## The marked point

For \(t=q^h\) and \(w=c/b^{4h}\) the point on \(E_d:y^2=x^3-d^2\) is
\[
  (x,y)=\left(\frac{dw}{t^2},\,\frac{d(t^6-1)}{t^3}\right)
   =\left(\frac{dc}{(ab)^{2h}},\,\frac{d(a^{6h}-b^{6h})}{(ab)^{3h}}\right).
\]
Its ordinate is nonzero since the physical level avoids \(0,1,-1\). Every rational point of finite order on a nonsingular short model \(y^2=x^3+D\) has order dividing six by the existing formal good-reduction argument. A point killed by three on this negative square twist, if affine, has \(x(x^3-4d^2)=0\) by the tangent formula. The root \(x=0\) would give \(y^2=-d^2\). The other root is excluded by \(v_2(4d^2)=2\). Thus a torsion point on \(E_d\) is killed by two, and an affine point killed by two has ordinate zero. The Lean proof applies this argument to the mark at every \(k\) and needs no additional reduction or rank hypothesis. [Physical exclusions](../lean/WholeSquareCyclotomicCube.lean) · [General torsion bound](../lean/WholeSquareMordellSquareTorsion.lean) · [Kernel-checked mark](../lean/WholeSquareCyclotomicMark.lean)

## Local root numbers

Write \(\alpha=-d^2\), so the discriminant of the short model is \(-432d^4\). The archimedean root number is \(-1\). At 2 we have \(v_2(\alpha)=0\), giving \(W_2=-1\). At 3 we have \(v_3(\alpha)=0\) and \(\alpha\equiv-1\bmod9\), giving \(W_3=+1\). The congruence also makes \(d\) a cube in both \(\mathbb Q_2^\times\) and \(\mathbb Q_3^\times\), so the models at these two places are locally isomorphic to \(E_1\). At 3, write \(d=1+9v\). The identity \((1+3z)^3=1+9(z+3z^2+3z^3)\) reduces cube extraction to a Hensel lift with unit derivative. [Várilly-Alvarado, Lemma 4.1](https://arxiv.org/abs/0911.3881)

For \(p\ge5\) outside \(d\) the displayed discriminant is a unit. If \(p\mid d\), then \(v_p(\Delta)=4\) or \(8\), giving the tame parameter \(12/\gcd(v_p(\Delta),12)=3\). The local root number is \((-3/p)=+1\) because \(p\equiv1\bmod3\). Indeed, a primitive cube root \(\zeta\in\mathbb F_p\) gives \((2\zeta+1)^2=-3\). These same signs result if one allows arbitrary even \(v_p(\alpha)\) instead of a cube-free \(d\), by the formula modulo six. [Várilly-Alvarado, Propositions 4.3–4.4](https://arxiv.org/abs/0911.3881)

It follows that \(W(E_d)=+1\) for every pair, every orientation and every \(k\). The signs follow already from prime support of the cyclotomic integer. The extra eight-root and ninth-root constraints cannot produce a different sign among the available pairs.

The sign gives even analytic rank. The infinite-order point excludes analytic rank zero by Kolyvagin’s rank-zero theorem together with modularity, so the analytic rank is at least two unconditionally. Parity of the **Mordell–Weil** rank is a separate input. If that parity agrees with the sign, the Mordell–Weil rank is at least two. The sign is compatible with a positive even Mordell–Weil rank, and these facts give no exclusion of any physical pair. [Rank-zero and rank-one consequences](https://www.claymath.org/wp-content/uploads/2022/05/birchswin.pdf)

[Lean 4.33.1 kernel and SHA-256](../evidence/WholeSquareCyclotomicMark.kernel.log)
