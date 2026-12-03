# Finite support and effective packet lists on physical integer squares

The input type \(\mathcal G\) consists of all labelled \(3\times3\) tables of distinct positive integer roots with no common prime divisor and a common sum for their three cubed rows and three cubed columns. We use the original square order. There is no ordering or height restriction. For \(g\in\mathcal G\), put \(D_g=-J_g\), where \(J_g\) is the common Heron expression, and put \(n_g=|D_g|\). Fermat at exponent three gives \(D_g\ne0\). Reducing each exponent of \(n_g\) modulo six gives a positive integer \(k_g\). The signed representative \(d_g=\operatorname{sgn}(D_g)k_g\) and a positive integer \(u_g\) satisfy \(D_g=d_g u_g^6\). The theorem \(\mathtt{model\_at\_key}\) builds the corresponding marked model for each physical table. [Lean](../lean/WholeSquareHeronGlobalMenu.lean) · [Unsigned extraction and support](WholeSquareHeronSexticMenu.md)

Let \(P_d\) denote the ordered triples of rational points on \(y^2=x^3+16d\) with positive abscissae and ordinates satisfying \(y_1y_2+y_1y_3+y_2y_3=-16d\). Assuming \(P_{d_g}\) is finite for every \(g\in\mathcal G\), the kernel verifies the equivalence
\[
 \mathcal G\ \text{finite}\quad\Longleftrightarrow\quad
 \exists\,T\ \text{finite},\quad
 \forall g\in\mathcal G,\ \forall p\ge5\ \text{prime},\
 6\nmid v_p(n_g)\ \Longrightarrow\ p\in T.
\]
The support-to-menu implication bounds \(|d_g|\) by \(6^5(\prod_{p\in T}p)^5\) for \(T\) consisting of primes at least five. In the converse direction one takes the union of the individual supports of the finitely many squares. The finite packet hypothesis is supplied in the written argument by exclusion of elliptic translates and Mordell–Lang. Uniform existence of \(T\) remains open. [Fixed-class proof and geometric inputs](WholeSquareHeronFixedTwist.md) · [Kernel audit](../evidence/WholeSquareHeronGlobalMenu.kernel.log)

There is an effective version for supplied lists with proofs of coverage. Let \(L\) be a finite list of signed representatives covering \(\mathcal G\), and for each \(d\in L\) give a finite set \(F_d\supseteq P_d\) of triples with their rational coordinates. Then
\[
 \#\mathcal G\le\sum_{d\in L}|F_d|^3 .
\]
Each ordered choice of three packets in \(F_d\) gives a rational matrix of rectangle abscissae. The existing inverse returns the nine rational numbers \(g_{ij}^4/u_g^2\), with a fixed permutation of indices. Their denominators have least common multiple \(u_g^2\) by primitivity. Clear it and take two integer square roots of each absolute numerator. On physical packets this recovers every original root exactly. The decoder is total on arbitrary packet triples, so incompatible choices can give extra candidate tables. The maximum absolute entry across the finite candidate set is a computable upper bound for every physical root. The definitions and theorems \(\mathtt{decode\_packets}\), \(\mathtt{candidates\_cover}\), and \(\mathtt{explicit\_cutoff}\) implement this calculation and certify coverage. Neither the support set nor complete finite packet lists are currently known for all physical grids. [Exact decoder](../lean/WholeSquareHeronGlobalMenu.lean) · [Denominator identity](../lean/WholeSquareUnitaryScale.lean)
