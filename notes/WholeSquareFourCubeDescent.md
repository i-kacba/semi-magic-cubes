# Descent for a sum of two cubes equal to four

The rational solutions of \(a^3+b^3=4c^3\) have \(c=0\) and \(a=-b\). The induction is on \(|c|\) after clearing denominators. A common prime of \(a,b\) also divides \(c\). Otherwise its cube would divide \(4\), which is impossible. Dividing by that prime decreases \(|c|\). [Integer induction and denominator clearing](../lean/WholeSquareFourCubeInteger.lean)

For a coprime pair \(a,b\), reduction modulo 9 first gives \(3\mid c\). Both \(a,b\) are odd and units modulo 3. Write \(a+b=3t\) and \(D=3t^2-ab\), so \(3D=a^2-ab+b^2\). The integer \(D\) is coprime to \(36\) and to \(a+b\). With \(c=3w\), the equation gives \((a+b)D=36w^3\). Cancel \(D\) to obtain \(36\mid a+b\). Coprime cube extraction now gives \(a+b=36u^3\), \(D=v^3\), and \(c=3uv\). In particular \(|u|<|c|\).

In the Eisenstein integers put \(y=12u^3\), \(x=a-y\), and let \(\eta\) be a primitive cube root of unity. Then \(a+b\eta=(1-\eta)(x+y\eta)\) and the norm of \(x+y\eta\) is \(v^3\). The two conjugate factors are coprime. A common prime dividing them would divide \(a+b\eta\) and \(a+b\eta^2\). Since \(a,b\) are coprime, the prime must divide \(\eta-\eta^2\), hence \(3\). The norm of \(x+y\eta\) is a unit modulo \(3\), since \(3\mid y\) and \(3\nmid x\). This excludes such a prime.

Coprime cube extraction in the cyclotomic PID gives a cube up to a unit. The coordinate pair \((x,y)\) has second coordinate zero and first coordinate nonzero modulo \(3\). An Eisenstein cube has second coordinate divisible by \(3\). Multiplication by either nontrivial power of \(\eta\) cannot give the required residues. The remaining sign is absorbed into the cube. Comparing the second coordinate of \(x+y\eta=(A+B\eta)^3\) gives \(AB(A-B)=4u^3\), with \(A,B\) coprime. [Eisenstein extraction](../lean/WholeSquareFourCubeEisenstein.lean)

The factors \(A,B,A-B\) are pairwise coprime. After rotating the factors so the difference is the even one, the other two are signed cubes and the difference is \(4z^3\), with \(z\mid u\). This gives a new solution with \(0<|z|\le |u|<|c|\). The zero-coordinate cases over \(\mathbb Q\) follow directly from the 2-adic order of \(4\) and injectivity of cubing. [Completed descent](../lean/WholeSquareFourCubeDescent.lean)

On the crossed tie \(Q=(1-s^3)^2\), class two of \(Q\) would make \(1-s^3\) four times a cube. Class two of \(1-Q\) would give \(2-s^3=2t^3\), so \(1-t^3=4(s/2)^3\). The grid theorem now uses the rational descent directly. [Grid application](../lean/WholeSquareCornerComplementClasses.lean)

[Integer kernel](../evidence/WholeSquareFourCubeInteger.kernel.log) · [Eisenstein kernel](../evidence/WholeSquareFourCubeEisenstein.kernel.log) · [Descent kernel](../evidence/WholeSquareFourCubeDescent.kernel.log) · [Grid kernel](../evidence/WholeSquareCornerComplementClasses.kernel.log)
