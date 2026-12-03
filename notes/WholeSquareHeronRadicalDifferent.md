# The field discriminant of a Heron radical

Let \(d\ne0\) be the signed sixth-power-free Heron class of a primitive square. Let \(L/\mathbb Q\) be any finite Galois extension that contains \(\delta\) with \(\delta^6=d\), and put \(n=[L:\mathbb Q]\). In particular one may take \(L=\mathbb Q(\zeta_3,\delta)\). Write \(d^\ast=\operatorname{sf}_6(d^5)\) and \(W=\operatorname{lcm}(|d|,|d^\ast|)\). Then
\[
           W^n\mid|\operatorname{disc}L|^6,\qquad
           v_p(W)=6-\gcd(6,v_p(|d|)).
\]
For the six input digits \(0,1,2,3,4,5\) the exponents in \(W\) are \(0,5,4,3,4,5\). The divisibility includes 2 and 3. It also holds for any signed sixth-power-free nonzero integer, independently of whether it occurs on a square. [Formal statements and proofs](../lean/WholeSquareHeronRadicalDifferent.lean) · [Kernel audit](../evidence/WholeSquareHeronRadicalDifferent.kernel.log)

## Trace pairing

For \(z\in\mathcal O_L\) put \(q=\operatorname{Tr}_{L/\mathbb Q}(z/\delta)\). Then
\[
          \delta q=\sum_{\sigma\in\operatorname{Gal}(L/\mathbb Q)}
                    \frac{\delta}{\sigma\delta}\,\sigma(z)
\]
is integral since every multiplier has sixth power one. Consequently \(dq^6\) is a rational algebraic integer. For \(q=a/b\) in lowest terms, \(b^6\mid |d|\); sixth-power-freeness forces \(b=1\). This puts \(1/\delta\) in the trace dual of the ring of integers. Inverting fractional ideals gives \((\delta)\mid\mathfrak D_{L/\mathbb Q}\). Taking norms and sixth powers gives \(|d|^n\mid|\operatorname{disc}L|^6\). The step from integral traces to the different and its norm works in an arbitrary number field. [Integral traces](../lean/WholeSquareHeronRadicalDifferent.lean) · [Different and ideal norm](../lean/WholeSquareHeronDifferentNorm.lean) · [Norm audit](../evidence/WholeSquareHeronDifferentNorm.kernel.log)

By signed sixth-power extraction \(d^5=d^\ast t^6\) with \(t\) a positive integer. The same field contains \(\delta^5/t\), a sixth root of \(d^\ast\). Combining the two divisibilities via the least common multiple proves the first formula. At a prime of digit \(a\), the two exponents are \(a\) and \(5a\bmod6\); checking \(0\le a<6\) gives the second. The proof uses the global trace pairing at every prime.

## Application and open bound

The root discriminant is \(\operatorname{rd}(L)=|\operatorname{disc}L|^{1/n}\). A bound \(\operatorname{rd}(L)^6\le N\) gives the explicit class interval \(-N\le d\le N\). It suffices to find one such field per square, and a field recovered from a nontorsion quotient may be used. The existing fixed-twist packet theorem then implies qualitative finiteness. Effective square heights would additionally require effective control of packets in that interval. No uniform bound on the root discriminants of the moving fields has been proved. [Field recovery and its hypotheses](WholeSquareHeronOffsetField.md) · [Fixed-twist finiteness](WholeSquareHeronFixedTwist.md)

The pinned declarations are `sixth_free_denominator`, `integral_radical_ratio`, `integral_trace_quotient`, `radical_discriminant`, `signed_digit`, `physical_discriminant`, `physical_class_cap`, `weighted_discriminant`, `weight_digit` and `finite_of_field_caps`. The norm module supplies `radical_ideal_dvd_different_of_trace` and `natAbs_pow_dvd_discr_pow_of_trace`.
