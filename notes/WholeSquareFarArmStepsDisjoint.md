# Disjoint far arms and the four-cube block

Use zero-based indices. The disjoint pair consists of the first adjacent
gap on each axis. Let \(x,y,z,d\) be the northwest roots in reading order,
\(U=g_{21}\), \(V=g_{12}\), and \(Z=g_{22}\). The fixed-step representation
of the two small gaps is
\[
 A=U^3-(U-a)^3,\qquad B=V^3-(V-b)^3.
\]
The remaining closure identities used here are
\[
 y^3=x^3+A,\quad z^3=x^3+B,\quad d^3=x^3+A+B,\quad
 Z^3=U^3+V^3-d^3.
\]

## Changing the pair of arms

The complementary far steps are \(h=Z-U\) and \(v=Z-V\).
If \(a,b\le K\), some incident transverse pair has both steps at most \(K\)
if and only if \(h\le K\) or \(v\le K\). In fact \(h,v\) are the shortest
steps ending at \(Z\) on their respective axes. Switching axes exchanges
the alternatives.

The common ninth cube gives
\[
 vZ^2<U^3-d^3,\qquad hZ^2<V^3-d^3 .
\]
Thus a quadratic upper bound \(K Z^2\) on either unused adjacent gap
allows reselection. More generally, \(U\le Ld\) implies
\(v\le45abL^5\), using \(d^5\le45abU^2V^2\) and \(V\le Z\).
The transpose exchanges \(U\) and \(V\). If a local horizontal step
\(g_{i1}-g_{i0}\) in row \(i\le1\) is at most \(K\), then
\(U^2<A\le3K d^2\), so \(U\le3Kd\) and the same reselection works.
This also covers either local vertical step after transposition.

For fixed \(a,b\), these criteria each give effective height bounds
using the incident theorem's explicit external parallel-step cap.
In an unbounded sequence at fixed \(a,b\), both complementary steps,
both ratios \(U/d,V/d\), and all four local steps must eventually
exceed each fixed threshold.

The five-cube control has \(U=3t,V=4t\) with \(t\ge40\). Its same
parameters satisfy \(t<4(Z-4t)\) and \(t<4(Z-3t)\). Its ratio \(B/A\)
also varies strictly, as seen by cross-multiplication. Hence the five
cubical arm entries and additive closure on values allow neither a
uniform incident choice nor a finite ratio menu. The remaining four
cube-root conditions are the arithmetic input to those selection
questions. [Reselection and control](../lean/WholeSquareFarArmStepsAdaptive.lean) · [Five-cube model](../lean/WholeSquareFarArmStepsControl.lean)

## A fixed ratio uses all four cubes

Set \(r=B/A\) and \(\tau=x^3/A\). Distinctness gives \(r>0\) and \(r\ne1\).
The four corner equations put
\[
 \left(\frac{xy z^2 d^2}{A^2}\right)^3
 =\tau(\tau+1)(\tau+r)^2(\tau+1+r)^2.
\]
For fixed rational \(r>0,\ r\ne1\), over the algebraic closure this
cyclic degree-three cover of the \(\tau\)-line has four finite branch places, each of index
three. The polynomial has degree six, so infinity is unramified.
Riemann–Hurwitz gives \(2g-2=-6+8=2\). Faltings gives a finite set of
rational \(\tau\) on this fixed genus-two curve. Lean takes that
rational-point finiteness as an explicit premise.

Each available positive \(\tau\) fixes \(c=1/\tau\) and \(A=cx^3\).
For a fixed step \(a\), the arm then gives
\[
 4c x^3-a^3=3a(2U-a)^2.
\]
Write \(c=P/Q\) with \(P,Q>0\). The cubic \(4P X^3-Qa^3\) has
nonzero discriminant, and the right side is \(3aQ\) times a square.
Theorem 2.2 of Bérczes–Evertse–Győry bounds the integer solutions
effectively for these fixed coefficients. The axial height inequality
then gives \(Z<A\). Thus a known finite \(\tau\) menu gives an
effective cutoff. For a fixed gap ratio \(r\), Faltings provides
finiteness without an effective enumeration of that menu.
[Arithmetic reduction](../lean/WholeSquareFarArmStepsRatio.lean) · [Faltings](https://doi.org/10.1007/BF01388432) · [Effective theorem](https://arxiv.org/pdf/1301.7168#page=4)

There is an alternative effective input for the fixed-ratio slice.
With \(w=xy/(zd)\) the same closure gives
\[
 \tau(\tau+1)=w^3(\tau+r)(\tau+r+1),\qquad
 v^2=w^6+(4r^2-2)w^3+1,\quad
 v=2(1-w^3)\tau+1-(2r+1)w^3.
\]
Lean verifies \(0<w<1\) and excludes common zeros of the sextic and its
derivative over any characteristic-zero field for \(r\ne0,\ r^2\ne1\).
A fixed finite set of permitted denominator primes for \(w\), enlarged
by the denominator primes of \(r\), makes \(w,v\) S-integral in the
sextic equation. The same effective theorem bounds \(w\), and the
displayed linear equation recovers \(\tau\) from \(w,v\).
The four integral cube roots give a rational \(w\); control of its
denominator support remains an extra arithmetic hypothesis.
[Separable sextic and recovery identity](../lean/WholeSquareFarArmStepsRatio.lean) · [Effective theorem](https://arxiv.org/pdf/1301.7168#page=4)

## Uniform coverage still required

The checked composition would bound all primitive grids from an
absolute \(K\) and a finite ratio menu with the following coverage.
Each grid either has an incident transverse pair with both far steps at
most \(K\), or has a disjoint first step at most \(K\) on one axis
with the transverse gap ratio in the menu in that orientation. The
fixed-ratio branch uses Faltings and the cubic bound. An effective
version of the composition would require an effective coordinate menu
or denominator-support bound for those selected ratios.

The unresolved fixed-\(a,b\) tail has both complementary steps and all
four local steps unbounded and escapes each fixed finite ratio menu.
Grids with large far steps on every prospective pair form a separate
outstanding case. A uniform choice on primitive grids requires a new
arithmetic restriction on that tail or a height bound that bypasses
short-step selection. [Conditional whole-grid theorem](../lean/WholeSquareFarArmStepsRatio.lean)
