# Reconstruction from two ordered Heron packets

Fix \(d\) and use the original \(3\times3\) rectangle mark array \(P_{rc}=(x_{rc},y_{rc})\) of a positive primitive `Model d`. Its rows and columns are the ordered packets on \(y^2=x^3+16d\). In each line the ordinates \(u,v,w\) satisfy
\[
  uv+uw+vw=-16d,\qquad
  (v+u)(w+u)=x_u^3>0.
\]
The second equation follows by adding \(u^2=x_u^3+16d\) to the first. In particular every sum of two different slots is nonzero, and the missing ordinate is \(w=(-16d-uv)/(u+v)\). This holds for either sign of \(d\), including when one ordinate is zero.

Take any two distinct rows and any two distinct columns of the mark array. From the four ordinates in their block, complete the two rows and then complete each of the three columns. These five rational divisions determine all nine ordinates. Each abscissa is the unique positive rational cube root of \(y_{rc}^2-16d\). For physical input, the numerator and denominator of that reduced rational number are exact cubes. Taking their integer cube roots separately gives the abscissa. `marks_from_block` verifies this decoder on the first two labelled rows and columns. `row_packets_eq_of_block` proves uniqueness for arbitrary choices of the block. The recovered marks give the primitive grid and its reduction scale by the existing inverse, and `roots_from_block` composes the explicit reconstruction with `GlobalMenu.decode`. [Packet decoder and inverse](../lean/WholeSquareHeronTwoPackets.lean) · [Existing grid decoder](../lean/WholeSquareHeronGlobalMenu.lean)

For any fixed two distinct row labels, `two_packets_injective` embeds the primitive models into the ordered pairs of packets. A complete list of \(M\) admissible packets therefore gives at most \(M^2\) labelled primitive grids on the twist. If the two packets differ for every model under consideration, the off-diagonal count is \(M(M-1)\). A packet bound \(C^{1+3\,\operatorname{rank} E_d(\mathbb Q)}\) thus gives a grid bound \(C^{2+6\,\operatorname{rank} E_d(\mathbb Q)}\) on that twist. [Finite transfer](../lean/WholeSquareHeronTwoPackets.lean) · [Packet bound and its scope](WholeSquareHeronFixedTwist.md) · [Pinned audit](../evidence/WholeSquareHeronTwoPackets.kernel.log)
