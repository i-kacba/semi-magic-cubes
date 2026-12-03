# No plane cubic through a distinct positive semi-magic cube grid

Let \(X\subset\mathbb P^8\) be the projective variety of semi-magic cube grids in root coordinates. A real geometrically irreducible plane cubic contained in \(X\) cannot contain a point with nine distinct positive root coordinates.

Use the fixed rearrangement of cells from the [additive-grid equivalence](README.md). In these coordinates, the defining equations of \(X\) are the vanishing of the alternating sums of cubes around the \(2\)-by-\(2\) rectangles. Let \(F=0\) be an irreducible cubic in the plane of the proposed curve, and let \(L_{ij}\) be the nine root linear forms on that plane. At the proposed point \(P\), choose a representative with the \(L_{ij}(P)\) positive and distinct. Every alternating sum of four cubes around a rectangle is a scalar multiple of \(F\).

The rectangle coefficient vectors span a four-dimensional space \(D\). Four independent ones are given by using the first row and first column as one side of each rectangle. Every pair of distinct cells lies in a common rectangle. For any two distinct cells, their two coefficient functionals on \(D\) are independent. A rectangle containing one and avoiding the other can be chosen by varying the second row or column.

At least one rectangle polynomial is nonzero. Otherwise the plane would be contained in \(X\), giving a [line in \(X\)](README.md) through \(P\). Since \(F\) is geometrically irreducible, it cannot be a homogeneous cubic in only two independent linear forms.

## If two root forms are proportional

Cubes of at most four pairwise nonproportional linear forms are linearly independent. Restrict to a generic two-dimensional vector subspace on which the forms remain nonzero and nonproportional, then use the Vandermonde determinant for their slopes. In an identically zero rectangle polynomial, every proportionality class has total signed coefficient zero. A singleton cannot cancel. A pair cannot cancel because its evaluated cubes at \(P\) are positive and distinct. Thus a rectangle polynomial vanishes identically only if its four forms are all proportional.

A nonzero rectangle with a proportional pair expresses \(F\) as a sum of exactly three cubes with nonzero coefficients in three independent forms. A proportional pair belongs to some rectangle. If that rectangle is identically zero, it is uniform in proportionality class. Extending it across the third column using the same two rows, and then to the third row, either produces a nonzero rectangle with a proportional pair or forces the entire grid to be uniform in class. The latter would make the plane coordinates proportional. Hence there is such a nonzero rectangle.

Write \(F\) in diagonal coordinates \(U,V,W\) given by its three forms.
In any nonzero rectangle, group the terms with proportional forms.
There are three or four representative forms, and their span has
dimension three because the cubic depends on all three coordinates.
No group can cancel: a singleton cannot cancel, a pair cannot cancel
by distinctness at \(P\), and a group involving at least three of the
four terms could yield at most two independent forms.

We classify such a sum of cubes representing a diagonal cubic. Write
the nonzero grouped coefficients as \(c_i\), the representative
forms as \(L_i\), and their coordinate triples as \((u_i,v_i,w_i)\).
The three mixed second derivatives give the relations
\[
\sum_i u_i v_i c_i L_i=\sum_i u_i w_i c_i L_i
=\sum_i v_i w_i c_i L_i=0.
\]
If there are three forms, they are independent, so all their mixed
products vanish and the forms are precisely the three coordinate
directions. For four forms the relation space is a line spanned by
a vector \(r\) with support of size three or four. All three
mixed-product vectors are multiples of \(r\). On its support the
same set of coordinate pairs has nonzero products for each form.
Two such pairs would force the third. Three would force all
coordinate ratios to agree across the support, by dividing the
products, contrary to distinct forms. Zero pairs would make the
supported forms distinct coordinate forms, which cannot satisfy a
linear relation. Hence exactly one pair is nonzero. All supported
forms lie in the same two-coordinate subspace. The support therefore
cannot be all four, since the forms span three dimensions. The
remaining form has zero mixed products and must be the complementary
coordinate direction.

It follows that a nonzero rectangle either uses precisely the three
coordinate directions or has one form on a coordinate axis and three
distinct forms in the complementary binary subspace.

Suppose a cell has a non-coordinate form. Some rectangle through it
is nonzero, for otherwise every form would be proportional to it
by the criterion for zero rectangles. Put this cell at \((0,0)\).
The classification shows that its form lies in a binary coordinate
subspace, say \(B_0=\langle V,W\rangle\), and uses both coordinates.
Every nonzero rectangle through the cell must use this same binary
subspace and the complementary axis \(U\). Because every other cell
shares such a rectangle or a uniform zero rectangle with it, every
cell lies in \(B_0\) or on the \(U\)-axis.

Call the latter \(U\)-cells. Every rectangle with no \(U\)-cell has
zero polynomial, so its four forms are proportional. A rectangle
with two \(U\)-cells has two other forms, necessarily the distinct
pure \(V,W\) directions: it cannot be zero, and with only three
potential classes the classification forces the coordinate axes.
Every nonzero rectangle through \((0,0)\) has exactly one \(U\)-cell,
and its other three forms are pairwise nonproportional.

- If row zero has two \(U\)-cells, the condition of at most one
  \(U\)-cell in each rectangle through \((0,0)\) forces both lower
  rows into \(B_0\). Their forms are all proportional by the
  zero-rectangle rule. A rectangle through \((0,0)\) using a
  \(U\)-cell of row zero and a lower row would then repeat a binary
  direction.
- If row zero has exactly one \(U\)-cell, say at \((0,1)\), the
  lower \(U\)-cells can only be in column two. If both lower cells
  of that column are \(U\)-cells, the lower rectangle on columns
  zero and one forces the two lower forms in column zero to be
  proportional. The lower rectangle on columns zero and two needs
  those same two forms to be the distinct pure directions. If at
  most one lower cell is a \(U\)-cell, choose a lower row with none.
  Its rectangle with row zero on columns zero and two is uniform.
  Its rectangle on columns zero and one then has a \(U\)-cell and
  two proportional binary forms, one of them the non-coordinate
  form at \((0,0)\). Both alternatives are impossible.
- By transposition the same excludes any \(U\)-cell in column zero.
  All \(U\)-cells therefore lie in the lower right two-by-two block.
  There is at least one, since otherwise the nine forms span only
  two dimensions. For a \(U\)-cell at \((i,j)\) in this block, its
  rectangle with \((0,0)\) makes both adjacent forms \(L_{i0}\) and
  \(L_{0j}\) nonproportional to \(L_{00}\). Any non-\(U\)-cell in the
  same lower row or column would force the opposite by a uniform
  rectangle with \((0,0)\). This propagates to all four lower cells
  of the block, so they are all \(U\)-cells. A rectangle with two
  of them forces the two forms on row zero outside \((0,0)\) to be
  the pure \(V,W\) directions. The two forms on column zero outside
  \((0,0)\) are likewise \(V,W\). One of the four rectangles through
  \((0,0)\) therefore repeats one of those directions, which is
  impossible in a rectangle with the non-coordinate form.

Thus every cell has one of the three diagonal labels.

Normalize the diagonal forms to take value 1 at \(P\), and label them \(A,B,C\) so that \(F=-c_A A^3+c_B B^3+c_C C^3\), with all three \(c\)'s positive. Such signs are possible since their signed sum is zero at \(P\). For a cell of label \(k\), put \(z_{ij}=L_{ij}(P)^3/c_k>0\). Within each label these numbers are pairwise distinct.

Apply to each rectangle polynomial the linear functional sending \(A^3,B^3,C^3\) to \(1/c_A,1/c_B,0\), respectively. This functional annihilates \(F\). Applying also the functional with values \(1/c_A,0,1/c_C\) gives two nonnegative additive grids \(M,N\). The entries of \(M\) are \(z_{ij}\) on \(A,B\) and zero on \(C\), while \(N\) has \(z_{ij}\) on \(A,C\) and zero on \(B\). They agree on \(A\).

Write \(M_{ij}=a_i+x_j\), \(N_{ij}=b_i+y_j\), normalizing the column minima to zero. Their offsets are nonnegative. The zero sets of \(N\) and \(M\) are rectangles \(I_B\times J_B\) and \(I_C\times J_C\). Both are nonempty and disjoint, so after transposition if necessary \(I_B\) and \(I_C\) are disjoint.

- If \(I_B\) has two rows, their \(N\)-entries agree in every column. Outside \(J_B\) they would both have label \(A\), a repetition. Thus \(J_B\) is all columns and \(N\) is constant along each row. A row in \(I_C\) has three positive \(N\)-entries with labels in \(A,C\), so at least one label repeats at the same value. The argument for two rows in \(I_C\) exchanges the grids and labels.
- Otherwise each \(I\) is a singleton and the third row has label \(A\) throughout. Since \(M=N\) on that row, their normalized column offsets coincide and \(J_B=J_C\). On the row in \(I_B\), \(a_i>0=b_i\). In any column outside \(J_B\), that row would have label \(A\) with \(M\ne N\). Thus \(J_B\) is all columns. The third row is then constant with label \(A\), again a repetition.

Both cases contradict distinctness at \(P\).

## If the nine projective forms are distinct

Let \(Z\) be the nine points \([L_{ij}]\) in the dual plane. The linear map sending a coefficient vector to its linear combination of the nine cubes has rank at most six. Its restriction to \(D\) has rank at most one, so its kernel has dimension at least three. By the cubic evaluation pairing, the span dimension of the cubes equals the rank of the evaluation map on homogeneous cubics at \(Z\).

Let a line meet \(Z\) in a maximum of \(m\) points. Cubics give \(\min(m,4)\) independent evaluations along the line. Cubics divisible by its equation also contribute at least the rank of the quadratic evaluation map on the points off the line. If \(4\le m\le6\), the latter set contains three distinct points and contributes at least three, giving rank at least seven. If \(m=3\), four off-line points are not all collinear and contribute at least four, since each target can be separated with a product of two lines: some pair of the other three has a joining line avoiding the target. If \(m=2\), five off-line points have no three collinear and contribute at least five. To isolate any of the five, pair the other four and multiply the equations of their two joining lines. Therefore \(m\ge7\). The nine forms span three dimensions, so there are one or two points off the line.

Let \(W_0\) be the two-dimensional vector space of forms on that dual line. The cubes of the one or two off-line forms are independent modulo \(\mathrm{Sym}^3 W_0\). Indeed, differentiate in a direction annihilating \(W_0\). Each off-line form yields a nonzero multiple of its square, and the two squares are independent if both occur.

If there are two off-line cells, the projection of the rectangle polynomial map modulo \(\mathrm{Sym}^3 W_0\) has rank two, by independence of their coefficient functionals on \(D\). But its image before projection has rank at most one. With just one off-line cell, some rectangle through it shows that \(F\) is nonzero modulo \(\mathrm{Sym}^3 W_0\). A rectangle avoiding that cell therefore has identically zero polynomial, which contradicts independence of the cubes of its four distinct forms.

## Consequence for plane curves

Together with the [line and conic exclusions](conic_exclusion.md), this rules out any plane algebraic curve over \(\mathbb R\) in \(X\) through a positive point with nine distinct coordinates. The plane itself cannot be contained in \(X\). A nonzero restriction of a defining cubic has degree three, so every irreducible curve component in the plane has degree at most three. A real irreducible cubic over \(\mathbb R\) is geometrically irreducible since nonreal components occur in conjugate pairs and the degree is odd.

The argument constrains curves in planes. It leaves isolated solution points and curves spanning larger projective spaces open.
