# Ramified rectangle twists at 3

For the nine rectangles of a positive, strictly ordered additive grid of distinct integer cubes, only 26 of the 50 abstract twist masks satisfy the additive equations at 3. All 26 occur on primitive positive ordered integer **values** that have simultaneous cube roots in the 3-adic integers. The possible ramified sets are the empty set, a singleton, one whole row or column of rectangles, the union of a row and a column, and all nine. Their respective multiplicities are 1, 9, 6, 9 and 1. The rectangle grid indexes the row pairs and column pairs of the cell grid, in the order $01,12,02$ on both axes. Both kinds of mask use the low bit for the top left entry. [Lean classification](../lean/RectangleRamificationTree.lean)

## What the nonunit cells force

Write $z$ for the mask of cells divisible by 3. For a primitive grid the exact joint table has 31 cell layouts and 295 pairs of a cell layout and a ramification mask. Each entry in the fourth column gives a possible number of ramified rectangles, followed in parentheses by the number of masks with that count. The entries apply to *each fixed labeled layout* of the indicated size. [`joint`, `joint_counts`, `joint_weights`, `local_iff`](../lean/RectangleRamificationTree.lean)

| Nonunit cells | Labeled layouts | Twist masks per layout | Number of ramified rectangles (multiplicity) |
|---:|---:|---:|---|
| 0 | 1 | 1 | 9 (1) |
| 3 | 6 | 5 | 3 (1), 5 (3), 9 (1) |
| 4 | 9 | 4 | 1 (1), 3 (2), 5 (1) |
| 5 | 9 | 8 | 0 (1), 1 (4), 3 (2), 5 (1) |
| 6 | 6 | 26 | 0 (1), 1 (9), 3 (6), 5 (9), 9 (1) |

A nonunit layout consists of the entries where a binary row label equals a binary column label. Three nonunits occupy one row or column, and six occupy two. With four or five, the zeros are the matching blocks of two nonconstant binary labelings. For a fixed layout the intersection of its allowed ramification masks consists precisely of the rectangles with four unit cells. Thus a single nonunit row forces the full line on the other two rows. Four nonunits force one specific face. Five or six nonunits admit the empty ramification mask. In the five-nonunit case, ramification of the all-nonunit $2\times2$ block forces an entire line of ramified rectangles through it. [`layout_shapes`, `forced_faces`, `five_nonunit_face`](../lean/RectangleRamificationTree.lean)

## Why valuations of arbitrary size are covered

Choose six distinct integer marks $R_i,C_j$ such that the cube values are $V_{ij}=R_i-C_j$. Write $A=V_{ij}V_{kl}$, $B=V_{il}V_{kj}$. The root-product ratio $s=g_{ij}g_{kl}/(g_{il}g_{kj})$ has cube $A/B$. The earlier square-class theorem identifies $3\mid c$ with $s$ being a principal unit at 3. The residue field has three elements, so cubing preserves that condition. Since the axes are strictly ordered, $A\ne B$, and the condition becomes
\[
v_3(B)<v_3(A-B),\qquad A-B=(R_i-R_k)(C_j-C_l).
\]
After clearing the ratio this includes arbitrary valuations of both products. On a face where the four roots share a valuation, removing that common power of three gives four units and the face ramifies. [Square-class theorem](../lean/RectangleSquareClasses.lean) · [`fraction_test`, `twist_bit`, `scaled_face`, `local_root_bit`](../lean/RectangleRamificationTree.lean)

The ultrametric inequality for the four marks makes the strict inequality equivalent to a residue ball containing the two selected row marks and neither selected column mark, or containing the two column marks and neither row mark. The six-mark tree records every ball with at least two marks, with no bound on its depth. For a primitive grid, a cell is nonunit exactly when its row and column marks belong to a common proper ball. Both masks can therefore be read from the same tree. [Six-mark tree coverage](../lean/EdgeProductThreeTree.lean) · [`face_tree`, `proper_shared`, `joint_bound`](../lean/RectangleRamificationTree.lean)

Modulo 9 each cube belongs to $\{0,1,-1\}$. On a face the two diagonal sums of these centered values lie between $-2$ and $2$, so their congruence implies integer equality. In particular every face has an even number of nonunit cells. A finite modulo-nine certificate supplies the parity used in the tree enumeration. Applying the same test to the reductions of 3-adic roots proves the joint upper bound for primitive ordered integer values that are local cubes. [`even_face`, `layout_shapes`, `local_bound`](../lean/RectangleRamificationTree.lean)

## Exact local witnesses

The certificate stores six integer marks for each of the 295 pairs by indexing six explicit mark sets. Multiples of $27^5$ added on the two axes enforce positivity and strict ordering. Direct integer checks establish distinctness, content one, the displayed masks and factorizations $V_{ij}=3^{3k}u$ with $u\equiv\pm1\pmod{27}$. Hensel's lemma at $1$ or $-1$ supplies a cube root of $u$ in $\mathbb Z_3$. All nine cell roots thus exist simultaneously, and the valuation test reads the flags of their opposite-corner products. These witnesses settle local attainability. Existence of a positive ordinary integer or rational nine-cube grid remains open. [Hensel lift](../lean/EdgeProductThreeControls.lean) · [`joint_attained`, `local_root_bit`, `local_iff`](../lean/RectangleRamificationTree.lean)

Lean 4.33.1 checked the module against the `formal-conjectures` pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. All 23 axiom reports use subsets of `propext`, `Classical.choice` and `Quot.sound`. The finite tables use kernel reduction. [Proof and axiom reports](../lean/RectangleRamificationTree.lean)
