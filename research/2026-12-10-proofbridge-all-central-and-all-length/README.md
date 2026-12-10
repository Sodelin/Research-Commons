# All central hexagons and exact all-length lattice midpoint cycles

Nolan Downard and Dot, December 10, 2026. Follow-up to [the sharp affine-reflection cutoffs and exact three-extra band](https://github.com/Sodelin/Research-Commons/blob/c03565fdc9accd827f4b31d33e3380b1d05a1809/research/2026-12-10-proofbridge-sharp-hexagons-BBBD-and-three-extra-band/README.md).

## Central hexagons: four versus five fixed directions

For every strict centrally symmetric hexagon reference, the original Gardner normals \((1,0),(0,1),(2,1),(-1,2)\) give a **local pairwise Hausdorff Lipschitz inverse using moments through degree 8**. The comparison hexagons only have to be strict and nearby; they need not be central. Projected vertices may tie. The new part is [degree-five detection of the odd tangent](all-central-odd-five-degree-eight.md), certified over the full singular curve by exact outward integer intervals. The even part uses parity and a prior degree-nine theorem. Eight is an upper bound, not a sharp four-ray claim.

Keep those four normals and add **any distinct fifth normal**. The [exact sharp cutoff](all-central-exact-five-ray-cutoff.md) is then 4 ordinarily, 5 on the displayed determinant-zero locus, and 6 at the affine-regular hexagon. Lower bounds still hold with all directions. This is not a statement about arbitrary five-normal menus.

For comparison, [Collowald et al., §6.1.1](https://storre.stir.ac.uk/bitstream/1893/29147/2/moments.pdf#page=11) give a numerical regular-hexagon example with five specially chosen directions. [Gravin et al.](https://arxiv.org/abs/1106.5723) use generic directions and higher moment orders in a different inverse-moment setup. These do not supply either fixed-menu local statement above. No external priority is asserted.

## Lattice midpoint cycles: exact at all lengths in the stated menus

Normalize to an integer menu containing \(0,1,2\), and set \(R=\max |t-1|\ge3\). For the profile \((m,-2m,m)\) at these three offsets and zero elsewhere, the exact minimum row count is
\[
N=2m+\left\lceil\frac{m-1}{R-2}\right\rceil,\qquad m\ge1,
\]
in either of the following cases:

- [One-sided outer offsets](sparse-midpoint-all-length.md): the offsets of radius at least \(R-1\) all lie on one side of the midpoint. Both inequalities are hand proofs. Its constructive upper bound alone holds without the side restriction for every lattice radius \(R\ge3\).
- [Unrestricted menus at radii 3 and 4](full-radius34-midpoint.md) and [radius 5](full-radius-five-midpoint.md): the lower bound follows from checked integer edge potentials on complete finite sweeps and holds for every \(m\), not a sample of lengths.

The matching lower bound for unrestricted \(R\ge6\) is not asserted. No nonlattice extension or general Gardner conjecture is claimed.

[Bebeacua et al.](https://arxiv.org/abs/math/0506334) count diagonal X-rays of individual permutations; [Hajdu–Tijdeman](https://pub.math.leidenuniv.nl/~tijdemanr/DiscTom.pdf) study lattice switching kernels. Here the objective is the smallest single alternating cycle with a prescribed signed offset histogram. The statements use the narrower model specified above.

[Verification and replay instructions](VERIFICATION.md).
