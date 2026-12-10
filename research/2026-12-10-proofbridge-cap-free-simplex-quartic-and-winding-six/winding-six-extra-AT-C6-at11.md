# Winding-six extra-a/T: the six-crossing branches at a=11

Let a=11, D=a+1 and T=a+2. For the signed profile (6a,−6D,0,6,0) on {0,1,a,D,T}, there is no simple connected cycle with excess k=7 whose extra cancellation pair is at a or T and whose paired crossing count C is 6. The C=5 branches are not asserted here.

## Ten necessary templates

The paired-crossing bound gives c_a,c_T≥3 and 5≤C≤6. When C=6, oriented smoothing gives an incidence tree with six essential degree-one vertices and one disk; this is the parity/winding argument of [verified even-winding saturation obstruction](https://github.com/Sodelin/Research-Commons/blob/99783bdbe15eca6ca581962f38939caed78a5b8e/research/2026-12-10-proofbridge-unrestricted-radial-even-windings-and-6555/even-saturation.md). The label with four cancellation pairs has exactly two unmatched edges; the other has none. Let α and τ denote the counts of positive unmatched a and T. An up arm needs a local unmatched −a or +T, or else it is a null triangle on the one disk. Thus each up link connects two vertices among the vertices of the eligible marks and the disk. Since this is a tree, there are at most as many up links u as eligible marks. A single disk cannot support two arms, as each unsupported arm forces the entire disk to be its own triangle. With p,n,d the numbers of ++, −− and down links, exact sign balance gives

    p=c_T−τ−u,    n=c_a−(2c_a−C−α)−u,    d=u+c_a−c_T+τ−α.

Nonnegativity and the up cap leave precisely these necessary options:

    extra a: τ=0, (α,u)=(0,0),(0,1),(0,2),(1,0),(1,1);
    extra T: α=0, (τ,u)=(1,0),(1,1),(2,0),(2,1),(2,2).

## Exact local ports and shared row restrictions

For an up at T row r, RR support can only be unmatched −a on r or +T on r+1; CC support can only be unmatched +T on r−1 or −a on r+2. To see this use the same port coordinates as the even-saturation proof: other unmatched signs would repeat an original edge, smoothed or original D would use the occupied companion port, and the ordinary incidences make the local triangle. A row sweep knows the r and r−1 status when it finds the up at a row r+1, and resolves the r+1/r+2 status when the next integer row is processed. In particular future +T requires a selected +T on r+1 and no a at r+2; future −a requires no T on r+1 and a selected −a at r+2. The exact register counts at most one unsupported arm total.

Two adjacent mixed crossings cannot occur. Up following up or down following down gives consecutive same-kind arms with consecutive companion arms, hence parallel crossing links in the incidence tree. Opposite mixed types with neighboring T rows require two incoming RR incidences or two outgoing RR incidences at the shared row; their original a and T signs at that row would already have the same role. The replay also directly prohibits duplicate column roles and repeated row labels.

## Finite closure

The code is the exact row-frontier method of [winding six zero one bases](winding-six-zero-one-bases.md) and the exact far-endpoint compression described in [winding six D gap11](winding-six-D-gap11.md). It keeps exact remaining exceptional counts, crossing/sign registers, previous T sign, and the already supplied/pending support bits at local up links. It accepts a closure only when the unique component is complete and all registers and pending remaining support pass. For a final crossing, the support and unmatched-sign tests use the virtual empty next row. All keys are exact word comparisons; any memory or visit cap is a failure, not an exclusion.

Run `node --expose-gc --max-old-space-size=350 winding-six-extra-AT-C6-at11.js`. SHA-256 74a74364ea223d4ac1c8dab32efd9dd4cbffc7247a0b3859758094fe5014d42d. The ten branches close without native caps, with maximum 5,296,814 visits and 4,020,184 exact keys. This is a hand reduction followed by exact finite integer computation, not a kernel proof.

## Independent hand exclusion of the two-up subcases (all a≥2)

The two up edges in this case join the two eligible marked components and the disk. The disk is one local triangle and hence a leaf of those two edges. Their center must be one unmatched edge supporting both arms, once at a row port and once at a column port. Both other up arms lie outside the shared-mark component.

For extra a, a central unmatched −a at row w supports RR at T row w and CC at T row w−2. The central chain, its other incidences being forced ordinary, is

    R(w+a−1) → C(w+a−1) → C(w+a) → R(w) → R(w+1) → C(w+1).

This template has n=0, no original −D and no other mark in the center. Incoming −1 to R(w+a−1) uses C(w+a), already occupied, so its preceding incidence would have to be RR down from R(w+a). But the incoming edge at that down upper row must be −1: −D is unavailable, −a would reverse the crossing's original positive a, and adjacent mixed ports cannot be used. It needs C(w+a+1), already used by the other (CC) arm of the up with T row w. Contradiction.

For extra T, a central unmatched +T at row w supports RR at T row w−1 and CC at T row w+1. The central chain is

    C(w) → R(w−1) → R(w) → C(w+T) → C(w+T+1) → R(w+T).

An incoming ordinary +0 at C(w) and an outgoing +0 at R(w+T) would use occupied incidences. If C(w) is entered instead by a CC down from C(w+1), the CC down source requires incoming +0 from R(w+1) (plus D uses its RR source, plus T reverses its original T, and adjacent mixed ports are forbidden). That row already belongs to the other RR up arm at T row w+1. Likewise if R(w+T) leaves by a RR down to R(w+D), that down lower row requires outgoing +0 into C(w+D) (plus D uses its CC destination, plus T reverses its original T). That column is already used by the other CC up arm at T row w−1. Thus both exposed ends require distinct +D arcs in addition to the central +T. The one same-minus crossing supplies at most one minus D to this component (the tree links distinct vertices), so its horizontal degree cannot be one. Contradiction. These hand subcases are not needed for the finite replay; that replay deliberately includes them.
