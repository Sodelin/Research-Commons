# Uniform constructive upper bound for the five-offset straight ray

For every integer a≥7 set S={0,1,a,a+1,a+2}. Let N_a(m) be the shortest row count of a simple connected alternating cycle on these offsets with signed profile (am,−(a+1)m,0,m,0) for integer m≥1. Put

    P=8(a−2), C=8a²+3a−37, m−1=kP+r with 0≤r<P.

Then N_a(m)≤a+1+kC+r(a+3). In particular limsup as m→∞ of N_a(m)/m is at most C/P for every a≥7. The bound is a construction, not an equality beyond the separately verified a=7,8 slopes.

## Words and how to check a macro

Abbreviate D=a+1 and T=a+2; write I=(0,1), J=(0,a), B=(D,1), L=(0,T), E=(T,1), F=(a,1), and s for a skipped row. A pair (u,v) at row x introduces a directed arc between its two columns x+u→x+v, from its positive to its negative column role. Distinct rows are automatic; a column may serve at most once in each role. In this directed column graph a connected simple directed cycle is exactly a connected alternating bipartite cycle once the distinct rows are restored. The argument below constructs open paths; by treating each existing path as an arc from its initial plus column to its terminal minus column, the display proves both sign-role uniqueness and absence of premature closed components. An expression i→…→j denotes the whole unit chain through consecutive increasing integers, including the empty chain if i=j.

Let H be the common frontier consisting solely of one past path from column a−1 to column 0, both coordinates measured from the next row. Neither endpoint has its opposite role yet filled; all other used columns lie behind the frontier. The base word B I^a makes the simple cycle D→1→…→D and has the target profile at m=1. After its prefix B I, the relative frontier is H. Therefore any number of verified H-to-H words can be inserted between that prefix and the suffix I^(a−1).

All the loops below start with I^(a−3), which extends the minus endpoint of H to the new row 0 and leaves the other endpoint at relative column 2. This is the state 2→0.

## Three large-step ingredients

After I^(a−3), word U runs the following blocks, each of width a (skips count toward width but not row cost).

1. J B² I^(a−4) L. The two absolute paths measured from this block's start are a+2→2→0→a and a+3→3→…→a−1→2a+1. After shifting by a this gives 2→0 and 3→a+1.
2. For j=0,...,a−5, use J I^j B³ I^(a−5−j) L. At j=0 the paths after including the entering arcs are a+2→2→0→a, a+3→3→a+1, and a+4→4→…→a−1→2a+1. At j≥1 the incoming arcs are j+1→0, j+2→1, j+3→a+1. The full paths are a+j+2→j+2→1→…→j+1→0→a, a+j+3→j+3→a+1, and a+j+4→j+4→…→a−1→2a+1. In both cases the shifted outgoing arcs are j+2→0, j+3→1, j+4→a+1. The paths are disjoint because their interior columns use disjoint subintervals below a, and the distinct endpoints greater than or equal to a are a, a+1, a+j+2, a+j+3, a+j+4, 2a+1 (for j=0 use the same list).
3. J I^(a−4) B² s. The paths are 2a−2→a−2→1→…→a−3→0→a and 2a−1→a−1→a+1. The output is a−2→0 and a−1→1.
4. J I^(a−3) B s. The only path is 2a−1→a−1→1→…→a−2→0→a, with output H.

After I^(a−3), word V runs J E F I^(a−4), of width a−1, then J I² E F I J s^(a−7) I⁴ B s, of width a+6. The first block's paths are a+3→2→0→a and a+2→3→…→a−1. Thus its relative output is 4→1 and 3→0. The second block's only path is

    2a+5 → a+5 → 4 → 1 → 2 → 3 → 0 → a → ... → a+4 → 5 → 6 → a+6,

whose coordinates are all distinct, whose internal columns are below a+6, and whose shifted output is H.

After I^(a−3), word Z runs L F s^(a−2) B s, of width a+2. Its only path is 2a+1→a+1→2→0→a+2, whose shifted output is H.

In every listed block, the displayed paths include all macro edges and entering paths, and their internal columns are strictly below the block's width. Consequently nothing except the displayed endpoints can constrain the next block, proving all steps for every a≥7. Signed offset counts and selected-row costs are

    word    (p_a,p_D,p_T)          cost
    U       (1−a,3a−7,3−a)         a²−5
    V       (−1,1,2)               2a+8
    Z       (1,1,−1)               a.

The word U V^(2a−4) Z^(3a−5) thus has projection (0,P,0), costs C rows, and returns to H. Equal entering and exiting endpoint displacement implies zero moment for its full profile: existing path and final shifted path have the same sum of directed column differences, so the new row differences add to zero. The profile sum is zero independently. Thus the other two profile coordinates are p_1=−DP and p_0=aP. This proves the P-step pump structurally for every a≥7, independently of any assertion that it is optimal.

## Filling all residues

The unit-gain pump W is I^(a−3) J B s^(a−2) L F s^(a−2) E s I. After the initial I run, the remaining block has width 2a+3 and its only path is

    3a+2 → 2a+1 → a+2 → 2 → 0 → a → 2a+2 → 2a+3.

It returns to H, costs a+3 rows, and direct sign counts give (a,−D,0,1,0). Inserting k large pumps and r unit pumps into the base word proves the claimed upper bound for every m≥1.

## Verification scope

The universal claim rests on the explicit path calculation. The companion package-free Node script independently checks signed profiles, distinct column roles and the actual connected walks for a=7,...,50, including 220 open-walk checks and 308 complete cycles. No assertion of optimality for a≥9 or any Lean certification of the whole construction is made.
