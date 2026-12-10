# Exact winding-eight law for all adjacent gaps a≥10

Let a≥10 be an integer, put D=a+1,T=a+2, and prescribe signed profile (8a,−8D,0,8,0) on offsets {0,1,a,D,T}. The minimum row count of a simple connected alternating bipartite cycle is
$$
\boxed{N(a,8)=8(a+1)+10}\qquad(a\ge10).
$$
Thus the eventual fixed-winding excess is κ₈=10. The scope is winding eight and the stated adjacent menu, not all windings or a new claim about a≤9. Verification is a hand seam argument and exact finite replays, not a full Lean formalization.

## Lower bound

Use proofbridge-2026-12-10-2115-five-offset-winding-eight-k9-obstruction-README.md, SHA-256 **c188df8a5c3583e791c3174fb97c653e03224eaaeed4ac04a93abfcca3c4ac2f**. Its all-even saturation prerequisite excludes k≤8, and it closes excess k=9 by a C7 exact negative projection at gap30 and direct supplements a=10,11, together with the gap-independent C8 type/mark evaluation and rigid suffix contradiction. Its two complete independent source files are respectively SHA-256 1fecd0a63d05e0c7a0f9e294bbd29bf86a96efd5a5075b4c55f8dccd8709c63c and 99608a24b554ef479f1a01edbd81ad70959c473a6e43e8734e68f1f685810a34. This gives N≥8D+10 for every a≥10. No k10 negative case proof is a prerequisite here.

## Standalone upper witnesses

The companion proofbridge-2026-12-10-2145-five-offset-winding-eight-exact-literal-upper.js (SHA-256 **67b097aa794bbbad3d3b2dcb85af68bfa68aa5ce36f92de7b4550c39e0e578ec**, canonical UTF-8, one terminal LF) encodes five literal row words. A two-digit token selects positive/negative indices into [0,1,a,D,T]; Ij repeats the ordinary pair (0,1) on j rows, and sj skips j unused rows. At each selected row r the directed column arc is r+positive→r+negative, the globally reversed alternating convention. The independent verifier checks distinct rows, one in-role and out-role per used column, exact signed counts, and traversal of one connected cycle. No solver or local-shape assumption is used in this certificate.

| Gap a | Rows |
| ---: | ---: |
| 10 | 98 |
| 11 | 106 |
| 12 | 114 |
| 13 | 122 |
| 14 | 130 |

All five words have canceled histogram (c₀,c₁,c_a,c_D,c_T)=(0,0,6,0,4) and seven matched crossings with counts (++ ,−−,up,down)=(4,1,0,2). The verifier checks this directly from the selected T row and a edge one row above. A native replay `node winding-eight-exact-literal-upper.js` exited 0 in 0.077s; it also executed and verified six consecutive seam insertions for a=15,…,20. The finite 15–20 data are a regression for the constructive map, not the proof of the infinite tail.

## Exact upward witness transfer

Use the same annular row/column coordinates as in proofbridge-2026-12-10-1815-five-offset-gap-insertion-README.md. Starting at a=14, and thereafter, mark the a-row phase of every selected a edge and one level above each selected T row, modulo the current a. There are twelve selected a edges and eight selected T edges. In each of the seven matched pairs the two marks coincide, so the forbidden set has size at most 12+8−7=13. No negative zero edge is present. For every a≥14 choose an unmarked residue s.

Keep index i fixed and reindex row and column second indices by
$$
g_R(j)=j+\lfloor(j-s)/a\rfloor,\qquad
g_C(j)=j+\lfloor(j-s-1)/a\rfloor.
$$
These strictly increasing maps intertwine the old/new decks (1,−a) and (1,−a−1), so induce injective maps of the old row/column vertices. The vertical increment d is 0 for 0 or a, 1 for 1 or D, and 2 for T. The only possible change for d=0 is at row phase s (−1 increment); selected a is protected by its own mark. The only change for T is if its row-plus-one phase equals s, also forbidden. Labels 1 and D have d=1 and never change vertical increment. The exceptional horizontal increments stay the same, so their labels in the new menu are exactly a+1,D+1,T+1 with the same signs.

For an ordinary +0 on the seam the mapped endpoints in its cell have indices t and t−1. Replace it by +0,−1,+0 through the new column t and row t−1. These are precisely the missing images of the two monotone maps on that seam. They are fresh in their respective row/column sets and distinct for different seam sites modulo the new deck. This splices a path into a single simple cycle. If b such paths are spliced, new signed counts are (8a+b,−8D−b,0,8,0) in the new gap. Since the new D is D+1 and the signed first moment of a cycle is zero, b=8. Each splice adds one row, so preserves k=10 and all cancellation counts.

Any old matched T/a pair occupies two lifts in the same i at levels j,j+1; the separating phase j+1 was forbidden, so the pair remains consecutive. The strictly increasing row reindexing cannot make previously nonadjacent T/a levels adjacent in that same i, or turn the reverse ordering into a pair. This condition is well defined under deck shifts, which are intertwined. Therefore all seven pairs and their signs are unchanged. The same ≤13 forbidden bound applies at every subsequent step. The a=14 word thus yields every larger integer gap with exactly 8(a+1)+10 rows. Together with the lower certificate and the four smaller literal seeds this proves the theorem.
