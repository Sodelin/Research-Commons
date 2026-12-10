# Case index: every one-six-fiber weighted 6:7 profile is impossible

Nolan Downard and Dot, December 10, 2026. Assume four distinct planar projection directions and a signed measure on six positive and seven negative centers, all thirteen distinct, with strictly positive absolute weights. Assume exactly one measured view has six fibers and the remaining three have five. The following proof does not require convex separation.

Call the six-fiber view S. A five-fiber view has one of four exceptional block lists (all other blocks are 1:1): A = 2:3; B = 2:2 + 1:2; C = 2:1 + 1:3; D = 2:1 + 1:2 + 1:2. These ratios count atoms. They are obtained by allocating one extra positive and two extra negatives after giving each fiber one of each sign.

1. No A can accompany S by the [previous at-most-one single-exception-view theorem](https://github.com/Sodelin/Research-Commons/blob/842e145cb1dcfc0134db433a6a050cb2529edcfb/research/2026-12-10-proofbridge-six-seven-endpoints-and-midpoint-cycles/six-seven-at-most-one-exception-cofiber.md).
2. The split in S fixes the signed weight count vector. Translate its split line to x=0; the other three projected tier moments then agree after rescaling the linear forms. A zero normalized tier-moment vector is excluded by [the pinned-centroid argument](six-seven-virtual-ordinary-centroid-filter.md): its virtual ordinary/reverse incidence cases include all three reverse views.
3. The remaining three-view multiset of B,C,D is exhausted by the following hand arguments:

| Multiset | Obstruction |
|---|---|
| BBB | [All B](six-seven-one-six-all-B-obstruction.md) |
| BBC | [Two B and one C](six-seven-one-six-two-B-one-C-obstruction.md) |
| BBD, BDD | [B and D with no C](six-seven-one-six-B-D-obstruction.md) |
| BCC, BCD | [One B, at least one C](six-seven-one-six-one-B-one-C-obstruction.md) |
| CCC | [All C](six-seven-one-six-all-C-obstruction.md) |
| CCD, CDD | [C and D with no B](six-seven-one-six-C-D-obstruction.md) |
| DDD | [All D](six-seven-one-six-three-D-obstruction.md) |

The [split grammar](six-seven-one-six-split-grammar.md) records the shared algebra: distinct split vectors have no three collinear, and a genuine pair-of-splits identity is a reassociation of three positive leaf weights. Labels matching each other twice would coincide in the plane, which is forbidden.

Earlier work excluded four or fewer fibers under convex separation, and two, three, or four six-fiber views without it. A remaining convex-separated 6:7 switch must therefore have all five-fiber views. No conclusion follows for all-five in general, for 7:7, for continuum competitors, or for weighted switches on fewer than four views.

