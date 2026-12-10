# Symbolic annular-local component screen for eventual winding-six excess seven

Fix integer a≥12, D=a+1, T=a+2, and the signed ray at winding six. This screen concerns k=7, C=5, and the extra cancellation pair at a or T, so the two exceptional cancellation counts are (4,3) or (3,4). Every actual cycle projects to at least one of **3,785** retained records (ordered crossing-link types and unmatched-mark placements), out of **324,240** candidate records across the 18 necessary sign/up templates. Records are not valid cycles, and their nonemptiness is not an existence claim. Six templates have no surviving record, which rules them out for every a≥12. In addition to the three hand exclusions in the two annular-path companion notes, the screen excludes these extra-a one-up templates:

    (α,τ,u)=(0,1,1), (1,0,1), (1,1,1).

For the fourth extra-a one-up template (0,0,1), just six crossing/mark records survive. Other histograms (including the one-disk case C=6) are not studied here. The screen does not determine the eventual κ_6.

## Annular topology and path records

Use the paired-crossing square-grid embedding and the port orientation in proofbridge-2026-12-10-1930-five-offset-annular-path-two-C5-prunes.md (SHA-256 84a03eb1c0f0abdc3f10d9162a44cd09f11109084f666e60b283874a7f639cde), and the +a-only source lemma in proofbridge-2026-12-10-1930-five-offset-annular-path-extra-A-prune.md (SHA-256 8bdc15b113ae003f1ae0521d1118da80b3c99f23aeda620707ffa059768a3437). In C=5 all six components are essential and positively oriented, and the crossing links form the path in their nesting order. At ++, the upper arm is higher; at −− the upper arm is lower. At an up crossing both arms point north in the small smoothing disk, with RR west of CC, so RR is higher in nesting (left side of the oriented curve). At a down crossing those directions reverse, so RR is lower.

The register enumerates five-link type words and assignments of the four unmatched marks to their six vertices, with indistinguishable repeats counted once. For each sign/up template the counts of links follow from the exact matched-sign equations. If p_v,n_v count the incident ++ and −− arcs at vertex v, the number of original plus-D edges there is

    1+n_v+unmatched negatives−unmatched positives−p_v.

This is horizontal degree-one balance. Negative values are impossible. The screen applies the established pure minus block/source requirements, marks on both eligible ends of an up, and the exterior-high suffix rules. A top exterior leaf or each lone −T component it forces in the suffix requires a distinct negative T immediately following the lower plus-D port on its left-side partner; such a partner's particular lower plus-D gets a flag. Local source and suffix tests here are necessary conditions, not attempts to reconstruct a cycle.

## Per-component symbolic block oracle

For each path vertex form a multiset of its exceptional arcs: original plus-D, unmatched signed a/T, its incident smoothed ±D, and its mixed row/column arcs. Everything else is ordinary +0 or −1. Map R(r) to z=2r and C(c) to z=2c−1. The two ordinary arrows both decrease z by one. For original ±a/T and original/smoothed ±D the signed z increments are 2t−1 or 1−2t according to sign. Mixed up/down RR or CC arcs have signed z increment +2/−2, and fixed even/odd source parity respectively. Thus every exceptional increment is 2u a+b, u∈{−1,0,1}, with fixed parity.

For at most h=6 exceptional arcs, enumerate every cyclic order (fixing one occurrence of one type first is an innocent rotation), and every physical order of the h ordinary blocks. A block is the consecutive decreasing z path from H_i after its preceding exceptional arrow to L_i before its own outgoing exceptional arrow. Paths of length zero are permitted. If L_i=2ℓ_i+ρ_i, its parity ρ_i is the source parity of the outgoing exceptional arc, and H_i=L_{i−1}+δ_{i−1}(a). Hence disjointness is exactly H_i+1≤L_j for neighboring blocks in their physical order. This is the block/difference-constraint oracle previously proved in proofbridge-2026-12-10-1845-five-offset-block-difference-oracle-README.md. It is applied **inside one smoothed component** only; distinct components are not jointly placed.

The following extra local conditions impose only lower/upper bounds 0 and 1 on the ordinary block's length, or enforce adjacency of exceptional types with block length zero.

* At an up RR arm, unmatched −a is immediately before it, or unmatched +T immediately after it. At an up CC arm the locations reverse. Each up uses the eligible larger label on both ends. These are the local up port conditions from the even-saturation proof; a C=5 essential arm cannot be an unsupported triangle.
* At a down RR arm, the only possible nonordinary edge immediately before it is unmatched −T, and immediately after it is unmatched +a. At a down CC arm those possibilities reverse. Indeed, a competing signed D incidence would use the companion arm's vertex; the other long label would reuse an original crossed edge in reverse; another immediately adjacent same-color mixed arm would either reverse that same crossing or make parallel links. All other continuations therefore use an ordinary arrow, encoded as a block length of at least one. A before/after candidate unmatched edge is allowed to be separated by ordinary arrows, which is permissive.
* After a smoothed minus-D arc at an upper −− row, there cannot be two ordinary arrows: +0 followed by −1 would enter its lower mate, which belongs to another component. Thus its next block length is at most one.
* After the flagged lower plus D from the exterior suffix rule, an unmatched negative T must follow immediately.

Any actual constituent circle passes every condition listed. If a component has more than six exceptional arcs, the screen does not check it at all; it is retained permissively. There is no omission of an over-limit case from the necessary cover.

## Why two concrete evaluations give a symbolic interval decision

For a fixed cyclic word and block order, convert every lower/upper block-length inequality and every successive-interval inequality to an integer difference constraint in the ℓ_i. Dividing by two and flooring is exact because ℓ_i are integral and every parameter coefficient before division is even. Every edge weight has form ua+v with |u|≤1 and |v|≤2, also for mixed same-parity arcs and for the extra 0/1 length restrictions; the replay checks this constant bound literally for each evaluated chart.

Such a system is feasible if and only if there is no negative directed cycle. Every simple such cycle has at most h edges, hence its parameter-independent intercept has magnitude at most 2h. A cycle of nonzero integral slope therefore has constant strict sign for every a≥2h+1, and a zero slope is always constant. Thus for h≤5 checking a=12 represents all a≥12; for h=6 it suffices to check a=12 and a=13. A component is rejected only when every cyclic/physical order fails at these representative values. This uses a proved symbolic cutoff for the individual integer difference constraints, not a short scan of the original cycle graph at two gap values.

## Finite arithmetic replay and precise limit

Run `node annular-local-block-screen.js`, source SHA-256 0bbf5717f3fb456280c9e2287441a77ffcc0a9a5c09182c25a35ca328f533565. The literal totals are 18 sign/up templates, 324,240 candidate records, 3,785 retained, 232 distinct component signatures encountered, 37,908 tested compact order charts, and 29 signatures over the local six-arc cutoff (all left permissive). The actual six zero templates are asserted by their complete count vector. This is exact integer finite computation+hand symbolic reduction, not a Lean formalization or a joint placement result. As a possible next step the remaining path records need only concatenate compatible adjacent constituents; no full permutation of noncrossing graph components remains.
