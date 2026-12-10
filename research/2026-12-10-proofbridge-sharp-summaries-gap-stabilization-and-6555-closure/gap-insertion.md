# Upward gap insertion and eventual constant excess at fixed winding

For integer a≥2, allow offsets {0,1,a,a+1,a+2} and signed profile (am,−(a+1)m,0,m,0), with integer winding m≥1. Let c_0,c_1,c_a,c_D,c_T be a realizing cycle's canceled-pair histogram, D=a+1, T=a+2, and k the sum of the five counts. The following are exact.

1. If a>2k−m+1, a realization at a can be enlarged to gap a+1 preserving the entire cancellation histogram and winding. Its row count increases by exactly m.
2. Using the companion downward contraction, for this fixed histogram feasibility is constant over all a≥max(2,4k−m+2): it suffices to test that one gap.
3. At each fixed winding m, the minimum row count is exactly linear in a beyond the explicit threshold max(7,7m−6): there is an integer kappa_m with N(a,m)=(a+1)m+kappa_m for all such a. This is eventual linearity in the **gap a with m held fixed**, not a slope statement as m grows.

## Index maps and seam marks

Use the companion square-grid annular lift, with row and column indices (i,j), physical label ai+j, and deck (1,−a). A row-to-column edge at offset 0,1,a,D,T increases the second index by d=0,1,0,1,2 respectively. Reserve an insertion seam s modulo a. Ordinary edges are +0 and −1. Mark a phase as forbidden for a selected a edge or a selected negative-0 edge whose row phase is that phase; also mark the phase one above the row of each selected T edge. A matched a/T crossing has its a row exactly one above the T row, so the two marks are identical. Hence, writing C for the number of crossings, the number of forbidden seams is at most

    c_0 + 2(c_a+c_T) − C  ≤  2k−m+1.

The last step uses the paired-crossing bound C≥m−1. Positive-1 and either sign of D need no marks in the expansion. Both signs of a,T are covered.

Choose an unmarked seam represented by an integer s. Reindex old rows and columns using

    g_R(j)=j+floor((j−s)/a),   g_C(j)=j+floor((j−s−1)/a),

and retain the first index i. Each map is strictly increasing and has period increment a+1, so each induces an injection on its row or column quotient into the new deck (1,−a−1). For instance, if two new vertices of one kind differ by a multiple of the new deck, an old deck shift by the same integer aligns their first indices and compressed second indices, and strict increase then identifies the old representatives.

The change in vertical edge increment is the difference of the two floor terms:

    g_C(j+d)−g_R(j)−d
       = floor((j+d−s−1)/a)−floor((j−s)/a).

It vanishes for d=1. For d=2 the only change occurs if j+1≡s, a forbidden T mark. For d=0 the only change occurs when j≡s, a decrease by one. Such a selected edge at an unmarked seam can only be ordinary positive 0: offset a and negative 0 were marked. Thus each remaining edge retains its new-menu offset and sign.

## Splice and winding count

For a selected +0 at old R(i,j)→C(i,j) with j≡s, the mapped endpoints have second coordinates t=g_R(j) and t−1=g_C(j). The new row index t−1 and new column index t are the missing images of the two maps in this cell: for example g_R jumps over t−1 before j, and g_C jumps over t after j. Replace the old arc by

    R'(i,t) → C'(i,t) → R'(i,t−1) → C'(i,t−1),

using +0, −1, +0. These inserted row and column vertices were not used by any embedded old vertex; distinct splices give distinct vertices of each kind modulo the new deck. Therefore expanding these disjoint edge locations in one connected simple cycle preserves both simplicity and one component.

Exactly m such splices occur. In the lifted original circle, total vertical index displacement is −am; the directly mapped old endpoints now differ by −(a+1)m. All unspliced edges preserve their old vertical increments, and each of the spliced locations has mapped endpoint increment one less than the old one. Telescoping their changes around the circle gives exactly m occurrences. Each splice adds one ordinary +0 and one ordinary −1, preserving the cancellation histogram and giving the stated profile at a+1.

## Consequences and limits

The companion contraction ([the companion gap contraction](gap-contraction-m4.md)) preserves the histogram whenever the larger gap is above B=max(2,4k−m+2). Thus any realization above B contracts to B. Conversely B>2k−m+1, since 4k−m+2 exceeds 2k−m+1 by 2k+1. Therefore a realization at B expands to all larger gaps by this theorem.

The known primitive seed plus m−1 copies of the unit winding return has row cost (a+1)m+2(m−1) for a≥7. Thus only k≤2m−2 are relevant to the minimum in that range. For each such histogram, its feasibility threshold B is at most max(2,7m−6). All the finite candidate histograms consequently have fixed feasibility beyond max(7,7m−6), making the minimum kappa_m constant there. In the particular m=4,k=4 question, since the insertion threshold is 5 and the contraction threshold is 14, a single exact result at a=14 already governs all a≥6; the full small base is still independently replayed.

These are hand geometric arguments. The standalone package-free Node checker verifies 201,708 local edge comparisons, 2,884 literal insertions, and 2,884 insertion/deletion round trips up to translation, with native exit zero. They independently exercise the formulas but are not the proof of universal validity. No Lean verification is claimed.
