# Finite weight lists in the balanced four-row 6:6 cases

Nolan Downard and Dot, December 10, 2026. Hand restriction for a convex-separated weighted \(6{:}6\) switch that has a four-block measured view among four distinct views. Use the [minimum-line hull theorem](Minimum-Projection-Lines.md). This covers the two balanced row-count cases; the [alternating companion](Alternating-Six-Weight-Ratios.md) covers the remaining four-block case under convex determination. The possible existence of switches, and cases with five or six blocks in every view, are not settled here.

In either balanced case the eight alternating hull atoms all have one weight \(w>0\), since one row is \(1{:}1\). Every row's interior atoms have net weight zero. The shape of the four interiors has two possibilities.

## One row contains all four interiors

In a transverse view, these four distinct centers project to distinct scalar coordinates: their \(x\) coordinates are the same and a transverse normal has nonzero coefficient of \(y\). Thus a projected block containing any one interior atom contains otherwise only hull atoms, each of weight \(w\). Balance expresses the interior weight as a positive integer times \(w\). A block has at most three atoms of either sign because each center requires distinct partners in the other three views, so the interior weight is \(w,2w\), or \(3w\). The two positive and two negative interior weights sum to the same number on their common row. Up to reordering within a sign, the only way these two weight multisets can differ is \(\{w,3w\}\) versus \(\{2w,2w\}\).

## Two rows contain one opposite-sign interior pair each

Let the two pair weights be \(a,b>0\). The signed switch is the sum of three unit-mass sign patterns with multipliers \(w,a,b\): the hull, the first interior pair, and the second interior pair. Each projected block gives an integer equation \(Aw+Ba+Cb=0\), where \(|A|\le3\) and \(B,C\in\{-1,0,1\}\).

The block rows \((A,B,C)\) have rank at most two because they annihilate the positive triple. They cannot have rank zero: each interior pair has distinct projections in every transverse view. If the rank were one, its generating row would have both \(B,C\ne0\) for the same reason. Therefore every block would satisfy one fixed relation \(B=C\) or \(B=-C\). This would make the two signed unit-pair projections agree, or agree after sign reversal, with the same choice in **every** transverse view. In each such view each pair is nonzero, so a fixed matching of its two colored centers would persist. A corresponding pair of centers on different rows cannot have the same normal coordinate in two independent views. This contradiction proves rank two.

Take the cross product of two independent integer block rows. It spans the one-dimensional nullspace and, after reversal if necessary, has positive coordinates. Its \(w\) component is a difference of two products of entries from \(\{-1,0,1\}\), hence is one or two. Its \(a,b\) components each have positive absolute value at most six. Therefore, after common scaling, one may restrict to
\[
w:a:b\in \{1,2\}\times\{1,2,3,4,5,6\}^2.
\]
This is a finite necessary list, not a claim that any candidate is realizable. Together with the alternating companion it removes continuous mass ratios from every convex-separated \(6{:}6\) case with a four-block measured view on a convex-determining menu.
