# An A-view cannot join only B/C five-line views in weighted 6:7

Nolan Downard and Dot, December 10, 2026.

**Claim.** A signed atomic measure on six positive and seven negative distinct planar centers, with all absolute weights positive, cannot vanish under four distinct directions with one five-line A view (sole nonsingleton block \(2{:}3\)) and the other three five-line views each B (\(2{:}2+1{:}2\)) or C (\(2{:}1+1{:}3\)). No convex separation is needed. This is a hand proof, including a shorter proof of ABBB.

Let \(s_0=-\delta\) be the opposite of the global signed weight-tier count. Its sizes are \((2,1)\) or \((3,2)\) because the A block has two positive and three negative labels and all other A pairs match equally. If the sizes are \((2,1)\), mass balance makes \(s_0\) a split vector and the A block refines into one ordinary split and one equal-weight match. All other A pairs match weights, so the earlier virtual-ordinary B/C profile exclusions apply. Those proofs use the reference ordinary view only through the specified split and equal-weight pairs.

Suppose now the sizes are \((3,2)\). Translate so the global unweighted signed position sum is zero. Then the A exceptional line passes through the origin and its projection form is in the kernel of the linear tier-moment map \(M\). Thus \(M\) has rank at most one. Every B moment is nonzero: a zero trade would give \(s_0\) equal to a split vector. Every C moment is likewise nonzero because its opposite compound count vector is \(s_0+p\) of sizes \((3,1)\), where its reverse split vector \(p\) has sizes \((2,1)\); thus \(p\ne s_0\). The map has rank one.

If there is a B view, take its primitive signed balanced trade vector \(d\). The rank-one B/C alignment gives the same \(d\) in every B and fixes the reverse vector in every C to \(r=s_0+d\). In particular \(M(\ell)=\ell(U)d\) for a point \(U\), and all B trades and C compounds occur on lines through \(U\). Since \(\ell_A\) is in the kernel, \(U\) also lies on the A exceptional line. If there is no B view the rank-one no-two-C-splits argument in the CCCC proof gives one common reverse vector \(p\), so \(M(\ell)=\ell(U)(p-s_0)\); again every compound and the A line pass through \(U\).

Let \(b\) be the number of B views among the three. The relevant four lines through \(U\) have \(3+2b+3(3-b)=12-b\) negative incidences. In four distinct directions only the atom at \(U\) can repeat and it saves at most three distinct labels. For \(b=0,1\), at least \(9-b>7\) negatives are required, impossible. For \(b=2,3\), more than seven negative incidences force \(U\) to be a negative atom. Their \(2+2b+(3-b)=5+b\) positive incidences then all need distinct labels, more than six. This exhausts the profile.

