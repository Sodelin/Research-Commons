# Six-versus-seven also cannot have four six-line views

Nolan Downard and Dot, December 10, 2026.

**Claim.** A signed planar atomic measure with six positive and seven negative centers, all thirteen distinct, arbitrary positive absolute weights, and four distinct zero projected marginals cannot occupy exactly six lines in every measured view. This argument does not require convex separation. Combined with the separate four-line obstruction under convex separation, it leaves only five/six-line profiles with at least one five-line view.

With six occupied lines, every positive atom is alone on its side of its block. There is one \(1{:}2\) block, with one positive singleton of weight \(a+b\) and negative pair of weights \(a,b>0\), and five equal-weight \(1{:}1\) blocks. Thus the global signed count-by-weight vector is \(\delta=e_{a+b}-e_a-e_b\), with positive and negative parts disjoint because \(a+b>a,b\). It determines the three role masses (including possible repetition of the light weight), which are the same in all four views. A pair of distinct centers can share a measured line in at most one view. Let \(m_w=\min(n_w^+,n_w^-)\). The five singleton blocks give \(\sum_wm_w=5\); all singleton matches preserve weights. If a role tier \(w\) has \(m_w>0\), each label on its nonexcess side is in a singleton block in all four views, needing four distinct equal partners. Hence \(m_w+|\delta_w|\ge4\).

If \(a\ne b\), each of the three role tiers has \(|\delta_w|=1\), so any shared role tier would use at least three common singleton slots. With budget five, at most one of these tiers can be shared, leaving two of the three exceptional roles filled by the same unique labels in all four views. These two labels form a repeated pair, impossible.

If \(a=b\), call this light weight \(a\), and call \(2a\) heavy. Four different negative light pairs require at least four light labels, hence \(m_a\ge2\). If \(m_{2a}=0\), the lone positive heavy has to use eight distinct negative light labels over its four split views, while there are at most \(m_a+2\le7\). So \(m_{2a}>0\), giving \(m_{2a}\ge3\). The budget forces exactly \(m_a=2,m_{2a}=3\); there are two positive and four negative lights, four positive and three negative heavies.

Each of the two positive light labels meets all four opposing lights in its four singleton blocks; therefore each negative light participates in exactly two singleton matches and exactly two splits. The four negative light pairs form a simple 2-regular graph on their four labels, hence a cycle \(Q_0,Q_1,Q_2,Q_3,Q_0\). Put \(d_i=Q_{i+1}-Q_i\) with indices modulo four. These are the four measured line directions because edge \(i\) is one split pair, so they are pairwise nonparallel. In that view the two remaining negative lights are the endpoints of edge \(i+2\), and each must match one of the two positive lights, say \(P_0,P_1\). The assignment of \(P_0\) to one endpoint of each cycle edge picks each vertex exactly once; orienting toward the selected endpoint gives a consistent directed cycle. After swapping the names \(P_0,P_1\) if needed, in view \(i\), \(P_0\) matches \(Q_{i+2}\) and \(P_1\) matches \(Q_{i+3}\).

With \(D=P_1-P_0\), these parallel pairs imply \(D-d_{i+2}\parallel d_i\). View \(i+2\) also gives \(D-d_i\parallel d_{i+2}\). The two directions are independent, so the two affine lines for \(D\) intersect uniquely in \(d_i+d_{i+2}\). Thus
\[
D=d_0+d_2=d_1+d_3.
\]
The four side vectors sum to zero, hence \(D=0\) and the positive light labels coincide, contrary to the assumed distinct centers.

This is a hand incidence and affine-geometry proof; it does not treat profiles that include a five-line view, seven-versus-seven, or arbitrary measurable competitors.
