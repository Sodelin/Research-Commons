# One six-line view cannot coexist with two 2:2+1:2 views and one 2:1+1:3 view

Nolan Downard and Dot, December 10, 2026.

**Claim.** In a four-view zero-projection signed atomic \(6{:}7\) switch with all thirteen centers distinct and all absolute weights positive, the following profile is impossible: one six-line view S, two five-line views B each with exceptional groups \(2{:}2+1{:}2\), and one five-line view C with exceptional groups \(2{:}1+1{:}3\). This is a hand result, with no convex separation assumption.

Use the previous one-six all-B note's normalization and B/C alignment. The S ordinary split vector is \(s\), the common B ordinary split and C reverse split vector is \(r\), and the B trade vector is \(r-s\), with two positive and two negative entries counted by multiplicity and no same-weight cancellation within its trade multisets. The S split line is \(x=0\); B ordinary split lines meet at \(P=(0,0)\); B trade lines meet at \(U=(0,u)\) with \(u\ne0\), because the common signed tier moment vector is \(m=u(r-s)\ne0\). The C moment equation, summing its label counts \(+1,-2\), makes its positive-light/reverse block project to \(2u\) and its positive-heavy \(1{:}3\) compound block project to \(u\). Thus the C compound line also goes through \(U\), and its reverse line through \((0,2u)\). Any label recurring in two distinct lines through the same point must be that point.

The count vector \(s+r\) equals the three negative lights minus the positive heavy of the C compound block. The two binary splits must thus have one cancellation between a heavy and the other split's light (no cancellation would give four lights and two heavies; two cancellations are impossible since each heavy is above its own lights). There are two cases up to swapping the two lights of the bottom split.

### The S split is the bottom split

Write \(s=e_a+e_b-e_h\) with \(h=a+b\), and \(r=e_h+e_c-e_H\) with \(H=h+c\). Then
\[
r-s=2e_h+e_c-e_H-e_a-e_b.
\]
For this to be a \(2{:}2\) trade count, \(c\) must equal \(a\) or \(b\), so rename them to have \(c=a\). Thus the B trades are F \((h,h)\) versus G \((H,b)\), each at \(U\). The two B ordinary splits have F \(H\) versus G \(h,a\) at \(P\). The C compound line through \(U\) has F \(H\) versus G \(a,b,a\), and its reverse line has F \(h,a\) versus G \(H\). Here F denotes positive and G negative.

If \(U\) is F, then the G \(b\)-incidences through the two B trade lines and C compound line cannot repeat. When \(a\ne b\), those incidences require three G labels of weight \(b\), hence at least two F labels of weight \(b\) by \(\delta=-s\). The B trades require at least three F \(h\)-labels (four incidences on two lines, with at most one repeat at \(U\)); F also needs \(a\) and \(H\). This gives at least seven positive labels. When \(a=b\), there are five G \(a\)-incidences through \(U\), yielding at least three F \(a\)-labels by \(\delta_a=-2\); together with three F \(h\) and one F \(H\) this also gives at least seven.

If \(U\) is not F, the B trades require four distinct positive \(h\)-labels. With at least one F \(H\) and one F \(a\), all six positive labels are committed, so F \(H\) is unique. The two B ordinary splits force that label to be \(P\), while the C compound forces it to lie on the C line through \(U\). This line is not \(x=0\) and its intersection with \(x=0\) is \(U\ne P\). Contradiction.

### The B/C split is the bottom split

Write \(r=e_a+e_b-e_h\) with \(h=a+b\), and \(s=e_h+e_c-e_H\) with \(H=h+c\). Now
\[
r-s=e_a+e_b+e_H-2e_h-e_c.
\]
Again \(c=a\) after swapping \(a,b\) as needed to have a \(2{:}2\) trade. The B trades at \(U\) are F \((b,H)\) versus G \((h,h)\). The C compound at \(U\) is F \(H\) versus G \(a,b,a\), while its reverse is F \(a,b\) versus G \(h\).

If \(U\) is G, the positive \(H\)-label incidences in the two B trades and the C compound cannot recur, so F has at least three such labels. The G \(h\)-pairs in the two B trades need at least three G \(h\) labels, hence at least two F \(h\) by \(\delta_h=-1\). The C reverse needs two distinct F lights (of weights \(a,b\), even when equal). Total at least seven F labels, impossible.

If \(U\) is not G, those two B G \(h\)-pairs require four distinct labels, hence at least three F \(h\). With two F lights and at least one F \(H\), the positive budget is exactly full and F \(H\) is unique. It lies in both B trades, so is at \(U\). It is the ordinary heavy of S, whose split includes a G \(h\) label. But there are exactly four G \(h\)-labels, all on B trade lines through \(U\). None can lie on the S line \(x=0\), since these lines meet S only at the positive label \(U\). Contradiction.

This closes the stated profile only. Together with the other filters, a remaining one-six switch with at least two type B views must have exactly two B and a third five-line view of three-split type. No mass, direction or menu beyond those explicitly quantified is ruled out.
