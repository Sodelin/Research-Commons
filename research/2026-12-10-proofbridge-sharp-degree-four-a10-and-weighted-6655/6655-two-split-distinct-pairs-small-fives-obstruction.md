# Different ordered split pairs in \(6,6,5,5\): both fives small are impossible

**Claim.** With positive absolute masses, distinct centers, and four distinct planar directions, a weighted signed \(7{:}7\) switch of profile \(6,6,5,5\), with two split-style sixes of different ordered split types and nonzero signed unweighted tier counts, cannot have at most two nonpair groups in both five-line views. No slopes or separation assumption. Larger five profiles remain open in this branch.

The count discrepancy is \(\delta=p_i-q_i\) in each split six, with \(p_i,q_i\) light-positive binary split points. Its positive length must be two, because a length-three difference has a uniquely determined ordered pair (read the largest root and both other occurrences on its sign). Swap signs to sort the four surplus masses as F \(A,B\) versus G \(C,D\) with \(A<C\le D<B\), \(A+B=C+D\). A split pair is either the same-root type pair at root \(A+B\), or a different-root one with one shared light \(X=C-A\) or \(Y=D-A\). In the latter case the reverse split has unshared light \(A\) and root \(C\) or \(D\), and the ordinary one has root \(B\) and unshared light the other of \(C,D\). These choices follow because the largest surplus mass must be the larger root, and the remaining positive mass must be a light of the lower split. Thus with both pairs different-root and truly distinct options, \(C<D\), and their ordered pairs are
\[
p_1=T(X,A),\ q_1=T(X,D),\qquad
p_2=T(Y,A),\ q_2=T(Y,C).
\]

Use the six axes \(x,y\). Let \(L=\operatorname{span}(p_1,p_2,\delta)\). The classes of \(p_1,p_2\) are independent modulo \(\delta\): otherwise their difference would be proportional to \(\delta\) by coordinate sum, giving three different collinear split points. Also \(p_1,q_1,p_2,q_2\) are precisely the split points in the affine plane of vectors in \(L\) of coordinate sum one, by the split-plane lemma (maximum root coordinate sections each hold at most two). In any other form the first moment modulo \(\delta\) is a combination of \(p_1,p_2\) with both coefficients nonzero, because that first moment in either original axis is its nonzero split gap times the corresponding \(p_i\) modulo \(\delta\). In particular the total signed label moment vanishes in at most one of the other directions.

If a five has at most two nonpair groups, a lone group would make its first moment proportional to \(\delta\), impossible. Both group discrepancies are in \(L\), by zeroth and first equations at distinct levels. In a \((3,5)\) grouping the triple's type must be one of those four split points; modulo \(\delta\) it would make the first moment proportional to either \(p_1\) or \(p_2\), impossible. Thus each small five has a \((4,4)\) pattern: two balanced trades or opposite ternaries by global signed label count zero. At most one five can have two trades because that forces total label first moment zero.

## Ternary fives

If a six uses the same-root option at \(K=A+B\), then \(K\) is the largest tier supporting \(L\), and its first-moment coefficient is nonzero in both fives (the other six, of the different-root option, has coefficient zero there). A pure ternary five would have both ternaries rooted at \(K\): its unsigned ternaries' size-two difference has \(\delta_K=0\), and at least one must reach \(K\). Their three-light multisets would differ by F \(A,B\) versus G \(C,D\), so they have one common light \(z>0\), giving root \(A+B+z>K\), impossible. Thus if a same-root option occurs, both fives cannot be small.

Otherwise use the two displayed different-root options. The maximum tier of \(L\) is \(B\) and \(\delta_B=1\), so the unsigned reverse ternary \(R\) of a pure ternary five cannot use tier \(B\), whereas the ordinary unsigned ternary \(S=R-\delta\) is rooted at \(B\). Indeed the highest-support tier in a ternary has coefficient zero or minus one, and for \(R,S\) at \(B\) those must differ by \(+1\). Since \(p_1,p_2\) have zero \(B\)-coefficient, \(R=\alpha p_1+\beta p_2\) has \(\alpha+\beta=2\) and both nonzero (read the first moment modulo \(\delta\)). Its largest possible tier \(D\) has coefficient \(-\beta\), so \(\beta=1=\alpha\). The root of \(p_1\) must be a light of \(p_2\) for \(p_1+p_2\) to be a ternary. Hence \(Y=C\), or \(D=A+C,\ B=2C\). The reverse ternary \(R=p_1+p_2\) has lights \(X,A,A\) and root \(D\); \(S=R-\delta\) has lights \(X,A,C\) and root \(B\). There cannot be two such fives since their first moments modulo \(\delta\) would both be proportional to the same \(R\), whereas independence of their forms makes those moment classes independent.

## The other five cannot use two trades at the resonance

For the remaining possible assignment of one pure ternary five and one pure-trade five, the difference direction in \(L\) after imposing zero signed label count is \(\operatorname{span}(p_1-p_2,\delta)\). In fact \(p_1-p_2=e_X+e_D-2e_C\). The two trade discrepancies are \(W=\alpha(p_1-p_2)+\gamma\delta\) and \(\delta-W\) with \(\alpha\ne0\), since otherwise the first moment would be proportional to \(\delta\). Their coordinates are integers. At \(B\) the first has coefficient \(\gamma\), and at \(D\) coefficient \(\alpha-\gamma\), so both parameters are integers. The bounds \(|\gamma|\le2\) and \(|-2\alpha-\gamma|\le2\) imply \(|\alpha|\le2\). For completeness, test \(\alpha\in\{-2,-1,1,2\},\gamma=-2,\ldots,2\) by the following finite table rule: write
\[
W=(\alpha,\gamma,\gamma,\alpha-\gamma,-2\alpha-\gamma)
\]
in tiers \(X,A,B,D,C\) and similarly substitute \((-\alpha,1-\gamma)\) for \(\delta-W\); require each sum of positive entries at most two. If \(X\ne A\) this has no solution. If \(X=A\), first combine the first two entries, and the only solutions are \((1,0),(-1,1)\), interchanging the rows. This simple enumerator is included below. Thus after scaling \(A\) to one, \(C=2,D=3,B=4\), and the trades are F \(1,3\) vs G \(2,2\) and F \(2,4\) vs G \(3,3\).

Let \(n\) be the number of G \(4\)'s; there are \(n+1\) F \(4\)'s. One F \(4\) is in the exceptional roles in all four directions, no G \(4\) is in any of them, and every G \(4\) needs four different equal opposite partners. If \(n>0\), this forces \(n\ge3\). There are five common global slots per sign after subtracting the two surplus occurrences. The ternary reverse group requires three F \(1\)'s, of which only one is surplus, so at least two common slots are reserved for tier \(1\). With three common slots consumed by \(4\), there is no F \(2\), contradictory to the requisite reverse split \(T(2,1)\) in the second six. If \(n=0\), the unique F \(4\) needs \(2+2+3+2=9\) distinct G partners in its two split groups, ternary group and trade, impossible.

The finite coordinate check above can be reproduced without any libraries:
\[
\begin{array}{l}
\text{For each equality choice }X=A\text{ or }X\ne A,\ \text{and each integer pair in the box,}\\
\text{test }\sum\max(0,W_i)\le2\text{ for both parameter pairs on the displayed coordinates.}
\end{array}
\]
The two resulting lists were independently evaluated in hosted ECMAScript, with empty list or the two parameter pairs above, respectively. Thus both small fives are ruled out.
