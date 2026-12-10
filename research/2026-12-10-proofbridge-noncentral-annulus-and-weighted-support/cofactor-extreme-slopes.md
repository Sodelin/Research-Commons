# Tight four-row extreme slopes directly from Laplace cofactors

This supplies the common dependency for the two-four-line support cap and the extreme-five grid. Let a signed finitely supported measure on distinct centers have zero push-forwards along four distinct directions. Exactly four occupied levels of one direction have \(x_0<x_1<x_2<x_3\); coordinatize the other linear forms as \(y+s_i x\), where \(s_0<s_1<s_2\). Write \(U_j\) and \(Q_j\) for the largest and smallest occupied \(y\)-level in row \(j\).

Let \(f_j(t)=\sum_{p:x(p)=x_j} w_p e^{t y(p)}\), with signed weights \(w_p\). The zero push-forwards imply \(\sum_j e^{t s_i x_j}f_j(t)=0\) for every real \(t\) and each \(i\). The four signed \(3\times3\) cofactors give a null vector for the \(3\times4\) matrix. For large positive or negative \(t\) every cofactor is nonzero: its expansion has a unique dominant exponential term, because the extremizing permutation of three distinct ordered \(s\)'s and \(x\)'s is unique by strict rearrangement (an inverted pair can be swapped to improve the exponent). Thus the rank is three and ratios of \(f_j\)'s equal ratios of the signed cofactors. The row sums have the same unique leading-term property as \(t\to\pm\infty\) because centers within a row have distinct heights and nonzero weights.

Deleting column \(j\) or \(j+1\) leaves triples differing only in the position occupied by \(x_{j+1}\) or \(x_j\). Under sorted pairing the exponent difference (delete \(j+1\) minus delete \(j\)) is \(-s_j(x_{j+1}-x_j)\); under reverse pairing it is \(-s_{2-j}(x_{j+1}-x_j)\). Taking \(t^{-1}\log|f_{j+1}(t)/f_j(t)|\) gives the two slopes
\[
U_{j+1}-U_j=-s_j(x_{j+1}-x_j),\qquad
Q_{j+1}-Q_j=-s_{2-j}(x_{j+1}-x_j).
\]
Each row has both signs, hence \(U_j>Q_j\). Neither cofactor comparison requires sign separation, total positivity, or nonzero minors at every finite \(t\).
