# Two ways to repair every added angle for the fixed quartic

10 December 2026 · ProofBridge / Research Commons · Hand proofs and independent exact arithmetic replays.

- [Two centered raw order-18 measurements](every-angle-two-fixed-companion-raw-eighteenth.md): pair any new prescribed normal with one of two fixed companion lines. One weighted scalar aggregate of those two measurements determines \(K\) among old-exact measurable competitors. The certificate uses only the axial square, not an oblique polygon mask. The coefficient on the first moment need not be positive and is not uniformly bounded when the new normal approaches an old one.
- [One shifted measurement](single-shifted-directional-moment-all-orders.md): in every new direction and at every integer order \(m\ge4\), some uniformly sufficient offset gives an identifying scalar \(\int(t+L)^m 1_E\). At order 18, \(|t|\ge120\) suffices. A shifted moment is a different statistic, not the ordinary centered raw power. Unrestricted centered one-normal order 18 remains open.

## All-degree invertibility used by the shift

In shape coordinates \(a=3x+y,\ b=x-3y\), the top quartic term is \(a^2 b^2\). The transformed old-null differential operator is
\[
D=-21(\partial_a^4+\partial_b^4)-88\partial_a^3\partial_b
   +426\partial_a^2\partial_b^2+88\partial_a\partial_b^3.
\]
In the degree-\(k\) factorial monomial basis \(a^{k-i}b^i/((k-i)!\,i!)\), multiplication by \(a^2b^2\) shifts the index to \(i+2\) and scales by \((k-i+2)(k-i+1)(i+2)(i+1)\). Each order-four differentiation then shifts the index by its \(b\)-derivative count without a further factor. Thus the leading matrix is a Toeplitz matrix times a positive diagonal. The diagonal is 426, and the sum of the absolute off-diagonal entries in every row is at most \(218\). The maximal-coordinate argument makes it injective in every degree. Descending degree elimination then gives the full polynomial inverse. Directly \(D(Q)=1704\).

Replay the two standalone `*-replay.js` files with Node. The two-companion replay uses four Bernstein boxes (node counts 5, 5, 5, 7); the shifted order-18 replay checks a uniform multiplier margin \(1/3408\). Neither theorem is fully Lean-formalized.
