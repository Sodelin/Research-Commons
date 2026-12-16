# Finite shift and an exact leading-error bound at rational poles

For any rational center r and any nonzero rational polynomial denominator, the finite shifted-coefficient scan finds its first nonzero slot k. With h the rational displacement, the exact denominator is h^k B(h), with B(0) nonzero. The quotient toolkit derives a local reciprocal guard for B rather than assuming one. For the original defined polynomial ratio, `RationalPoleLocalRate0000.allLiveCenters` proves on a resulting positive-width rational window containing h=0 that

```text
|h^k * N(r+h)/D(r+h) - C| ≤ L*|h|,
C = N(r)/B(0).
```

The Lean statement uses cross-multiplied integer fields for the absolute-value inequality. The constant C is nonzero if the numerator at r is nonzero. The proof chains exact normalization, an exact finite secant identity, and a bounded divided quotient, with no analytic Taylor theorem. It does not yet attach a general signed one-sided estimate to both sides of a pole.

For a genuinely completed algebraic center, `SymbolicShift0000` proves the finite symbolic shift and factorial identity for the coefficients. It transfers the vanishing prefix and surviving coefficient to the same name. `SymbolicLeadingReceipt0000` derives a local guard and constructs the candidate leading quotient as a supplied Cauchy name. **The equality of that candidate with the normalized punctured limit has not yet been proved for irrational centers.**

Separately, integer shifted rows admit a division-free k-slot singular-part receipt. The formal irrational regression for 1/(x²−2)² has terms 1/(8h²)−α/(16h), α²=2, proved in a pair-polynomial coefficient algebra, not by an irrational-limit test. Exact rational samples also distinguish poles of the same order with differing even terms; no improper-integral or principal-value theorem is asserted.

The underlying order comparison now works at roots of an independent nonzero reference polynomial: for live numerator and denominator orders m,n the computed gcd order is min(m,n), and the residual orders are m−n and n−m. At a known original denominator root the original punctured quotient has a finite completion exactly when n≤m; otherwise it diverges in absolute magnitude and its algebraic order is n−m.

Lean 4.19.0 (6caaee842e94). Eleven independent source replays exit 0, with main dependencies [propext, Quot.sound], no Classical.choice, sorry or native-decision axioms. Selected coefficient/readout statements use fewer axioms.

```text
cdf2ba1b4927d92de91f935fa4175c63e92b4c76bbd2583debb36bdd1f54da2f  LiteralRootFactors2355.lean
843a6a5fa8223eccb7faaeba1ff640cf933b9267cddcdc16499444c45bdc53a9  GcdOrderMin2355.lean
70b1b97574785d2fccfd5df39af49a59f27dc20825918db1d11bd618aa69ffc7  QuotientOrderComparison0000.lean
6a9e4ab75c9ef1c6391355c01b5302b140365cb71d6e0037a9fd67d75161313d  RationalShiftFactor0000.lean
46dc1dd9c834a8b17da23baf0f1a4c226e0507d3d72a6165abc01e6c92d40bf5  PoleNormalization0000.lean
e7ea7f6afb38357f563a8e2cac3d5889fcf41dfe8dbdced40a3a67aa1a0bf751  BoundedPoleError0000.lean
1c15c4755c75564a700e76bcb5ffc576a513cf6e7fefd51cc315c50984d7566f  RationalPoleLocalRate0000.lean
c09f5fa0d0674fe04dbc6cf9bc2bbc5fc87edf45c0b2b37dac345e541f02b242  FiniteSingularCoefficient0000.lean
84d929dea82d404a2472b784c528f0c64354bfdb326a248cebaa9bdb08129f60  FiniteSingularPart0000.lean
96867b6edbb1bd79cfa402daea384f65c5d505ebb69060ec2b0b7e27479ebbc0  SymbolicShift0000.lean
4a6f02079acacd0a8b7cd66be8797c68674f0bd68b2a14e383fd869e759b3d49  SymbolicLeadingReceipt0000.lean
```
