# Raw cubic quotient FTC, exact rational rebase, and signed bounds

Lean 4.19.0 independently replayed every file below with exit 0.

- Cubic Bernstein control checks now certify the original raw Horner denominator on [0,1]. For every polynomial numerator, a successful positive-reserve check with sufficient reciprocal scale gives the ordinary quotient FTC. The off-center positive cubic failed at depth one and passed at depth two.
- The exact affine lift covers any strictly ordered represented rational window. Its nonnegative cross-multiplied coordinates preserve the homogeneous cubic; after cancelling the strictly positive cube of the endpoint gap, the control reserve yields the original numerator bound. The same cubic on [-1/8,1] with the stated reserve tested false at depths 4 and 8, true at 10 and 12. Depth 10 is sufficient, not claimed minimal. The direct original-quotient FTC was Lean checked there.
- The signed cubic control checks give upper/lower bounds and exclude contradictory strictly positive reserves. They have not yet been wired into a raw negative cubic FTC runner. The audit separately checks the corresponding raw factorization, exact root -1, and a negative-offset point that fails even the nonnegative margin.

Main proofs report propext and/or Quot.sound, with no reported Classical.choice or sorryAx. No general guarantee of success by a fixed depth or coverage of unrestricted calculus.

- `BernsteinRawCubic2030.lean` SHA-256 `debb94b1634f38fb747c769928de299c673303b0d6a03a4ba9bf0bd50e34a850`
- `BernsteinCubicWindow2030.lean` SHA-256 `e830fbf05fd78abd0fa87d9d0c0280a37fd738e8c6aa744c0bfb4d4f2c840171`
- `RawCubicWindowFTC2030.lean` SHA-256 `cca02e6a7739a952e0445a6078dc04356f1708b752dd4af693bebe9b2502aa72`
- `BernsteinCubicSigned2030.lean` SHA-256 `e8f06d7b2dd18997a937feae6cfac1e171cc80da6dceb77099b7b0708dce0a59`
- `RawCubicAudit2030.lean` SHA-256 `fbd472eb7e863aa08bcdbc3d02e4d358374f2ab7e6903b1308532f311550128d`
