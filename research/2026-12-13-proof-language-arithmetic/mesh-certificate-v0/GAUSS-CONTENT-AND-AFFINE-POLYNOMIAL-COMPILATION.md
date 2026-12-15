# Gauss content and affine polynomial compilation

**2026-12-15 15:10 UTC.** Independent Lean 4.19.0 replay exited 0. 2 named probes have no axiom dependencies; 19 report only `propext`. No choice, quotient soundness, or admissions are reported.

- [Gauss content and the actual result](MasonGaussActual1510.lean): the coefficient content of a product is the product of the contents for all raw integer rows, including zero. The normalized multiplicity output now has left stock exactly one; its right stock has magnitude the original coefficient gcd and sign that of the original leading coefficient. The factor rows recombine with only that signed integer, not a remaining rational stock ratio. This formalizes a classical result, not a novelty claim.
- [Least modulus](MasonGaussModulus1510.lean) and [first active coefficient](MasonGaussFirst1510.lean) construct the finite data used by [the coefficient proof](MasonGaussClose1510.lean). No prime or factor roster is supplied: the scan chooses one divisor, extended Euclid supplies the relevant obstruction, and the coefficient scans expose the first active positions. [Sign bookkeeping](MasonGaussSigned1510.lean) attaches the result to the actual normalized basis.
- [Affine polynomial compiler](PolynomialAffineCompiler.lean): exact executable composition with the rational affine map x ↦ r+s x, including negative or zero s, using neighboring Horner coefficients. Exact rational endpoint differences commute with substitution. This does not yet construct represented affine endpoint images or prove the diagonal chain/integral substitution law.

```text
1b1dfe97b4867c467823f55f0f19919021937f06e8140eac586a0caa309e87aa  MasonGaussClose1510.lean
bc96b3a989dcf36fd881be97f4f8a1296603643b12062bb45db815967a92cc25  MasonGaussSigned1510.lean
0828e4e7f63f3d3aad2069b24f67821cf52b861dafa4d8d3a46a64fd991b8422  MasonGaussModulus1510.lean
60838f446f6693e2815c1b5cac1fcefdad74e6996415a8cd41a14ee5513d3080  MasonGaussFirst1510.lean
f7a98decb6a9ab533a88c5fb77e439d5d7b899ceae9211b3624a63aba79ef7c6  MasonGaussActual1510.lean
```
