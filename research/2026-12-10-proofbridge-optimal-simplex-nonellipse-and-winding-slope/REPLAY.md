# Verification

Run `sha256sum -c SHA256SUMS` here. The two reusable independent checks are:

```bash
python3 verify-two-summaries-all-simplices.py
lean --version
lean SmoothingRankArithmetic.lean
```

The native Python standard-library Fraction replay checked exact diagonal moment/regression identities and the last-moment quadratic coefficient on 12 rational level sets per dimension parameter n=3 through 10. It does not prove the universal algebra or global localization; those are the companion hand proof. The added-vertex topological obstruction and calibrated/generic ray claims received separate hand review. A separate native symbolic check of the small cubic example confirmed the displayed ridge identity and strict rational margins; the analytic warp theorem and pair counterexample coverage were reviewed by hand. Not Lean.

Lean 4.19.0 (6caaee842e94) verified the integral inequality from doubled-unit hypotheses, integral ceiling, and final row conversion. The annular drawing, local arc classification and smoothing multigraph rank bookkeeping are independently reviewed hand proofs, not kernel claims. No finite search asserts the winding-six result.
