# Sufficient subdivision depth from a uniform signed margin

Fix any degree and finite raw rational row on a strictly ordered rational window. After choosing the positive or negative orientation, supply positive integers m and q and a proof that q times the homogeneous evaluation is at least m times the homogeneous scale on every nonnegative coordinate pair of positive sum. The runner now **derives** a finite subdivision depth and provably returns its certificate for the original row. It computes the needed adjacent-gap cap itself. No zero-free assumption is silently substituted for the uniform margin, and no fully unconditioned termination is asserted.

Each midpoint split contracts normalized adjacent downward gaps by a factor of one half. Each depth-n left control is exactly the original evaluation at an integer dyadic pair summing to 2^n. Combining these facts with the exact lower bound on each other control from its left neighbor shows that m * 2^n > degree * gapCap * q suffices. The degree-zero case is handled directly. The exponent search is exact and bounded, not an efficiency claim.

- [Adjacent difference and path contraction](BernsteinGap2130.lean)
- [Dyadic endpoint transport](BernsteinDyadicEndpoint2130.lean)
- [Sharp leaf minimum bound](BernsteinEndpointAudit2130.lean)
- [Exact search for a sufficient exponent](BernsteinDepthBudget2130.lean)
- [Both signs, with original quotient runner](BernsteinMarginCompleteness2130.lean)

All five modules independently replayed in Lean 4.19 with exit 0. The main theorem uses propext and Quot.sound, not Classical.choice or sorryAx. The main remaining issue is obtaining the uniform margin under weaker input evidence and making the derived depth economical in practice.
