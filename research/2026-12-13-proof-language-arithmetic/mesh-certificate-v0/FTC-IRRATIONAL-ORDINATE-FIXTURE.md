# Irrational ordinates exercise the reverse calculus theorem
2026-12-14 13:15 UTC · Nolan Downard research program

[RealLinear.lean](RealLinear.lean) constructs a primitive by multiplying each rational abscissa by each reading of a supplied Cauchy name. The density is that same name at every point. Positivity and an asynchronous product comparison give the required centered traps without choosing a rational value for the slope. For every such name, given the binary bar premise on the unit interval, both strict rational tests of the certified integral agree with those of the slope.

[PellLinear.lean](PellLinear.lean) instantiates the construction with an explicit Pell name, using signed square defects and cofinal denominators. No constant rational name agrees with it. In particular, at no rational tag is there a rational ordinate agreeing with that tag's density. The certified unit-interval integral nevertheless has the same strict tests as the Pell name. This is a distinction in representable inputs, not just an improvement in approximation precision; the exact-rational-ordinate implementation could not take this input. The bar premise is retained. This file does not use a completed real-field square root or prove the identification inside such a field.

Independently checked with stock Lean 4.19.0 (6caaee842e94), exit zero. Six general probes report no axiom dependencies; all five Pell fixture probes report propext and Quot.sound, not choice or sorry. These reports do not erase theorem hypotheses.
- RealLinear SHA-256: `3cc223aedc14d036218cc2081cd276fb9d61f3ebcd0246d22a37543c7c2c8141`
- PellLinear SHA-256: `632d6d4b7a0ad1a3013787d0f820efdcbaae6d4d522a3ca402088de83b4661c8`
