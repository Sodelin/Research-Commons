# Compact signed raw quotient FTC runner

Lean 4.19.0 independently replayed the exact files below with exit 0.

- The all-degree eager runner now normalizes common-stock sign and trims trailing zero coefficients before checking. An accepted positive or negative margin yields the original untrimmed quotient's ordinary FTC by exact rational alias, not by pretending that the coefficient lists are identical. Its computed reciprocal integer is least for its supplied certificate inequality. Rejected bounds are unclassified; an alternate entry point delegates to the existing exact zero/bracket/guard fallback. Equal endpoints use the separate point checker. Executed fixtures included both signs, a miss, and a fallback exact root of 1/4.
- A signed padded fixture confirms that trimming from six controls to four reduces width stock by a factor of 20, while retaining the exact represented value and point minimum. Both correctly rescaled checks pass at depth two; reusing the old reserve on the shorter representation fails.
- Sign normalization plus trimming is idempotent and leaves the represented values, zeros and positive reciprocal margins unchanged. The auxiliary automatic envelope bounds every control along every depth-k midpoint path using the initial maximum absolute control. It is not wired into the runner yet. The final envelope theorem imports Classical.choice in this replay; the runner and its normalization/alias proofs do not, and report propext and Quot.sound.

No claim is made of universal early acceptance or unrestricted FTC.

- `CompactEagerFTC2105.lean` SHA-256 `3d39c4e1c7461a133fa8186eef4e33115106782efa4dec84766ae65c2bd04bf8`
- `PaddedNearMiss2105.lean` SHA-256 `9afb58b735eb3aefa92722b069f425a9ad40ec803909ee3fea21b397ad6d645a`
- `RawCompactNormalize2105.lean` SHA-256 `655af1acb4b271319df9a8aefbdfd907555bb62bd2b6170f0373e5a42b125458`
- `BernsteinEnvelope2105.lean` SHA-256 `944973259394ac206e644a05b5ae73e71d2f83f355f498a40d3aa27b7e437da5`
