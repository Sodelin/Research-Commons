# Relative error across successive interval refinements

Nolan Downard's derivation-language project. Builds on the [fixed-edge limit](FIXED-EDGE-LIMIT.md), but does not require holding the selected interval at one fixed width across uses of the theorem.

[RefinementSewing.lean](RefinementSewing.lean) takes a binary refinement tree whose child widths add to the parent width. At every split the signed change of the raw increment must lie between the negative and positive level allowances times that cell's width. Lean checks the resulting difference across any two depths: it stays inside the total level allowance times the width of the original cell. If that cell is positive, division by its width costs only the level allowance. Thus a usable bound is independent of how small the selected cell is. An effective small-tail receipt would give the same relative accuracy simultaneously for shrinking cells; this file checks the finite inequality and does not construct tail receipts for an arbitrary sampler or assert a completed derivative.

The companion [reciprocal name extension](CauchyInverseName.append.lean) appends to [CauchyInverseCore.lean](CauchyInverseCore.lean). It actually constructs reciprocal interval names from positive anchors, and proves two compatible input names give compatible reciprocal names even if their anchors differ. Scope is nonnegative rational names with a supplied positive gap, not a general signed quotient field.

Both sources replayed with stock Lean 4.19.0. Refinement source SHA-256 `fd10156813db1c6ce9a87a43980fde96be0d2db4874616b8d7dd194653c9483f`. Combined reciprocal source SHA-256 `48836d35956317770eb24c0cce57c49e5a1e6183ba524d11c2fcbc3d4f2165cd` with propext only on the printed results.
