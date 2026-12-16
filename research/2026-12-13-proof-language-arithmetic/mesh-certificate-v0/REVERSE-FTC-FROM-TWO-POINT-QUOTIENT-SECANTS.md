# Reverse FTC from two-point quotient secants

## Ordinary derivative tags, not exact secant tags

Fix a rational expansion center in an existing guarded quotient chart. The integrand is the actual quotient-rule reading at each rational tag. `TernaryRationalCell0220.cell` derives one mesh tolerance for all inclusive tags, and the difference between the tagged area and the exact endpoint increment is bounded by cell width times the requested derivative error. The correction uses the exact two-point secant, with no division by width. `TernaryRationalLocalWidth0220.onWindow` puts this in the old width-remainder interface for any subinterval.

`LocalWidthIntegral0220.integral` drops the previous assumption of ordinary integrability at this entry point. Strict ordered endpoints and dense tag supply, together with the width estimate, suffice. The proof annotates every fine sum, telescopes exact increments, and uses total interval length to bound accumulated error; density produces the required meshes. `QuotientReverseFTC0220.onSubinterval` proves integrability and exact endpoint-increment agreement for every strictly ordered rational subinterval. `represented` transfers the result to the repository's represented ordered endpoints for the same fixed rational expansion center, with no supplied integral or continuity premise beyond the derived chart. The parallel packet route includes zero-width intervals.

For a completed expansion center and an arbitrary finite path of independently read completed endpoints, `CompletedSecantTelescope0220.telescope` proves exact telescoping for **secant** areas, even when the path repeats or reverses. That does not by itself prove ordinary derivative-tag integrability with an arbitrary completed expansion center. `RationalChartReadback0220.readback` matches the completed quotient and derivative names with their rational readouts at rational points.

## Replay

Lean 4.19.0, commit `6caaee842e94`, exit 0 for every source in order. Main represented result: `propext` and `Quot.sound`, without `Classical.choice`. The generic width-to-integrability theorem uses only `propext`.

- [LocalWidthIntegral0220.lean](LocalWidthIntegral0220.lean): `6865b28169f64d245a242188a66bcc429d86208f217383e59f0a9ceb81062e13`
- [RationalDerivativeFTC0220.lean](RationalDerivativeFTC0220.lean): `27bb71ddba9d4d23e597e6b7d67c59a19a9caed9bcf706602913b9838ce72a10`
- [TernaryRationalCell0220.lean](TernaryRationalCell0220.lean): `535cd2dcf9a5656eff42b92dc76e1a9e203e93afab3933375fd0617ef4f22462`
- [TernaryRationalLocalWidth0220.lean](TernaryRationalLocalWidth0220.lean): `853f550ce77dc4186c7ff1cf0f08cb36ac7b01874f5dd0969a36835560a63f07`
- [RationalChartReadback0220.lean](RationalChartReadback0220.lean): `3b9f462e4beb6be6d399100553e45efd103c0b6867c030319eb8b6de643d814a`
- [CompletedSecantTelescope0220.lean](CompletedSecantTelescope0220.lean): `059981444a05bf3e6fb090294270f071d42e84c34f2ea3fe3c571bb4cbf7b205`
- [QuotientReverseFTC0220.lean](QuotientReverseFTC0220.lean): `ca09bf730e8c40f19d2afbf7ac20137395611793902d893bb4406eb32a219917`
