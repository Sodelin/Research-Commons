# Constructive overlap atlas and exact radix stopping

## Completed Cartesian circle

The signed-hemisphere modules `CircleSigned`, `HemisphereResidual`, `HemisphereParameter`, `HemisphereNorm`, `HemisphereReadout` and `HemisphereDecode` recover a unique completed parameter in the signed unit interval on the right hemisphere. The represented Cartesian ordinates satisfy the unit norm in the cut sense; their independent rational observations need not lie on the rational circle. For positive k, every 16k parameter readout controls both Cartesian readouts at precision k. The inverse obtains precision k from independent 8k Cartesian observations; clamping the forward observation at zero keeps the denominator safe on the closed hemisphere.

`CircleCover`, `CircleAxis`, `CircleAtlas` and `CircleLookup` choose a covering chart for every represented unit-circle point. Two independent precision-32 observations suffice to pick one of four oriented axes. The actual rotated forward ordinate is strictly above 3/8 in the cut sense; every independent later forward readout at precision at least 8 is strictly above 1/4. In this selected chart, the observed denominator exceeds 5/4 even without clipping. The original independent Cartesian observations, rotated and passed into the rational decoder, give k-precision chart-parameter approximations at 8k observation precision. The same point can have two admissible chart choices, as checked at (33/65, 56/65). This proves coverage, not canonical weak-quadrant selection, exact sign decisions, cross-chart polygon invariance, or a general contour theorem.

## Divisibility compiler

`SuffixStop` verifies a sufficient early stopping condition: when adjacent reduced moduli agree, every later reduced modulus agrees. Further layers preserve the exact count, canonical labels, and direct representatives. Thus the compiler can stop on this condition or the earlier width criterion while retaining the already proved canonical MSB-first recognition and minimal state count, even for a fixed positive prefix beyond a cutoff. Coprime cases stop immediately. This is not a claim of shortest possible stopping depth or a runtime benchmark.

## Verification

Independently replayed in the order below against the prior family, using Lean 4.19.0 at commit `6caaee842e94` with `LEAN_PATH=.`. All eleven modules exited zero; all 94 printed axiom probes were clear, with no sorry/admit or axiom declaration in the added sources. See the [Lean replay receipt](ATLAS-AND-RADIX-STOP-LEAN-RECEIPT.txt).

| Module | SHA-256 |
| --- | --- |
| [CircleSigned.lean](CircleSigned.lean) | `e50607bade441d567853d9ad6e3abd5ea385735a2751d72f5c906bde61f142f2` |
| [HemisphereResidual.lean](HemisphereResidual.lean) | `7c525b467dc42a53d12ab8b5ad346698c0c03db6a86ec7dbb4883115ebee7b53` |
| [HemisphereParameter.lean](HemisphereParameter.lean) | `971bc5f0ac1afd75d6dd28ec234358eff24be256f455f15762c877283dc3991a` |
| [HemisphereNorm.lean](HemisphereNorm.lean) | `93c04f926197ca846b64a1b39d0e7cfce173eccaa60802ff123452d166e2ca56` |
| [HemisphereReadout.lean](HemisphereReadout.lean) | `49bf3d41cba0528772157b01312c49f415be57417a8b877e85d1d653aa92cde0` |
| [HemisphereDecode.lean](HemisphereDecode.lean) | `a8153769687181e75ae2102c946ce01ee2d626d4ded80bcd4ee3025e1fbb11cd` |
| [CircleCover.lean](CircleCover.lean) | `cb4c03e78a03fdfdd8ac438c4c2bebd7c1972dc0af3e3746e1d8fdf7410ea001` |
| [CircleAxis.lean](CircleAxis.lean) | `a56a2f801a013608aaa0482f1ace91a01648654e4ef3d013bfa823d4510367d7` |
| [CircleAtlas.lean](CircleAtlas.lean) | `8802db827f84a4d712b08dd0e213605f9e1bb394ef504d9695e4f1793c1b5736` |
| [CircleLookup.lean](CircleLookup.lean) | `bae31c0d1bf63c2bc4d00141b091f4600be994f2f47d11d1007fb41087a375e4` |
| [SuffixStop.lean](SuffixStop.lean) | `9a8169742c168afad9f1d0600484156f7be6998275c6efec5f99bd23e5854f15` |
