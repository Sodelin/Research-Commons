# Lean receipt: closed-sheet current and parity

Lean 4.19.0, commit `6caaee842e94`, core only. The pinned executable passed preflight. Independently compiled `SheetCurrent.lean` with exit 0, only `propext` and `Quot.sound` for the three checked statements, without `sorry`. Source SHA-256 `7dc5be56f4cf5c031c3c54bfd9a13fa87a529e931281b80c04069640e7c850b1`. Recheck: `lean SheetCurrent.lean`.

Under the explicit neighboring inflow/outflow equalities, every signed interface current agrees; total signed flow is the number of sheets times that common current, and each interface has at least that magnitude in forward (or reverse) traversals. The parity correction produces an even landing. Geometric simplicity of [the helper excursions](Congruent-Helper-Excursions.md), the mapping from actual steps to constrained counts, and the analytic tomography theorems are **not** checked by this source.
