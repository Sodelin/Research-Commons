# Exact wave total and shared-coordinate proof budgets

Nolan Downard and Dot research continuation, 2026-12-15 04:25 UTC.

- [SpikeWaveTotal](SpikeWaveTotal.lean) proves the absolute integral of the actual alternating wave from zero to one is exactly one third, as equality of both strict cuts. By the earlier verified nonattainment theorem, every finite partition lies strictly below that same value. [SpikeWaveTail](SpikeWaveTail.lean) bounds the remaining absolute integral below the nth seam by the geometric cap 1/4^n, and [SpikeWaveBracket](SpikeWaveBracket.lean) proves the two rational comparisons used to close the cut. The legal tag domain remains the open shells of the earlier construction.
- [SpikeWaveStock](SpikeWaveStock.lean) checks exact normalized finite absolute blocks and signed prefixes. The full signed total is not proved in this packet.
- [SpikeStickyColor](SpikeStickyColor.lean) equates cofinal color existence on Boolean streams that change only from false to true with the decidable-stream omniscience principle and with existence of a constant tail, in Prop. Any correct Boolean picker still lacks a sufficient finite prefix at the all-false input. No strict separation from unrestricted streams is asserted.
- [PowerSeam](PowerSeam.lean) identifies the exact contradictory support budget of two systems by their shared active coordinates and positional subsystems. On disjoint coordinate sets it is the smaller independent price. The assignment gluing criterion itself does not require binary parity.

[Independent Lean replay](EXACT-WAVE-TOTAL-AND-SHARED-COORDINATE-COSTS-REPLAY.txt).
