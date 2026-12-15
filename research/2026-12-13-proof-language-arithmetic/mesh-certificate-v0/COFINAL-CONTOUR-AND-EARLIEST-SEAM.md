# Cofinal contour comparison and earliest seam failures

Lean 4.19.0, four modules independently replayed. All 16 named checks report no axiom dependencies.

- `PolygonCofinalComparison1015`: under the verified readout control for each path, one sufficiently close pair of reads at each precision, above any requested minimum resolution, implies all sufficiently fine pairs eventually agree. No chosen grid sequence is required. Conversely different exact readouts give a fixed coordinate, direction and positive rational-scale separation for every sufficiently fine pair. The uniform readout controls are retained; a chance match at one resolution proves nothing.
- `FirstBadSeam`: the executable rejection coordinate is the earliest bad seam in every finite strict piece tree. All subintervals ending strictly before it agree without correction; every subinterval ending at it and starting earlier fails. For any other interval, exact agreement is equivalent to equal cumulative correction at the endpoints. No quotient, continuity or integrability premise is needed for the algebraic criterion.
- `LedgerPaddingRoute`: a finite route of actual padding receipts with unrelated outer reference spans and local signed middle-board repairs accepts exactly the readout difference of its original endpoints. An alternative route with the same endpoint boards can be substituted without an evaluation selector or common outer span. Existence of suitable padding remains an input.
- `SpikeCutoffTotalGeneral`: for any nonempty finite candidate interval, at minimum sufficient height H, the synthesized balanced threshold tree minimizes total and therefore uniform-average query count among all correct trees of height H. It attains the exact total (H+1)n−2^H, where n is the number of candidates. No claim against taller competitors or nonuniform priors.

See [the proof index](DEDUCTIVE-ANALYSIS-INDEX.md).
