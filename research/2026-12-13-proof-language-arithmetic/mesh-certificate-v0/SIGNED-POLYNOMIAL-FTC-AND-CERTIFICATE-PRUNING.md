# Common-graph primitive uniqueness and exact certificate reuse

## Signed polynomial FTC, arbitrary degree and signed interval
`SignedHornerControl1830.lean` derives signed amplitude and local secant bounds for every rational-coefficient Horner polynomial on every rational band. The local budget is computed from the coefficients and a window cap, not supplied as a hypothesis. `SignedPolynomialDirectedFTC1830.lean` integrates its secant diagonal on every such nondegenerate band, with arbitrary represented endpoints and no monotonicity assumption or selected orientation. The sparse form requires a compatible dense graph; the full graph form derives its own legal density. All four probes are axiom-free. This is the polynomial class, not all differentiable functions.

## Signed calculus: uniqueness without selecting an order
`ChartFreePrimitiveUniqueness1830.lean` proves that two primitives certified by one integrable observation graph have agreeing directed increments at any represented endpoints, including coincident points. The controlled form derives both certificates from independently controlled secants and one dense graph compatible with both derivative readouts. It does not assume an increasing chart, choose an endpoint orientation, or assume pointwise equality of derivative functions off the graph. Finite error controls and dense legality remain; this is not the unrestricted FTC. Both probes are axiom-free.

## Rational arithmetic: reuse exact LCM receipts across aliases
`MasonRationalFoldAlias1825.lean` proves one-way semantic coverage transports exact divisibility, and mutual coverage preserves rational polynomial equality. Reordering, duplicates and independent representations are covered, including the totalized zero branch. Both probes use only `propext`.

## Boolean proof reduction: actual clause test count
`MasonClauseScanBudget1825.lean` ties the instrumented scan to the exact selected checker result. It calls the Boolean predicate exactly once per generated clause across both DNFs, including rejected candidates and ties. This counts neither DNF generation nor work inside each predicate; DNF length can be exponential. The general call counter is axiom-free; exact candidate replay and the DNF count use only `propext`.

## Total rational GCD and finite quotient receipts
`MasonRationalGcdFold1830.lean` derives literal rational quotients for a total normalized pair GCD and the whole finite fold, with a universal greatest-divisor receipt. The result is zero exactly when every input is semantically zero (vacuously for the empty list); otherwise it is monic. This is dual to the LCM fold's zero absorption and unit start. All six probes use only `propext`.

## Exact minimum after pruning
`MasonReducedDnfMinimum1830.lean` drops dominated or duplicate incidence clauses. For every respecting separator there remains a no-larger retained clause; this preserves the certified global minimum size over both directions, not necessarily the tie-breaking choice. There is one later predicate test per retained clause, no more than in the full scan. That probe count does not measure normalization or pruning costs. All five probes use only `propext`.

## Replay
Lean 4.19.0. Each included source was independently replayed to exit 0 against the existing checkpoint imports. These probes are not a corpus-wide axiom report.
