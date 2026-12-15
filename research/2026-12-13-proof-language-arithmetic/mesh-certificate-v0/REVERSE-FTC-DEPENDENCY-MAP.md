# Reverse FTC: what the deduction establishes

The ordinary integral starts as a relation on actual finite rational samples. The target is equality of all strict lower/upper cut tests, not a claim from running a few meshes.

| Step | Lean source | What is still assumed |
| --- | --- | --- |
| Transport exact rational increment identities to represented endpoints | [RationalCancellationTransfer.lean](RationalCancellationTransfer.lean) | Ordinary integrability, exact rational identities, and convergence along the two endpoint approaches |
| Derive the rational identities from local two-endpoint secant checks | [LocalGaugeCancellation.lean](LocalGaugeCancellation.lean) | One compatible actual mesh per rational subinterval, fineness and precision |
| Produce meshes from dense eligible tags | [CompactLocalGauge.lean](CompactLocalGauge.lean) | A common minimum radius per precision, not a global sampler |
| Allow independent local radii and graphs across finitely many seams | [PiecewiseRankCancellation.lean](PiecewiseRankCancellation.lean) | Per-piece eligible density and ordinary integrability; no derivative agreement at the seams |
| Derive mesh coverage from represented-center local laws | [CompletedLocalGauge.lean](CompletedLocalGauge.lean) | The represented local laws and named bisection compactness (Bar) |
| Derive the graph's separate law from the primitive law | [RationalOrdinateRepair.lean](RationalOrdinateRepair.lean) | One compatible nearby exact rational secant per admitted tag/value and precision, independent represented primitive law, and Bar |
| Derive endpoint convergence rather than assume it | [PrimitiveEndpointCauchy.lean](PrimitiveEndpointCauchy.lean) | The represented primitive law forces local Lipschitz continuity even between equivalent rational encodings; named Bar remains for mesh construction |
| Identify exactly what Bar supplies | [BarFiniteWitness0925.lean](BarFiniteWitness0925.lean) | A finite bisection certificate meets every branch, and unrestricted Bar gives the converse. A decision procedure for the join-closed predicate (or for finite-certificate existence) suffices without ambient Bar; no decision procedure for general calculus coverage is asserted |
| Check when rational-only testing fails | [PointwiseReverseObstruction0910.lean](PointwiseReverseObstruction0910.lean), [ZeroGraphExact0915.lean](ZeroGraphExact0915.lean) | A zero integral graph and a primitive jumping at sqrt(2) pass every rational-center local test but disagree on the strict cut at 1/2 |
| Track absolute node values versus relative increments | [RationalGaugeLedger.lean](RationalGaugeLedger.lean), [LedgerGaugeRigidity.lean](LedgerGaugeRigidity.lean), [LedgerGaugeBudget.lean](LedgerGaugeBudget.lean), [LedgerGaugeLimit.lean](LedgerGaugeLimit.lean) | Exact agreement of adjacent increments fixes a shared drift; noisy ledgers have a sharp width-dependent bound instead |

The nontrivial remaining compactness issue is explicit. Lean checking these named implications does not establish that every proposed rational derivative graph has the required represented primitive law, nor that finite samples imply unrestricted reverse FTC. Each checkpoint's named probes have their own axiom audits.