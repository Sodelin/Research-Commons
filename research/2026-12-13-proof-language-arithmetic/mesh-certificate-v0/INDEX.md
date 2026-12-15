# Proof-language atlas: exact structure before generators

**Latest checkpoint:** 2026-12-15 06:45 UTC. This is the public entry point
for the derivation-language family. Open a row in dependency order when
restarting work. **Checked** means the named statement was checked
in Lean; it does not certify an analytic conclusion mentioned in the
same file's hand notes. Links here express mathematical dependencies
unless the source explicitly imports the earlier module.

| Layer | Canonical entry | What it establishes and what it feeds |
| --- | --- | --- |
| Independent outputs | [SwitchPayload.lean](SwitchPayload.lean), [memoryless switches](MEMORYLESS-SWITCHES.md) | Checked separation of public reading and payload, and the conditions for discarding history. Future observations can reveal what a single snapshot hides. Feeds the distinction between a readout and its data. |
| Ports and static matching | [Named cuts](NAMED-CUTS.md), [UnsignedPorts.lean](UnsignedPorts.lean), [time-free incidence](TIME-FREE-INCIDENCE.md) | Checked local exact joins, endpoint reversal as a role swap, and per-key matching of opposite interior occurrences while keeping the boundary fixed. No clock, evolving state, or numerical total is needed for this structural layer. Supplies actual matching evidence rather than a generic search. |
| Numerical size instead of a running counter | [InventoryMeaning.lean](InventoryMeaning.lean) | Empty, singleton, and two occurrences are distinguishable without naming numerals; copying across a tagged union is an explicit bijection. The grid specializes this to face slots and boundary side-slots at every indexed resolution. No claim that geometry produces an unrelated contour value or that natural-number syntax was derived from bare logic. |
| Relational grid face inventory | [SlotGrid.lean](SlotGrid.lean) | Checked face inventory from abstract slots, one decidable relation and swapping roles. No natural-number variable in the core. The numerical adapter identifies it with the geometric faces; it does not replace metric scale or the convergence argument. |
| Direct grid coverage | [DirectTriangleGrid.lean](DirectTriangleGrid.lean) | Checked direct indexing, coverage, edge partners and outside-side roster at arbitrary positive resolution. Face roster is equivalent to a square of slots. The supplied quotient/remainder interface needs no division instruction; the optional supplier uses integer division. Feeds the finite contour join. |
| Exact scalar and complex receipts | [QuotientSwitch.lean](QuotientSwitch.lean), [GaussianReciprocal.lean](GaussianReciprocal.lean) | Checked joining re-encoded rational seams, cleared inverse algebra, and the all-direction reciprocal error certificate. The arbitrary real-coordinate derivative lift is hand only. |
| Cancellation versus curvature | [TriangleBoundary.lean](TriangleBoundary.lean), [MidpointRatio.lean](MidpointRatio.lean), [PairedContourJoin.lean](PairedContourJoin.lean) | Checked shared-edge cancellation, complex-linear versus conjugate-linear boundary terms, exact triangular cubic, paired-cell quartic, and direct scalar sum reduction. The aggregate bound takes local cap and scale data as inputs. A coarse midpoint sample need not equal the corresponding refined readings. |
| Exact winding data | [ExactCrossing.lean](ExactCrossing.lean) | Checked positive-ray crossing from oriented endpoints, half-open treatment, positive rescaling, reverse/split consistency, and an endpoint-only counterexample. Does not yet identify with the contour's numerical value. |
| Geometric weights and circle directions | [GeometricShares.lean](GeometricShares.lean) | Checked area shares from a side relation, precise chord and endpoint comparisons, and rational direction composition before angle measure. The arc-length identification of the period is still open in Lean. |
| One full period | [SquarePeriod.lean](SquarePeriod.lean) | Checked finite square readings, quarter-turn and reflection, cleared comparison of samples. The rational cut, the polygon-to-square reduction, and identification with geometric tau are hand, not kernel-checked. |
| Quarter arc ↔ square reading | [QuarterArcBridge.lean](QuarterArcBridge.lean) | Checked that each actual chord and rational tagged response lie in a common bracket, with total width at most the mesh at any supplied grid. Finite common-stock inputs and rational cut/arc-length assembly remain separate. |
| Parallel rational calculus and guard supply | [Tagged quadrature](GUARDED-QUOTIENT-CALCULUS.md), [Bernstein guards](BERNSTEIN-DENOMINATOR-GUARDS.md), [guard transport](GUARD-TRANSPORT.md), [adaptive covers](BERNSTEIN-COVERS.md), [ratio hull](RATIO-HULL-SIX-LANE.md) | Checked rational-mesh families, all-degree refinements, leafwise guards and quotient enclosure. Useful ingredients for analytic transport; not a completed integral theorem for every function. |

## Reuse this path instead of restarting

1. **Incidence to number.** Match occurrences to a reference inventory or
   keep an exact rational value receipt. Multiplicity is not recovered
   from a bare label. Numerical weights are separate from counts of faces.
2. **Finite grid to contour.** Use the proved orientation/edge matching and
   a verified guard, then attach the uniform modulus to the actual
   rational tagged sums. A cofinal witness at each tolerance suffices;
   no preselected infinite sequence or recursive grid hierarchy is needed.
3. **Contour to winding.** Use the exact crossing data and prove
   polygon-to-square transport with genuine pole-free interior guards.
   Calibrate one period separately. Do not treat equality of final
   endpoints or positive denominators at sampled points as sufficient.
4. **Only after those joins:** formalize the Cauchy formula for guarded
   rational functions via exact numerator-factor removal. A statement for
   arbitrary holomorphic functions is a separate extension.

## Regressions worth retaining

- A coarse midpoint receipt on the reciprocal's edge from one to three
  differs from its two independently sampled halves.
- Two distinct occurrences can share a label. Matching labels does not
  certify a one-to-one cover or an unchanged numerical contribution.
- A closed endpoint record cannot distinguish a loop once around zero
  from an out-and-back path.
- All sampled denominators may be nonzero with a pole still present on
  the path. Require a quantitative guard for convergence and the filled
  region guard for a zero-circulation argument.

## Current native and hand boundary

The inventory reindexing and tagged-copy laws use no printed Lean axioms.
The grid instances import its existing natural-number geometry.
The local pairing checker uses no ordered traversal, but the current
numeric contour assembly still uses finite summation laws. The analytic
completion and the full period formula have not been checked end to end.

Latest source receipt for InventoryMeaning.lean: Lean 4.19.0
(6caaee842e94), exit zero c111f2, SHA-256
699eab4932e6de91dcab173e48648a69f0e741bf900d1f683504749065579668.

### Relation-only readouts

- [RelationalReadout.lean](RelationalReadout.lean): transfers universal checks across any compatible two-sided covering relation, without uniqueness, finite enumeration, labels, or induction. For a decidable equivalence relation, invariant Boolean probes distinguish exactly its classes. A finite analytic bracket test transfers when the actual payload is preserved; this supplies neither the bracket nor convergence. Lean 4.19.0, source SHA-256 `fc9e217fb2fcca955f676ddd4dca2d44b7e9e4608c3e6c5aec3083c348a3c4a8`; zero exit, only the complete probe test uses `propext`, other displayed theorems no axioms. Conceptually extends TimeFreeIncidence; standalone Init import.

- [SplitBudget.lean](SplitBudget.lean): orientation-independent finite comparison through any shared readout. The bound charges only pairs with differing membership flags, and permits unrelated rosters on the two sides. No mesh or traversal in the theorem. The aggregate fold uses list induction, and local readout bounds and the comparison identities are supplied, not derived by this module. Lean 4.19.0 exit zero, SHA-256 `affdab0300a801b35743816ee481155d39a60290030c0270f0acb712acb43fe5`; main theorems use propext and Quot.sound, no choice or sorry. Conceptually follows RelationalReadout; standalone Init imports.

- [IntervalOverlap.lean](IntervalOverlap.lean): constructs actual pairwise intersection lengths from endpoints on a shared integer scale, proving conservation in both directions for arbitrary monotone partitions with common exterior endpoints. The underlying signed clipped endpoint law also holds without monotonicity. No overlay construction, numerical continuity or comparison with a finer preferred grid is assumed. Tally and endpoint span proofs use finite induction. Lean 4.19.0, SHA-256 `77e5a95f99f5eee538c2a365c376432ac3aa8d3fd3133f8ce4c1fdb6a409e90c`, zero exit; displayed [propext, Quot.sound], no choice or sorry. Supplies lengths to the subsequent tagged quadrature comparison; does not supply tag envelopes or the completed limit.

- [JumpBand.lean](JumpBand.lean): real dependency on IntervalOverlap, reusing endpoint max and finite tally. An arbitrary tagged partition for a single threshold step agrees with the clipped endpoint readout to the largest-cell allowance, with exact zero charge if the endpoint flags agree. Two arbitrary partitions with the same span differ at most by their combined mesh allowances. Covers jump-at-tag and jump-at-grid-endpoint cases. No continuity, common refinement, preexisting integral or completion. Stock Lean 4.19.0 exit zero, SHA-256 `f2ce810e8511a52a48f4a5a7feaa1b2b6f1cd8c42c640d51fafb64b28e59b9f4`; displayed [propext, Quot.sound], no choice or sorry. Finite common integer scale; general bounded tag envelopes still separate.

- [EnvelopeOverlay.lean](EnvelopeOverlay.lean): two arbitrary tagged interval partitions on a common integer scale have an explicit common reading using the larger left endpoint on each nonempty overlap; their two total uncertainty bands overlap and bound their disagreement. Uses actual IntervalOverlap import, no supplied overlap tags, mesh hierarchy, continuity, or integral. Cellwise lower/upper value guards are hypotheses; their widths shrinking and completion remain separate. Stock Lean 4.19.0 exit zero, SHA-256 `dd2057d1fc68500d7e987731905d27b2a9093007fda56a3ee161b9dc1d75f5e6`; displayed [propext, Quot.sound], no choice or sorry. Finite sum proofs use induction.

### Size-free grouping

- [RefinementFibers.lean](RefinementFibers.lean): every refinement of a supplied grouping is exactly independent refinements inside its fibers, pointwise in both directions and preserving refinement order and arbitrary lower bounds. No sizes, units, finite enumeration, induction, or chosen representatives. The abstract block-map core prints no axioms; the adapter for arbitrary equivalence classes uses propext and Quot.sound. The proof is about grouping; it does not establish unique factorization or identify same-kind token permutations with integer factors. Lean 4.19.0 exit zero, SHA-256 `65497b2c711f2c5e233c5db9cd85f9ee74aa22c67cf17c76a654e54738906df1`.

- [EndpointVariation.lean](EndpointVariation.lean): derives all cell envelopes from endpoint values for monotone readouts, then bounds the difference between two arbitrary tagged partitions by their combined width caps times endpoint variation. Also verified for a supplied difference of monotone readouts with combined endpoint variation. No continuity, external cellwise bound, or prescribed refinement; common integer scale and finite tally remain. Imports EnvelopeOverlay. Lean 4.19.0 exit zero, SHA-256 `9769e40719236aa673f87fa6dbc3ca5747bab71f8bdb47d59c8f83193ebb70ab`; displayed [propext, Quot.sound], no choice or sorry. Neither Jordan decomposition nor real-value completion is proved by this module.

- [BandNames.lean](BandNames.lean): two arbitrary located interval families over a supplied dense order give identical strict lower/upper observations exactly when their bands cross-compare. No shared index, preferred sequence, real completion or preexisting named value. Internal compatibility and supplied locatedness are explicit; this does not derive them for the actual quarter arc. Lean 4.19.0 exit zero, SHA-256 `b848240be3407a354ba90010bc11b6955039abc1ded2136a1f3b747828f09331`; displayed theorems print no axioms. Actual use of order hypotheses and logical equality remains distinct from Lean's axiom report.

- [ArcReceiptSupply.lean](ArcReceiptSupply.lean), analysis: construct a common positive stock and its whole finite speed array from the actual denominators. This supplies the formerly assumed speed witnesses to QuarterArcBridge's enclosure. Ordered finite node data and scale remain; no global stock or completed arc claim. Lean 4.19.0 SHA-256 `4b97bb65c73f140376f8660ab12695195963f5de2dd4cda809550797966b77a3`, displayed [propext, Quot.sound], no choice or sorry.
- [StructuralTests.lean](StructuralTests.lean), size-free grouping: derive equivalence from agreement on admitted tests and prove that contexts preserve it when every contextual test has a pointwise replacement among the admitted tests. No numeric readout, time, context composition, finiteness, function equality, or induction. Coverage, invariance and separation are explicit requirements rather than consequences of mere group naming. Lean 4.19.0 SHA-256 `c987bd9b3f8e5a43c7b99e0001e1839896bf0cd85a15d4a2a0c2930ba69f2963`, displayed no axioms.

- [Arc/grouping six-lane pass](ARC-GROUPING-SIX-LANE.md) and [ArcPrecision.lean](ArcPrecision.lean): a supplied grid is no longer a premise of the actual finite speed bracket at any positive rational precision. The hand overlay, contour perturbation, and three independent grouping checks retain separate scopes and are not marked kernel-verified.

- [Exclusion and independent arc encodings six-lane pass](EXCLUSION-ARC-SIX-LANE.md), [ArcCrossScale.lean](ArcCrossScale.lean): derives actual speed-band cross-comparison under unrelated finite scales, without a common named value. Hand lanes distinguish proved exclusion from an executable test witness and from operational termination. The geometric contour bridge and completed-value interpretation remain separate.

- [Pointed-test and contour six-lane pass](POINTED-CONTOUR-SIX-LANE.md), [ContourTagGap.lean](ContourTagGap.lean), [PointedTest.lean](PointedTest.lean): verified exact contour tag disagreement and verified finite witness extraction. The hand tag-split imaginary band gives a stronger concrete next adapter; it is not kernel-checked by this checkpoint.

- [Actual imaginary cell and context six-lane pass](IMAGINARY-CONTEXT-SIX-LANE.md), [ContourImaginary.lean](ContourImaginary.lean): an actual arbitrarily tagged arc cell is confined to the exact two subcell speed brackets, not a perturbative imaginary estimate. Verified local algebra; global tag-mesh assembly and real part remain separate. The hand grouping work makes test reuse and terminal vs guaranteed success explicit.

- [Whole-arc and safe test-deletion six-lane pass](WHOLE-ARC-GROUPING-SIX-LANE.md), [ContourArcBand.lean](ContourArcBand.lean): verified arbitrary finite actual imaginary contour sum and its exact scalar bracket with derived contour stock. Real part, cut identity, and other hand lanes remain separate.

- [ContourReal.lean](ContourReal.lean): actual quarter-arc real-cell numerator is the difference of squared-distance charges; the full finite tagged reading has a common positive contour stock derived from its denominators and absolute physical value at most twice the parameter mesh. No paired tags, symmetry of the mesh, or imaginary cancellation assumption. Uses ContourArcBand and finite length telescoping. Lean 4.19.0 exit zero, SHA-256 `8711a3e3555a63411714c96a79b315575f9899dc1b0445ff7db954a707a57548`; displayed [propext, Quot.sound], no choice or sorry. This gives a finite vanishing bound, not an automatically completed contour value.

- [ArcTaggedGrid.lean](ArcTaggedGrid.lean): derived tag insertion retains valid speed receipts, including endpoint tags, and converts the actual contour band into a scalar endpoint band. The actual imaginary reading sits in that band, which cross-compares with any independently scaled scalar grid. This connects ContourArcBand and ArcCrossScale without supplying a refinement or a common value. Lean 4.19.0 exit zero, SHA-256 `454bfebb25521d28eef8debfa1d3789d029b43b3454f84d8e1b60e24348c8146`; displayed [propext, Quot.sound], no choice or sorry. Rational-cut assembly and square-period equality remain separate.

- [Cubic arc refinement and grouping six-lane pass](CUBIC-ARC-GROUPING-SIX-LANE.md), [ArcCubicGain.lean](ArcCubicGain.lean): exact nonnegative actual endpoint-split gain and cleared cubic debit, checked for arbitrary ordered inputs. The quadratic-mesh global band is a hand consequence pending native finite telescoping. Size-free lanes identify marked local covers, contextual redundancy and admission-before-pooling.

- [ArcCubicTree.lean](ArcCubicTree.lean): exact local arc gain telescopes over arbitrary finite subdivision certificates. For a whole quarter grid, further subdivision increases the raw endpoint reading by at most four thirds of squared physical mesh. Common cleared endpoint readout stock and subdivision certificate remain inputs; no real completion, predetermined refinement schedule, or alleged native overlay generation. Lean 4.19.0 exit zero, SHA-256 `05bc80b0ad362501e2a38ba2f8f394c42bb9960d43fb55172297640a421931b4`; displayed [propext, Quot.sound], no choice or sorry. Imports ArcCubicGain and uses structural induction on finite certificates.

- [SquareFold.lean](SquareFold.lean): exact reflection of actual reciprocal midpoint samples on the centered square. Each mirrored pair cancels its real numerator and equals the scalar quarter-cell contribution in the imaginary coordinate. `square_band` supplies the common stock for any ordered midpoint grid and cross-compares with any independently scaled scalar grid. `square_precision` supplies a symmetric grid and band at every positive rational tolerance. Quarter turns preserve the local receipts. No assumed trigonometric constant, real completion, or general winding theorem. Lean 4.19.0 exit zero; SHA-256 `3efa183a7e4ffded000b4095b0233ebb42e96097855b98cc8e8f1e3825fc2c8c`; displayed [propext, Quot.sound], no choice or sorry.

- [Mismatched contour comparison six-lane pass](CONTOUR-SQUARE-SIX-LANE.md), [ContourSquare.lean](ContourSquare.lean) and [MidpointCurvature.lean](MidpointCurvature.lean): 6.3 Astra's independently replayed theorem compares actual normalized imaginary readings from unrelated quarter-arc tagged grids and centered-square midpoint grids, with no supplied stocks or integral midpoint coordinates. The bound is arc mesh plus half the square mesh. A separate native sign test and real sample fixture show why naive midpoint arguments do not transport. The rational name assembly remains a separate obligation.

- [SharpBandOffsets.lean](SharpBandOffsets.lean): exact characterization of the signed gap between two band readings from the four observed endpoint offsets and a supplied overlap width. Both ends of the allowed gap are attainable at arbitrary admissible offsets, so the usual sum-of-widths fallback cannot be improved using band information alone. Both lower anchors yield the directional maximum-width bound. Common integer stock is explicit; this is sharp interval information, not a claimed optimum among the actual contours. Lean 4.19.0 exit zero; SHA-256 `a4d438c5cc220668754b439104a7786c73e8072a9e011bf07518f55ad6e51412`; displayed [propext, Quot.sound].

- [Strict contour names: model and context comparison](contour-model-benchmark/README.md): three independently replayed proofs of the same strict rational lower and upper names for actual mirrored square midpoint and tagged quarter-arc readings, also identified with scalar endpoints. Both 6.3 proofs add locatedness between arbitrary ordered rational thresholds; the fresh one directly instantiates BandNames and proves disjointness. No common grid, global stock, or completed contour assumed.

- [First-principles contour and grouping expansion](FIRST-PRINCIPLES-CONTOUR-AND-SPLICE.md): executable Cauchy approximation, strict equality in both complex components, sharp zero-split envelope without matching tags, affine invariance with an arbitrary Gaussian similarity, and exact admitted-splice/grouping criteria. Distinct native proofs and precise remaining analytic obligations are indexed in the packet.

- [Whole-loop contour and approximation interoperability](FULL-LOOP-AND-INTEROP.md): whole-square/circle strict names from four independently sampled pieces, uniform finite error, exact signed chart-stock transport, real cancellation in the arbitrary-tag limit, and an iff for incompatible finite merge requests. Scope and independent Lean receipts in the linked packet.

- [Whole square with arbitrary tagged sides](UNMATCHED-SQUARE-LOOP.md): removes reflected midpoint matching and the zero-node restriction from the square’s imaginary contour comparison and strict names. Four independent tagged sides give the same full-loop tests as the circle. Independent weighted positive-stock band pooling also verified.

- [Actual triangles and arbitrary polygons](TRIANGLE-AND-POLYGON-HARD-PASS.md): Lean derives quadratic midpoint cancellation from one vertex separator and splits any guarded closed integer polygon into a signed diamond reference plus an exact finite roster of local defects. The analytic gluing between the two is still open.

- [Actual polygon contour, common stock, and free triangle tags](ACTUAL-POLYGON-CONTOUR.md): verified inverse-square winding residual for constructed uniform midpoint polygon receipts; distinct-stock oriented edge cancellation and arbitrary tags on uniform triangle partitions. Reference-diamond normalization and arbitrary nonuniform partitions remain separate.

- [Strict polygon readouts, reference diamond, and uneven meshes](CONTOUR-NAMES-AND-UNEVEN-MESH.md): conditional on explicit stock/receipt interfaces, the actual polygon and crossing-count diamond agree on strict thresholds at all fine resolutions, the exact diamond similarity handles even and odd grids, and independent nonuniform partitions give triangle cancellation. Remaining: final diamond-to-existing-square/circle strict-name adapter and general nonuniform polygons.

- [Four 6.3 capability lanes, fresh model comparison, and full-to-half-turn deduction](matched-benchmark/README.md): independently verified cross-grid diamond bounds, automatic uneven-triangle receipt construction, and a minimal crossing-convention counterexample. Both matched workers prove the strict decimal-free diamond threshold identification; their axiom tracks differ. Full-to-half-turn and signed threshold transfer also replayed separately.

- [Blind scale-reduction test and four separate analysis reductions](SCALE-BLIND-AND-ANALYSIS-REDUCTIONS.md): both models build scale-independent exact receipts and prove the literal evaluator obstruction. Also verified signed polygon thresholds, least common stock for guarded uniform or uneven cellwise payments, guarded subdivision, and Euler-series Cauchy data with rational separation.

- [Circle, ellipse, and constants from finite arithmetic](CIRCLE-ELLIPSE-AND-CONSTANTS.md): Gaussian exponential partial-sum receipts reuse the Euler recurrence at one, the fifth-turn trace gives the golden quadratic, and exact elliptical chords isolate a single anisotropy correction to the circle. The analytic limit bridges are separate.

- [Ellipse length receipts, mesh convergence argument, and golden split](ELLIPSE-PERIMETER-RECEIPTS.md): Lean verifies constructive one-tick roots, exact secant variation, sharp axis guard and a single-chord obstruction; the end-to-end arbitrary-mesh contraction is presently hand-checked. Golden-angle algebra verified separately from logarithmic-spiral interpretation.

- [Turns first and ellipse overlap](TURNS-FIRST-AND-ELLIPSE-OVERLAY.md): exact static phase plus winding, signed turn/power transport derived from the measured full turn, native two-hop ellipse comparison, constructive clearing stock and arbitrary-grid aggregation. The last raw-chart instantiation and whole analytic perimeter theorem remain separate.

- [Full turn in diameters](DiameterTurns.lean): same finite readouts and both strict threshold tests as a half turn in radii, via a purely linear stock change. Native Lean 4.19 exit zero; `[propext, Quot.sound]`. SHA-256 `fc5c0ec95b960afa74edb2864fff4dfd411e184f69f4339529d7ec6897685992`. Does not remove quadratic metric structure from unrelated constructions.

- [Area and volume from signed boundary certificates](BOUNDARY-AREA-AND-VOLUME.md): six verified lanes yield exact support-weighted area, constructive product intervals, a perimeter/diameter collision, quantitative circle squeeze, static sector compatibility, and apex-independent volume. Ordinary completed circle area is still a separate interpretation.

- [Compare disk meshes without a disk-area witness](CROSS-GRID-AREA.md): Lean derives a directed error bound from pairwise cross containment and shows why small individual gaps alone do not suffice.

- [Circle mesh independence without disk area](CIRCLE-MESH-INDEPENDENCE.md): six-lane hand proof of circumference by arbitrary inscribed refinements, including a quadratic precision schedule and rounding counterexample; separate checked examples do not certify the global theorem.

- [From local bounds to analysis](LOCAL-BOUNDS-TO-ANALYSIS.md): hand-proved common-refinement criterion for metric length, accumulation, and the local fundamental-theorem step. Separates finite compatibility, narrowing, and real interpretation.

- [Merge and readout kernel](MergeReadout.lean): shared refinements force crossed bounds; order-only narrowness gives locatedness; compatible independently indexed bands transport the lower readout in either direction when the hypotheses hold both ways. Native Lean 4.19 exit zero, no axioms printed for all four theorems. SHA-256 `6947e4024cab10af8575b9a9cff1d59071b3134ba37e8141ede94db059c53dee`. Concrete analytic instances remain separate.

- [Arithmetic to both FTC directions](ARITHMETIC-TO-FTC.md): six lanes, native finite tagged additivity and weighted residual telescope; hand bridges, exact missing hypotheses, and new arithmetic and topology questions are separately scoped.

- [Proof guide and 305-file replay inventory](../proof-guide/README.md): exact pinned scope, source search and replay, with first explicit-term, axiom, and premise reductions.

- [Static bracket readings](STATIC-READOUT.md): axiom-free finite comparison of independent rational readouts; separation from real completion and actual infinitesimals.

- [Relation-only proof and arithmetic interpretation](RELATION-AND-NOTATION.md): a symbol-free-of-arithmetic bracket kernel, checked obstruction, explicit numerical adapter and expanded instance audit.

- [Reciprocal and degree](RECIPROCAL-AND-GRADE.md): axiom-free relational inversion and a checked positive monomial instance; distinct from ordinary real completion.

- [Constructing narrow atomic grid receipts](NARROW-GRID-PRECISION.md): explicit plan-to-receipt conversion and all-precision identity density test. Continuous value and real integral bridges remain separate.

- [Full-cell bounds with a modulus](FULL-CELL-MODULUS.md): independently scaled all-points compatibility, an axiom-free narrow-grid reduction, and a checked zero-error oscillating counterexample.

- [Rounded modulus-zone plan](ROUNDED-ZONE-PLAN.md): signed floor certificates, strict uniform cell widths, independent proxy compatibility, and same-statement axiom removal from ModulusZone.

- [Coherent names and weighted overlaps](COHERENT-OVERLAYS.md): exact crossing without an exact shared value, weighted overlap bounds, and axiom-free signed floor construction.

- [Constructed geometric overlay](GEOMETRIC-OVERLAY.md): axiom-free exact row/column widths and direction-blind geometry; finite comparison of the two original tagged scores through the constructed matrix.

- [Independently scaled rational grids](INDEPENDENT-COORDINATE-STOCKS.md): native coverage and weighted scores transport from different abscissa stocks into one geometric overlay.

- [Lipschitz grids and arbitrary tags](LIPSCHITZ-GRIDS-AND-TAGS.md): automatic rational grid supply, quantitative comparison for all independent exact tags, and an explicit graph bridge for one density.

- [Sampler-free relational readouts](SAMPLER-FREE-READOUT.md): finite table supply, a verified representation obstruction, all-table Cauchy agreement and strict integral tests; no global sampler or selected table sequence.

- [Relational integral cut](RELATIONAL-INTEGRAL-CUT.md): full two-sided rational cut properties for actual sampler-free integral readouts, plus optimal fixed-stock strict brackets.

- [Readout dependency reduction](READOUT-DEPENDENCY-REDUCTION.md): unchanged arbitrary-tag and sampler-free Cauchy/locatedness proofs, now with no printed axioms.

- [Adjacent-window addition](WINDOW-ADDITION.md): exact sampler-free joins at every permitted precision and the conditional whole-window lower-cut addition theorem.

- [Rational-window integral](RATIONAL-WINDOW-INTEGRAL.md): supply, exact precision cutoff, full cut and two-sided adjacent-window addition from interior existence and a Lipschitz bound.

- [Constructed affine density](CONSTRUCTED-AFFINE-DENSITY.md): the defining equation supplies all readings and the optimal Lipschitz constant; no separate density premise for cut or addition.

- [Exact affine integral and local secants](AFFINE-INTEGRAL-SECANTS.md): exact cut identification, the sharp endpoint secant bound, and a bounded total density that fails Cauchy.

- [Local rational integral slopes](LOCAL-INTEGRAL-SLOPE.md): all-tag finite bounds, a raw-grid converse, and strict slope brackets for supplied convergent interval cuts.

- [Cauchy graph transport and endpoint motion](CAUCHY-GRAPH-ENDPOINTS.md): selector-free graph lifting, exact cut shifts, and a bounded Pell-name obstruction.

- [Moving endpoint integral cuts](MOVING-ENDPOINT-INTEGRALS.md): cofinal certified fixed-window readings produce a Cauchy cut for ordered named endpoints without a common raw-table cutoff.

- [Named-endpoint additivity](NAMED-INTEGRAL-ADDITION.md): rational restriction, exact zero at equal limits, sign reversal, and ordered three-endpoint composition without synchronized samples.

- [Width cancellation and axiom-free named addition](INTEGRAL-WIDTH-CANCELLATION.md): positive named widths determine unique normalized rates without a quotient primitive.

- [Named secant convergence](NAMED-SECANT-CONVERGENCE.md): fixed windows, convergence along shrinking paths, and a full supplied-Cauchy cut construction with no printed axioms.

- [Named-cut accumulation FTC](NAMED-ACCUMULATION-FTC.md): under the bounded Lipschitz framework, genuine accumulated-value difference quotients converge to the lifted density, without printed axioms.

- 2026-12-14 11:55 UTC: [Local FTC, signed readouts, and reverse-window bridge](LOCAL-FTC-AND-ORIENTATION.md). Replace global Lipschitz by local oscillation; determine reflection from endpoint exchange; derive the reverse cut from a stated remainder certificate.

- 2026-12-14 12:00 UTC: [Reverse FTC from coherent cell readings](REVERSE-LOCAL-FTC.md). Local extensions now build the actual remainder ledger instead of assuming it.

- 2026-12-14 12:05 UTC: [Reverse calculus from endpoint-only pair tests](FTC-ENDPOINT-PAIR-TESTS.md). Same endpoint cut from weaker local receipts; a native example exposes the missing compatibility when intermediate values disagree.

- 2026-12-14 12:10 UTC: [Single-anchor and gauge reverse calculus](FTC-RIGHT-ANCHOR-AND-GAUGES.md). Derive the other endpoint conditions on the uniform route; remove the uniform derivative cutoff on the covered gauge route.

- 2026-12-14 12:15 UTC: [Gauge atlas construction and Pell seam obstruction](FTC-GAUGE-COVERAGE.md). Construct the grid from aligned open charts; positive radii at rational points alone cannot do so.

- 2026-12-14 12:20 UTC: [Completed covers and unrestricted tagged calculus](FTC-COMPLETED-COVER-AND-ORDINARY.md). Compile finite balls without a common stock; derive ordinary convergence from uniform oscillation; certify what can fail outside the covered tags.

- 2026-12-14 12:25 UTC: [Located-cut meshes, binary coverage, and axiom-clean ordinary convergence](FTC-CUT-MESH-AND-CLEAN-OSCILLATION.md). Prove coverage cost and show that uniform oscillation genuinely weakens Lipschitz control.

- 2026-12-14 12:30 UTC: [Common local secant bands to unrestricted tagged sums](FTC-SECANT-BAND-BRIDGE.md). Fully composed named reverse theorem with its explicit local-band, oscillation and compactness hypotheses.

- 2026-12-14 12:35 UTC: [Anchored mean bridge, counterexample and dense tags](FTC-ANCHORED-COMPARISON.md). Distinguish an isolated anchored derivative from interval order; derive all-secant bounds from completed one-center order and remove tag totality.

- 2026-12-14 12:40 UTC: [Pointwise centered reverse FTC](FTC-POINTWISE-CENTERED.md). Replace arbitrary-pair hypotheses with weak one-center increment tests and one stated compactness family.

- 2026-12-14 12:45 UTC: [Positive quotient reverse FTC with one compactness premise](FTC-POSITIVE-QUOTIENTS.md). Derive primitive endpoint Cauchy and uniform graph control instead of assuming them.

- 2026-12-14 12:50 UTC: [Metric and cut-only reverse FTC with zero-width case](FTC-METRIC-AND-CANONICAL.md). Exact metric derivative criteria and selector-free canonical names for the named integral.

- 2026-12-14 12:55 UTC: [Signed derivative and host-order integral limit](FTC-SIGNED-HOST-LIMIT.md). One two-sided quotient criterion and actual convergence in any stated rationally dense complete ordered host.

- 2026-12-14 13:00 UTC: [Concrete cut FTC and approximate density integration](FTC-CONCRETE-CUTS-AND-APPROXIMATE-READINGS.md). Exact endpoint-cut subtraction without an arbitrary supremum; separately, cut existence for approximate ordinates.

- [Reverse calculus with approximate ordinates](FTC-APPROXIMATE-REVERSE-AND-CONTINUITY.md): pointwise centered anchors suffice for the certified integral to recover the primitive increment; arbitrary represented continuity and concrete cut translation checked separately.

- [Signed derivatives and represented approaches](FTC-SIGNED-AND-REPRESENTED-APPROACHES.md): extends anchored quotients beyond rational arguments, derives the approximate reverse theorem from explicit signed derivative and continuity data, and removes density and partition premises for collapsed windows.

- [Irrational ordinates in reverse calculus](FTC-IRRATIONAL-ORDINATE-FIXTURE.md): every supplied Cauchy slope name gives a linear fixture, including a checked Pell slope with no exact rational ordinate at any tag.

- [Completed-tag partitions, the Pell root, and quotient supply](FTC-COMPLETED-TAGS-AND-PELL-ROOT.md): derives cell control without derivative continuity, removes compactness for the irrational linear fixture, and isolates the constructive cost of replacing apartness with non-agreement.

- [Completed-tag gauge convergence](FTC-COMPLETED-GAUGE-CONVERGENCE.md): arbitrary certified finite partitions recover both strict tests of the primitive endpoint change without derivative continuity. Includes a checked ordinary-mesh obstruction and a finite quotient-separation gate.

- [Genuine weighted sums and verification without derivative hypotheses](FTC-GENUINE-WEIGHTED-SUMS-AND-AUDIT.md): formalizes actual completed-tag sums; supplied ledgers suffice to verify the result, while pointwise order compares independently charted primitive increments.

- [Derivative-only integral tests and finite replay](FTC-DERIVATIVE-ONLY-GAUGE-CUT.md): defines the gauge integral's strict tests without the primitive, identifies the endpoint increment when a primitive exists, and separates the finite arithmetic checker from its analytic evidence.

- [Derivative-only cut existence, seams, and sharp acceptance](FTC-CUT-EXISTENCE-AND-SEAMS.md): Cauchy criterion comparing independent partitions, exact seam addition with localized obligations, compactness-free zero width, and eventual completeness of rational replay.

- [Forward accumulation rates and reusable checks](FTC-FORWARD-RATES-AND-REUSABLE-CHECKS.md): signed rational secants at arbitrary represented centers, intrinsic gluing under explicit seam decisions, and cached verification invariant under independent rational recoding.

- [Completed-endpoint secants and seam continuity](FTC-COMPLETED-SECANTS-AND-SEAM-CONTINUITY.md): forward FTC for two represented approaches, intrinsic addition without exact side decisions under seam continuity, and reusable checker under certified regrouping.

- [Derived subinterval integrability, bounded seams, and raw ratios](FTC-SUBINTERVALS-BOUNDED-SEAMS-AND-RAW-RATIOS.md): supplies the forward FTC frame from pointwise continuity, replaces seam continuity by a bounded strip, and verifies signed ratio computation and composition without representative normalization.

- [Five observable ratio behaviors and a constructive step integral](FIVE-RATIO-BEHAVIORS-AND-UNDECIDED-STEP.md): exact minimal factorability summaries, continuity recovered from rational-neighbor charts, and closed-band integration without deciding undecided step tags.

- [Rational data recover represented density, step meshes, and unknown ratios](RATIONAL-DENSITY-STEP-MESH-AND-HIDDEN-RATIOS.md): derives completed density without preassigned values, ordinary convergence for every fine signed-step grid, and binary witnesses for independent unknown ratio seams.

- [Action divisibility, planar rates, and mixed integrals](ACTION-DIVISIBILITY-PLANAR-AND-MIXED-CALCULUS.md): defines primes by preserved properties, checks shared-displacement real-parameter calculus for complex and split-complex coordinates, and proves exact mixed step/continuous integration.

- [Minimal divisibility and planar division](MINIMAL-DIVISIBILITY-AND-PLANAR-DIVISION.md): finite observer with exact optimal state count, precise division scope for complex and split-complex pairs, and cut-test translation independent of convergence.

- [Joint divisibility, segment calculus, and piecewise meshes](JOINT-DIVISIBILITY-SEGMENT-AND-PIECEWISE-MESH.md): minimal joint cycle, exact oriented segment reduction, and integrability criteria for independent seam-aligned grids.

- [Marked-cycle minimization, straight-segment convergence, and unaligned meshes](MARKED-CYCLE-AND-UNALIGNED-MESH.md)

- [Unary primality limit and agreement of integral constructions](UNARY-PRIME-LIMIT-AND-INTEGRAL-AGREEMENT.md)

- [Binary primality limit, polygon meshes, and ordinary tags](BINARY-PRIME-LIMIT-AND-POLYGON-MESH.md)

- [Fixed-radix primality limit, completed tags, and actual crossing chords](RADIX-PRIME-LIMIT-AND-CROSSING-CHORDS.md)

- [Finite polygon chord sums, represented grids, and odd divisibility](FINITE-POLYGON-AND-REPRESENTED-GRID.md)

- [Endpoint receipts, represented subintervals, and exact even-divisor states](ENDPOINT-RECEIPTS-AND-REPRESENTED-WINDOWS.md)

- [Local strict FTC, exact pole-cleared contour example, and raw divisor compiler](LOCAL-FTC-AND-EXACT-POLE-FIXTURE.md)

- [Exact planar contours, point-spike obstruction, and coprime radix readers](PLANAR-EXACT-CONTOUR-AND-REGISTERED-SPIKE.md)

- [Derived complex and split-complex pole guards and whole-radix divisibility](DERIVED-POLE-GUARDS-AND-RADIX-CHAIN.md)

- [Exact closed polygons, bounded simple-pole obstruction, and partial radix factors](CLOSED-POLYGON-AND-SIMPLE-POLE-OBSTRUCTION.md)

- [Simple reciprocal square, Gaussian obstruction, and all-base suffix visibility](SIMPLE-RECIPROCAL-SQUARE-AND-SUFFIX-VISIBILITY.md)

- [Geometric circle length, rational enclosures, and exact all-base suffix counts](GEOMETRIC-CIRCLE-AND-EXACT-SUFFIX-COUNT.md)

- [Geometric turn supremum, accelerated rational brackets, and an all-base minimal compiler](GEOMETRIC-TURN-SUPREMUM-AND-MINIMAL-COMPILER.md)

- [Completed circle polygons and compact minimal-state transition certificates](COMPLETED-CIRCLE-POLYGONS-AND-TRANSITION-CERTIFICATE.md)

- [Constructive local circle inverse, exact quadrant-choice cost, and direct machine decoder](CONSTRUCTIVE-CIRCLE-INVERSE-AND-DIRECT-DECODER.md)

- [Constructive whole-circle overlap atlas and exact radix stopping](CONSTRUCTIVE-CIRCLE-ATLAS-AND-EARLY-RADIX-STOP.md)

- [Chart-independent finite polygons and sharp radix stopping](CHART-INDEPENDENT-POLYGONS-AND-SHARP-RADIX-STOP.md)

- [Verified rational-program FTC, certificate boundary, chart order, and machine relabeling](VERIFIED-RATIONAL-PROGRAM-FTC-AND-CERTIFICATE-BOUNDARY.md)

- [Executable ordinary quadrature, chart-free turn pairs, and shortest suffix horizon](EXECUTABLE-QUADRATURE-AND-CHART-FREE-TURN-PAIRS.md)

- [Represented endpoint reports, completed turns, and per-pair shortest suffixes](REPRESENTED-ENDPOINT-REPORTS-AND-COMPLETED-TURNS.md)

- [Six lanes: fixed quadrature meshes, exact quotient residuals, turn lifts and minimum suffix panels](SIX-LANE-FIXED-MESH-TURN-LIFT-AND-MINIMUM-PANELS.md)

- [Uniform rational derivative rates, guarded turn refinement, and exact panel decoding](UNIFORM-RATIONAL-RATES-AND-GUARDED-TURN-REFINEMENT.md)

- [Both calculus directions for certified rational programs, avoiding rays, and one-bit limits](BIDIRECTIONAL-CALCULUS-FOR-CERTIFIED-RATIONAL-PROGRAMS.md)

- [Formula-independent increment recovery, reference-independent turn counts, and exact parity](FORMULA-INDEPENDENT-INCREMENT-RECOVERY-AND-TURN-COUNTS.md)

- [Completed endpoint families, safe turn edges, and physical suffix limits](COMPLETED-ENDPOINT-FAMILIES-AND-SAFE-TURN-EDGES.md)

- [Tubed tags, open semicircles and fault coverage](./TUBED-TAGS-AND-ANTIPODE-TEST.md): verified strict-window recovery from independent precision witnesses, exact rational witnesses for nonantipodal edges, and single-flip readout coverage (2026-12-14).

- [Represented meshes, common turn guards and exact suffix repetition](./REPRESENTED-MESH-FTC-AND-JOINT-TURN-GUARDS.md): independently timed seam additivity, a sharp joint semicircle criterion, and tight redundancy for power moduli (2026-12-14).

- [Local calculus, anchored turn tests and exact correction](./LOCAL-FTC-ANCHORED-TURNS-AND-EXACT-CORRECTION.md): pointwise forward recovery, sharp anchored triple sufficiency, and optimal correction of physical suffix replies (2026-12-14).

- [One whole integral and a local derivative](./ONE-WHOLE-INTEGRAL-LOCAL-FTC.md): derives local integration windows and interior forward FTC without an assumed primitive (2026-12-14).

- [Closed-window calculus and positive obstructions](./CLOSED-WINDOW-CALCULUS-AND-POSITIVE-OBSTRUCTIONS.md): one integral supplies all subwindows, finite turn obstruction certificates, and exact fixed-panel distance (2026-12-14).

- [Additive accumulation, optimal panels and the turn decision boundary](./ADDITIVE-ACCUMULATION-AND-OPTIMAL-PANELS.md): signed cocycle and uniqueness, least physical panel width, and the exact logical cost of total turn coverage (2026-12-14).

- [The forward FTC from data, distinct panels and turn boundaries](./FTC-FROM-UNIFORM-DATA-AND-DISTINCT-PANELS.md): constructs the integral without a supplied primitive or integral, with finite optimization and three-outcome turn certification (2026-12-14).

- [Reverse FTC with local covers, sharp turn witnesses, and distinct-panel costs](./REVERSE-FTC-LOCAL-COVERS-AND-SHARP-COSTS.md): represented reverse calculus under explicit coverage, sharp four-site witnesses, and direct panel pricing (2026-12-14).

- [Gauge recovery, quantitative turn witnesses, and adaptive lower bounds](./GAUGE-RECOVERY-AND-ADAPTIVE-LOWER-BOUND.md): cofinal weak subdivisions, fixed turn effort, and optimal worst-case adaptive readout bounds (2026-12-14).

- [Constructing gauge divisions and testing adaptive thresholds](./GAUGE-ATLAS-AND-ADAPTIVE-THRESHOLDS.md): certified gauge atlas, reduced turn witness search, and adaptive radix-power bounds (2026-12-14).

- [Disappearing exceptions, no-loss turn witnesses, and noisy adaptive search](./WEIGHTED-EXCEPTIONS-AND-NO-LOSS-TURNS.md): exact integral without continuity, same-effort turn reduction, and provably optimal small noisy channels (2026-12-14).

- [Sharp spike mesh rates, same-effort witness search, and one-flip queries](./SHARP-SPIKE-MESH-AND-SAME-EFFORT-SEARCH.md): a matching lower witness, streaming turn compression, and an adaptive sphere-gap bound (2026-12-14).

- [Finite budgets for superposed exceptions and counted proof search](./FINITE-EXCEPTION-BUDGETS-AND-QUERY-COUNTS.md): exact finite-subsum integral stability, counted same-effort turn search, and a sharp threshold counterstate (2026-12-14).

- [Signed integral invariance and exact query barriers](./SIGNED-INVARIANCE-AND-EXACT-QUERY-BARRIERS.md): all-oriented subwindow invariance, a scoped quadratic oracle lower bound, and verified noisy threshold optimization (2026-12-14).

- [Composable receipts and exact search reductions](./COMPOSABLE-RECEIPTS-AND-EXACT-SEARCH-REDUCTIONS.md): series and parallel receipt congruence, sorted angular pruning, and live threshold-state compression (2026-12-14).

- [Shared tags and verified preprocessing](SHARED-TAGS-AND-VERIFIED-PREPROCESSING.md): exact same-domain criterion and counterexample for relational integrals, verified turn sort and lookup from unsorted coordinates, and reflected threshold cache. [Lean replay receipt](SHARED-TAGS-AND-VERIFIED-PREPROCESSING-RECEIPT.md).

- [Local-limit repair and bounded reuse](LOCAL-LIMIT-REPAIR-AND-BOUNDED-REUSE.md): preserves integrals while repairing common tags, bounds turn-search classification and extraction, and verifies recursive threshold caching. [Lean replay receipt](LOCAL-LIMIT-REPAIR-AND-BOUNDED-REUSE-RECEIPT.md).

- [Oscillation limits and exact access](OSCILLATION-LIMITS-AND-EXACT-ACCESS.md): canonical local limit without a selected sampler, exact sum criterion, balanced addressing, and cross-width threshold reuse. [Lean replay receipt](OSCILLATION-LIMITS-AND-EXACT-ACCESS-RECEIPT.md).

- [Shared limits and frozen coordinate inputs](COMMON-LIMITS-AND-FROZEN-COORDINATES.md): certified common sites and a reusable tape read, with [independent replay](COMMON-LIMITS-AND-FROZEN-COORDINATES-REPLAY.txt).

- [Independent tags and exact early exit](INDEPENDENT-TAGS-AND-EXACT-EARLY-EXIT.md): same cells without common sample tags, sentinel-based coordinate ingestion, and reduced dominance comparisons. [Independent replay](INDEPENDENT-TAGS-AND-EXACT-EARLY-EXIT-REPLAY.txt).

- [Retagging and single-pass limits](RETAGGING-AND-SINGLE-PASS-LIMITS.md): a sharp mixed-partition criterion, one-pass coordinate ingestion, and the exact lower bound for singleton donor queries. [Independent replay](RETAGGING-AND-SINGLE-PASS-LIMITS-REPLAY.txt).

- [Cross-partition converse and exact work](CROSS-PARTITION-CONVERSE-AND-EXACT-WORK.md): the independent-tag integral exists iff both marginals do, with shorter bank accounting and an exact partial-query bound. [Independent replay](CROSS-PARTITION-CONVERSE-AND-EXACT-WORK-REPLAY.txt).

- [Cell-rectangle criterion and batch budget](CELL-RECTANGLE-CRITERION-AND-BATCH-BUDGET.md): single-partition and ordered-cell tests for mixed-partition convergence, exact rate transport, and the cost of batched donor queries. [Independent replay](CELL-RECTANGLE-CRITERION-AND-BATCH-BUDGET-REPLAY.txt).

- [Monotone readings and one budget](MONOTONE-READINGS-AND-ONE-BUDGET.md): bounded multivalued monotone integrability, one total budget for finite subinterval selections, and the exact promised donor-gap cost. [Independent replay](MONOTONE-READINGS-AND-ONE-BUDGET-REPLAY.txt).

- [Endpoint stairs and primitive tests](ENDPOINT-STAIRS-AND-PRIMITIVE-TESTS.md): exact integral cuts from monotone endpoint sums, local primitive recovery, and derived query prices for arbitrary count promises. [Independent replay](ENDPOINT-STAIRS-AND-PRIMITIVE-TESTS-REPLAY.txt).

- [Derivative from dense readings and local witnesses](DERIVATIVE-FROM-DENSE-READINGS-AND-LOCAL-WITNESSES.md): strict derivative determined by a dense subgraph, converse primitive tests with actual tags, and a decisive positional promise. [Independent replay](DERIVATIVE-FROM-DENSE-READINGS-AND-LOCAL-WITNESSES-REPLAY.txt).

- [Two-sided samples and primitive recovery](TWO-SIDED-SAMPLES-AND-PRIMITIVE-RECOVERY.md): strict derivative criterion for monotone readings, one good legal tag per cell for primitive recovery, and exact finite positional-query depth. [Independent replay](TWO-SIDED-SAMPLES-AND-PRIMITIVE-RECOVERY-REPLAY.txt).

- [Anchored slopes and derived integrability](ANCHORED-SLOPES-AND-DERIVED-INTEGRABILITY.md): ordinary one-fixed-endpoint monotone differentiation, derivation of Ready under uniform secant control, and exact fixed-coordinate separation. [Independent replay](ANCHORED-SLOPES-AND-DERIVED-INTEGRABILITY-REPLAY.txt).

- [One-sided cuts and local covers](ONE-SIDED-CUTS-AND-LOCAL-COVERS.md): monotone jump tests, finite-cover primitive recovery, and an exact exponential adaptive-query separation. [Independent replay](ONE-SIDED-CUTS-AND-LOCAL-COVERS-REPLAY.txt).

- [One-sided derivatives and fading exceptions](ONE-SIDED-DERIVATIVES-AND-FADING-EXCEPTIONS.md): separate monotone side limits, finite or fading exceptional-site recovery, and sharp adaptive-to-fixed query separation. [Independent replay](ONE-SIDED-DERIVATIVES-AND-FADING-EXCEPTIONS-REPLAY.txt).

- [Side witnesses, geometric exceptions, and exact saturation](SIDE-WITNESS-COST-AND-GEOMETRIC-EXCEPTIONS.md): exact logical cost for step derivatives, small-cover recovery without fading amplitudes, and necessary structure at the adaptive-query cap. [Independent replay](SIDE-WITNESS-COST-AND-GEOMETRIC-EXCEPTIONS-REPLAY.txt).

- [Closed bands, exact side costs, and query deficit](CLOSED-BANDS-EXACT-SIDE-COST-AND-QUERY-DEFICIT.md): derived buffers, strict non-fading example, computational derivative equivalence, and exact near-saturation accounting. [Independent replay](CLOSED-BANDS-EXACT-SIDE-COST-AND-QUERY-DEFICIT-REPLAY.txt).

- [Cofinal feeds, clustered exceptions, and exact divisibility reads](COFINAL-READS-CHEAP-COVERS-AND-EXACT-DIVISIBILITY.md): derive regular approximants without a schedule, transfer cheap closed covers to clustered block unions, and compute the exact bit-query optimum for divisibility. [Independent replay](COFINAL-READS-CHEAP-COVERS-AND-EXACT-DIVISIBILITY-REPLAY.txt).

- [Strict comparisons, weighted covers, and shared wiring](STRICT-COMPARISON-TAPES-WEIGHTED-COVERS-AND-SHARED-WIRING.md): executable tapes from verifiable comparisons, a common height bound derived from cover evidence, and exact shared-address divisibility cost. [Independent replay](STRICT-COMPARISON-TAPES-WEIGHTED-COVERS-AND-SHARED-WIRING-REPLAY.txt).

- [Executable brackets, cover composition, and residue cost](EXECUTABLE-BRACKETS-COVER-COMPOSITION-AND-RESIDUE-READS.md): discover initial bounds, compose multivalued cover comparisons with separate additive budgets, and compute exact reads for comparing residues. [Independent replay](EXECUTABLE-BRACKETS-COVER-COMPOSITION-AND-RESIDUE-READS-REPLAY.txt).

- [Weak signals, chain budgets, and joint residue reads](WEAK-PULSES-EXACT-CHAIN-BUDGETS-AND-JOINT-RESIDUES.md): recover strict comparisons from weak pulses, preserve exact budgets across finite chains, and compute the exact joint bit cost. [Independent replay](WEAK-PULSES-EXACT-CHAIN-BUDGETS-AND-JOINT-RESIDUES-REPLAY.txt).

- [Passive points, changing cover chains, and complete verdicts](PASSIVE-POINTS-CHANGING-CHAINS-AND-COMPLETE-READOUTS.md): construct points from reports alone, recover primitives from tolerance-dependent routes, and return full residue vectors without additional reads. [Independent replay](PASSIVE-POINTS-CHANGING-CHAINS-AND-COMPLETE-READOUTS-REPLAY.txt).

- [One-pass consumers, necessary covers, and affine residues](ONE-PASS-POINTS-NECESSARY-COVERS-AND-AFFINE-READS.md): certify finite-prefix approximations, derive geometric threshold coverage with explicit witness status, and find exact reads around any satisfying assignment. [Independent replay](ONE-PASS-POINTS-NECESSARY-COVERS-AND-AFFINE-READS-REPLAY.txt).

- [Resumable approximations, exact thresholds, and feasibility](RESUMABLE-APPROXIMATION-THRESHOLDS-AND-PARITY-CERTIFICATES.md): no rereads across finite requests, two-direction zero integral criterion with explicit survey evidence, and constrained arithmetic read compilation. [Independent replay](RESUMABLE-APPROXIMATION-THRESHOLDS-AND-PARITY-CERTIFICATES-REPLAY.txt).

- [Sharp stopping, derived heights, and parity elimination](SHARP-STOPPING-DERIVED-HEIGHTS-AND-PARITY-ELIMINATION.md): exact midpoint stopping, boundedness recovered from a strict test, and elimination rather than assignment branching. [Independent replay](SHARP-STOPPING-DERIVED-HEIGHTS-AND-PARITY-ELIMINATION-REPLAY.txt).

- [Completion lower bounds, signed caps, and packed parity](COMPLETION-LOWER-BOUNDS-SIGNED-CAPS-AND-PACKED-PARITY.md): parity row packing, sharp stopping for deterministic accepted-input protocols, and boundedness derived without nonnegativity. [Independent replay](COMPLETION-LOWER-BOUNDS-SIGNED-CAPS-AND-PACKED-PARITY-REPLAY.txt).

- [Indexed lower bounds, signed oscillation, and packed solver](INDEXED-LOWER-BOUNDS-SIGNED-OSCILLATION-AND-PACKED-SOLVER.md): arbitrary-address transcript bounds, exact signed integrability via finite packings, and full Boolean-row parity elimination. [Independent replay](INDEXED-LOWER-BOUNDS-SIGNED-OSCILLATION-AND-PACKED-SOLVER-REPLAY.txt).

- [Address coverage, Lipschitz transport, and XOR certificates](ADDRESS-COVERAGE-LIPSCHITZ-TRANSPORT-AND-XOR-CERTIFICATES.md): exact fixed-address criterion and adaptive obstruction, sampler-free signed transport, and complete independent inconsistency certificates. [Replay](ADDRESS-COVERAGE-LIPSCHITZ-TRANSPORT-AND-XOR-CERTIFICATES-REPLAY.txt).

- [Exact adaptive feasibility, cut transforms, and one-pass certificates](EXACT-ADAPTIVE-FEASIBILITY-CUT-TRANSFORMS-AND-ONE-PASS-CERTIFICATES.md): optimal stopping for a prescribed policy, constructive absolute value and clipping, and single-run parity explanations. [Independent replay](EXACT-ADAPTIVE-FEASIBILITY-CUT-TRANSFORMS-AND-ONE-PASS-CERTIFICATES-REPLAY.txt).

- [Full cut recovery, the absolute integral, and parity consequences](FULL-CUT-RECOVERY-ABSOLUTE-INTEGRAL-AND-PARITY-CONSEQUENCES.md): exact all-precision address criterion, constructively derived integral dominance, and executable consequence checking. [Independent replay](FULL-CUT-RECOVERY-ABSOLUTE-INTEGRAL-AND-PARITY-CONSEQUENCES-REPLAY.txt).

- [Resumable adaptive reading, finite variation, and parity receipts](RESUMABLE-ADAPTIVE-READING-PARTITION-VARIATION-AND-PARITY-RECEIPTS.md): exact policy-state reuse, two-sided finite partition comparison, and proof composition without elimination. [Independent replay](RESUMABLE-ADAPTIVE-READING-PARTITION-VARIATION-AND-PARITY-RECEIPTS-REPLAY.txt).

- [Hard address deadlines, variation, and certified parity bases](HARD-ADDRESS-DEADLINES-VARIATION-AND-CERTIFIED-PARITY-BASES.md): constructive forced address visits, exact finite-partition least upper bound, and certified row compression. [Independent replay](HARD-ADDRESS-DEADLINES-VARIATION-AND-CERTIFIED-PARITY-BASES-REPLAY.txt).

- [Global adaptive tests, finite attainment, and minimal parity](GLOBAL-ADAPTIVE-TEST-FINITE-ATTAINMENT-AND-MINIMAL-PARITY.md): isolated-beacon completeness, exact finite variation attainment, and minimum parity presentation size. [Independent replay](GLOBAL-ADAPTIVE-TEST-FINITE-ATTAINMENT-AND-MINIMAL-PARITY-REPLAY.txt).

- [Persistent mixed variation and exact information limits](PERSISTENT-MIX-AND-EXACT-INFORMATION-LIMITS.md): exact signed-mass defect, finite nonattainment criterion, adaptive omniscience boundary, and minimum consistent or inconsistent parity presentations. [Independent replay](PERSISTENT-MIX-AND-EXACT-INFORMATION-LIMITS-REPLAY.txt).

- [Signed subwindows and minimal source explanations](SIGNED-SUBWINDOWS-AND-MINIMAL-SOURCE-EXPLANATIONS.md): exact local sign criterion, dyadic shell transfer, weaker adaptive decision prices, and sharp original-row contradiction support. [Independent replay](SIGNED-SUBWINDOWS-AND-MINIMAL-SOURCE-EXPLANATIONS-REPLAY.txt).

- [An alternating integral and irreducible proofs](AN-ALTERNATING-INTEGRAL-AND-IRREDUCIBLE-PROOFS.md): actual finite nonattainment, exact constant areas, global adaptive matrix principle, and deletion-minimal parity circuits. [Independent replay](AN-ALTERNATING-INTEGRAL-AND-IRREDUCIBLE-PROOFS-REPLAY.txt).

- [Exact wave readings and global decision limits](EXACT-WAVE-READINGS-AND-GLOBAL-DECISION-FLOOR.md): exact finite shell blocks, normalized absolute mass, two-color equivalence, and shortest XOR refutations. [Independent replay](EXACT-WAVE-READINGS-AND-GLOBAL-DECISION-FLOOR-REPLAY.txt).

- [Exact wave total and shared-coordinate proof budgets](EXACT-WAVE-TOTAL-AND-SHARED-COORDINATE-COSTS.md): absolute integral one third, strict finite nonattainment, sticky-stream limits, and exact support pricing across shared coordinates. [Independent replay](EXACT-WAVE-TOTAL-AND-SHARED-COORDINATE-COSTS-REPLAY.txt).

- [Exact signed wave and one-bit proof costs](EXACT-SIGNED-WAVE-AND-ONE-BIT-PROOF-COST.md): signed total one fifth, both clipped masses, optimal cofinal scheduling, and exact separator pricing. [Independent replay](EXACT-SIGNED-WAVE-AND-ONE-BIT-PROOF-COST-REPLAY.txt).

- [Exact geometric deficit and matching syndromes](EXACT-GEOMETRIC-DEFICIT-AND-MATCHING-SYNDROMES.md): exact aligned partition error, sharp single-hit window, and arbitrary-width contradiction budgets. [Independent replay](EXACT-GEOMETRIC-DEFICIT-AND-MATCHING-SYNDROMES-REPLAY.txt).

- [Exact aligned tolerance and sharp bounded search](EXACT-ALIGNED-TOLERANCE-AND-SHARP-BOUNDED-SEARCH.md): executable optimal aligned depth, local shell snapping, sharp repeated latency, and cheapest syndrome representatives. [Independent replay](EXACT-ALIGNED-TOLERANCE-AND-SHARP-BOUNDED-SEARCH-REPLAY.txt).

- [Optimal dyadic seams and exact mixed scheduling](OPTIMAL-DYADIC-SEAMS-AND-EXACT-MIXED-SCHEDULING.md): unique seam-only optimum, sharp corrected latency, and incremental minimum-syndrome update. [Independent replay](OPTIMAL-DYADIC-SEAMS-AND-EXACT-MIXED-SCHEDULING-REPLAY.txt).

- [Arbitrary two-cell optimum and verified syndrome cache](ARBITRARY-TWO-CELL-OPTIMUM-AND-VERIFIED-SYNDROME-CACHE.md): exact optimal split even off dyadic seams, supported strict derivative, materialized parity cache, and uniform separator equivalence. [Independent replay](ARBITRARY-TWO-CELL-OPTIMUM-AND-VERIFIED-SYNDROME-CACHE-REPLAY.txt).

- [All finite partitions, exact tolerance, and sparse certificates](PRIMITIVE-PREFIX-BOUNDS-AND-SPARSE-CERTIFICATES.md): global finite-budget optimum for the constructed wave, exact rational tolerance, sparse parity cache, and exact stream-assembly principle. [Independent replay](PRIMITIVE-PREFIX-BOUNDS-AND-SPARSE-CERTIFICATES-REPLAY.txt).

- [Strict partition conditions and augmented rank](STRICT-PARTITION-CONDITIONS-AND-AUGMENTED-RANK.md): strict marginal improvement, represented shell signs, remaining uniqueness hypothesis, and exact sparse rank size. [Independent replay](STRICT-PARTITION-CONDITIONS-AND-AUGMENTED-RANK-REPLAY.txt).

- [Unique peak ladders and replayable sparse proofs](UNIQUE-PEAK-LADDERS-AND-REPLAYABLE-SPARSE-PROOFS.md): full position uniqueness, transferable marginal law, seam limit obstruction, and independent sparse receipt replay. [Independent replay](UNIQUE-PEAK-LADDERS-AND-REPLAYABLE-SPARSE-PROOFS-REPLAY.txt).

- [Partition budget gaps, seam slopes, and first contradictions](PARTITION-BUDGET-GAPS-AND-FIRST-CONFLICT.md): strict stability, exact extra-cut credits, the seam derivative obstruction, and shortest incremental contradiction witnesses. [Independent replay](PARTITION-BUDGET-GAPS-AND-FIRST-CONFLICT-REPLAY.txt).

- [Untagged endpoints, unequal peak ratios, and earliest contradictions](UNTAGGED-ENDPOINTS-AND-EARLIEST-CONTRADICTIONS.md): endpoint derivative without a tag, actual fixed-center failure at internal seams, clipped nongeometric peak ladder, and earliest-conflict replay. [Independent replay](UNTAGGED-ENDPOINTS-AND-EARLIEST-CONTRADICTIONS-REPLAY.txt).

- [Nonvacuous slopes and incremental conflicts](NONVACUOUS-SLOPES-AND-INCREMENTAL-CONFLICTS.md): exact domain of the derivative test, sharp clip and extension threshold, and one-store live contradiction detection. [Independent replay](NONVACUOUS-SLOPES-AND-INCREMENTAL-CONFLICTS-REPLAY.txt).

- [Cofinal derivative transfer and local replay](COFINAL-DERIVATIVE-TRANSFER-AND-LOCAL-REPLAY.md): shared-span slope transfer, anchored uniqueness, sharp actual crop threshold, and a stitchable live audit. [Independent replay](COFINAL-DERIVATIVE-TRANSFER-AND-LOCAL-REPLAY-REPLAY.txt).

- [Common readouts, finite reverse recovery, and cache-free certificates](COMMON-READOUTS-AND-FINITE-RECOVERY.md): shared integral and derivative reads, explicit finite reverse-calculus covers, unique threshold cuts, and independent lower proof certificates. [Independent replay](COMMON-READOUTS-AND-FINITE-RECOVERY-REPLAY.txt).

- [Constructive covers and signed crop optima](CONSTRUCTIVE-COVERS-AND-SIGNED-CROP-OPTIMA.md): arbitrary rational affine reverse recovery, endpoint-independent optimal cut gains, and the exact circuit-versus-ambient dual gap. [Independent replay](CONSTRUCTIVE-COVERS-AND-SIGNED-CROP-OPTIMA-REPLAY.txt).

- [Ranked covers and stronger certificates](RANKED-COVERS-AND-STRONGER-CERTIFICATES.md): square-primitive reverse recovery, exact one-cut optimizer switch, and a complete cache-free lower checker. [Independent replay](RANKED-COVERS-AND-STRONGER-CERTIFICATES-REPLAY.txt).

- [Polynomial recovery and finite envelopes](POLYNOMIAL-RECOVERY-AND-FINITE-ENVELOPES.md): arbitrary rational quadratic recovery, exact all-budget crop switch, and the minimum universal probe roster. [Independent replay](POLYNOMIAL-RECOVERY-AND-FINITE-ENVELOPES-REPLAY.txt).

- [Cubic recovery, exact optimizer lists, and effective width](CUBIC-RECOVERY-AND-EFFECTIVE-WIDTH.md): monomial finite-cover recovery, exact rational cubic secants, exhaustive switch optimizer lists, and panel-dependent probe compression. [Independent replay](CUBIC-RECOVERY-AND-EFFECTIVE-WIDTH-REPLAY.txt).

- [General cubic recovery and panel rank](GENERAL-CUBIC-RECOVERY-AND-PANEL-RANK.md): actual cubic finite atlases, verified all-degree Horner secants, exact switch margin, and independent-panel probe rank. [Independent replay](GENERAL-CUBIC-RECOVERY-AND-PANEL-RANK-REPLAY.txt).

- [All-degree rational polynomial recovery](ALL-DEGREE-RATIONAL-POLYNOMIAL-RECOVERY.md): ordinary reverse recovery from coefficient lists and the coefficient derivative, arbitrary-shell division envelope, and exact proof-search projection. [Independent replay](ALL-DEGREE-RATIONAL-POLYNOMIAL-RECOVERY-REPLAY.txt).

- [Guarded reciprocal recovery and projected replay](GUARDED-RECIPROCAL-RECOVERY-AND-PROJECTION.md): explicit pole-free recovery, quotient secant algebra, arbitrary ladder threshold, and literal proof-mask preservation. [Independent replay](GUARDED-RECIPROCAL-RECOVERY-AND-PROJECTION-REPLAY.txt).

- [Guarded rational-function recovery and exact classifications](GUARDED-RATIONAL-FUNCTION-RECOVERY.md): arbitrary polynomial quotients, complete peak-ladder optimizer classification, and literal live checker projection.

- [Named quotient readouts and exact finite decisions](NAMED-QUOTIENT-AND-EXACT-READOUT.md): quotient and slope at represented real points, exact rational optimizer, and incremental projected cache audit.

- [Quotient rule on represented intervals](QUOTIENT-RULE-ON-REPRESENTED-INTERVALS.md): quotient-rule integration on represented subintervals, rational reverse recovery, and axiom-free value and slope cuts.

- [Reverse FTC at represented real endpoints](REAL-QUOTIENT-ENDPOINT-RECOVERY.md): exact guarded quotient endpoint recovery, reusable uniform mesh transfer, smaller audit receipts, and selector sharpness.

- [Completed endpoint transfer beyond rational functions](GENERAL-COMPLETED-ENDPOINT-TRANSFER.md): any compatible bounded secant packet, sharp midpoint optimizer, and checked bit-only stream.

- [Both directions of the FTC from compatible secants](FUNDAMENTAL-THEOREM-FROM-SECANTS.md): exact represented endpoint recovery and interior differentiation with no additional bound or continuity input.

- [Canonical secants and a piecewise quadratic test](CANONICAL-SECANTS-AND-PIECEWISE-TEST.md): rational endpoint reconstruction, near/separated modulus split, exact truncated square, and two finite selector improvements.

- [The fundamental theorem for a piecewise quadratic across zero](TRUNCATED-SQUARE-FUNDAMENTAL-THEOREM.md): unconditional piecewise instance, reusable local admission criterion, ladder saturation and exact compressed pricing.
