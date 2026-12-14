# Six-lane pass: independent arc presentations and observable grouping

The two tracks remain logically separate. All arguments below are hand deductions unless explicitly marked Lean-checked.

## Analysis

1. **Derived finite supplier, Lean-checked.** For any positive integer ratio A/B, take B+1 equal subdivisions of the quarter-circle parameter interval. ArcReceiptSupply supplies the positive common speed stock for this particular partition. ArcPrecision proves nonnegative bracket width and strict physical width less than A/B by clearing the positive stock. This needs no supplied grid or completed value; it does use ordinary integer scale and finite induction.
2. **Two-grid overlap, hand.** For speed 2/(1+t²), pass to intersections of arbitrary rational cells. Their endpoint envelopes strengthen both parent envelopes, and each parent's cell length is conserved. Consequently the overlap's speed bracket lies in both independently given bands. The speed drop across the whole parameter interval is one, yielding width at most the overlap mesh. This is not yet a native cross-scale comparison of the actual arc.
3. **Contour perturbation, hand.** The rational Cayley map z(t)=(1+it)/(1-it) has exact secant factorization. For a tag between endpoints, the reciprocal contour contribution differs from the imaginary tagged speed contribution by at most twice the cell width squared using squared rational norm guards. With mesh h, the total perturbation is at most 2h; its real part is bounded by the same amount and its imaginary part lies in the endpoint speed band enlarged by 2h on either side. This is a distinct bridge from actual contour readings, not a Lean theorem here.

Together, the supplied finite precision and cross-band comparison are the inputs for BandNames.lean. The composite rational-order instantiation and contour transfer remain to be checked as a whole.

## Size-free grouping

4. **Combine tests, hand.** Agreement under the union of two test families is exactly agreement under each family. A proposed joint readout can replace both exactly if its equality classes match the intersection of their equality classes. Separation is needed only among pairs actually attainable, not every imaginable pair. A disagreement proof does not constructively identify a distinguishing component without a witness or search.
5. **Hidden-block lamp, hand.** Fix bit states and let the lamp report parity. A clear at a port clears its whole hidden block. All clear-only observations depend only on which blocks had odd parity and on which odd ports belong together. Baseline plus one-port tests recover the odd ports; two-port tests distinguish same versus different odd blocks. They cannot recover even-block grouping. With independent single-bit toggle access, comparing the two compositions of toggle(p) and clear(q) separates whether p and q share a block, even when it started with even parity.
6. **Relational reuse, hand.** If multiple concrete states share an observation class, every permitted relation must expose the same set of successor classes from every representative for its quotient edges to lift from every representative. The condition is necessary at one step and sufficient for any supplied finite path by induction, without global choice or deterministic actions. Merely joining all possible edges can invent paths: let a go to b0, b0 stay put, and b1 go to a; identify b0 and b1. The quotient has A to B to A, even though starting at a one cannot return in two steps.

The lamp example fixes the admitted tests; it does not make parity an assumption of the grouping theorem. The relational condition tracks which distinctions survive a different set of contexts.

## Receipt

Stock Lean 4.19.0, exit 0 chunk f4aace. ArcPrecision.lean SHA-256: 2db2e370c5e0f7dc76640ca140e78a05c5088d29902bd7e4ae61a6d007956ac3. The exported theorem uses propext and Quot.sound; no choice or sorry. Imported ArcReceiptSupply and the existing quarter arc sources. The five separate hand lanes were not kernel-checked in this pass.
