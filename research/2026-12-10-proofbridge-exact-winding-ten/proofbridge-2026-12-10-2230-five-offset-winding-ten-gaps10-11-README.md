# Direct gaps ten and eleven: the winding-ten formula holds for every a≥10

The exact formula N(a,10)=10(a+1)+13 of proofbridge-2026-12-10-2230-five-offset-winding-ten-exact-README.md (SHA-256 7c1491158e4e3665d14c3922871b87ec352199de08a14a5d67d07bacc47a3fc5) extends to a=10 and a=11, hence to every integer a≥10. In particular N(10,10)=123 and N(11,10)=133. This is a direct small-gap supplement; no new conjecture about a≤9 or claim of full Lean formalization.

For the upper at a=10,11, take the primitive seed of cost D, the seven-winding neutral return with cost 7D+10, then the two-winding V₁Z return with cost 2D+3, and close at their shared frontier H. The neutral-return hand proof is proofbridge-2026-12-10-2145-five-offset-seven-winding-neutral-return-README.md (SHA-256 6e3135be196a75cd81a2d903650156ed6ed493c7f3224a7b7fa4535828541e99), and the last return is proofbridge-2026-12-10-1830-five-offset-two-winding-return-README.md (SHA-256 840f7f53939bd9bd315395b3e95e14f3a2172f7fb87ad3a36c59dad5f8c6008e). The construction is gap-specific only at these two seeds. The optional literal upper checker proofbridge-2026-12-10-2230-five-offset-winding-ten-upper.js (SHA-256 5f5cbb8a5051302eac12a8ecf4fc22c8ed86110543e5852150e297b7229a8f6a) takes arguments long-neutral-returns.js and winding-eight-exact-literal-upper.js, authenticates both pinned inputs, and checks sign counts, one cycle, and distinct row/column roles from literal arrows. Native exit0, 61 cases a=10,…,70 with 25,803 total selected rows in 0.238s. The hand compositions, not that sample, prove the upper.

For the lower, the quarter bound still gives k≥12. At k=12 C is one of 9,10,11,12, and the proof's type/topology hand reductions already hold at a=10 and 11. Rerun each exact terminal source directly with GAP=10 then GAP=11, using Node with `--expose-gc --max-old-space-size=390`:

| Branch | Source suffix under proofbridge-2026-12-10- | Extra flag | Terminal evidence at each gap |
|---|---|---|---|
| C9 | 2230-five-offset-winding-ten-C9-difference.js | none | 11,226 exact rejections; 9 permissive preliminary caps, no terminal cap |
| C10 | 2230-five-offset-winding-ten-C10-difference.js | none | 5 exact rejections; 7,034 complete unary checks, 8 complete terminal charts, no cap |
| C11 | 2215-five-offset-winding-ten-C11-marks.js | DISKS=0 | 195,866 exact rejections; 232 complete unary charts |
| C11 | same | DISKS=2 | zero necessary terminals |
| C12 | 2215-five-offset-winding-ten-C12-saturated.js | DISKS=1 | 5,475 exact rejections; 35 complete unary charts |

Use the source SHA pins in the exact and high-crossing notes. The two-disk dimension in C11 and one-disk dimension in C12 are the only extra native branches beyond C11 disk-free; the C12 three-disk tree and C10 all-ordinary cases are hand exclusions. The direct batch exited zero. Times for C9/C10/C11(0)/C11(2)/C12(1) were 14.297/22.245/9.429/2.813/41.589 seconds at a=10 and 13.940/21.181/9.371/2.804/41.465 seconds at a=11. The C10 source-equivalent replay uses the same non-verification branch as its frozen source with count assertions. Neither gap uses any insertion-phase assumption.
