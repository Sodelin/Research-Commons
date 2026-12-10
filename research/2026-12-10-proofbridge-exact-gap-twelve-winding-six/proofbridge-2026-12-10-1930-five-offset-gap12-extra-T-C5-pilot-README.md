# Gap-12 extra-T five-crossing pilot: all one-up branches and two no-up branches

At gap a=12, winding six, excess seven, c_T=4,c_a=3 and C=5, this exact finite pilot excludes all four one-up templates, plus the two no-up templates (α,τ)=(0,3),(1,3). The sign and C=5 path/port reductions are those in the adjacent annular proofs. The no-up templates (0,1),(1,2) were already excluded symbolically at every gap by proofbridge-2026-12-10-1930-five-offset-annular-path-two-C5-prunes.md. Therefore the only remaining extra-T C=5 template at gap 12 is the no-up case (0,2).

The exact register and two-word key are as in proofbridge-2026-12-10-1930-five-offset-gap12-D-C6-pilot-README.md (SHA-256 b19847a50931dc02903eff587c43444342b649debfc1cb662f5ff6180ebc520c), using zero disk support in C=5. Three easy one-up templates (0,3),(1,2),(1,3) are each checked as one complete slice. The larger one-up template (0,2) has eight disjoint slices: first positive a; first positive T; first row (D,a) or (D,T); and four slices of first row (D,1), split by the first exceptional negative label a/T and occurrence band [1,5] or [6,11]. The first-row exhaustiveness and forced prefix proof are in the gap-12 D pilot, with no original negative D in this extra-T case. Both no-up cases stated in this note are whole slices.

Run `node --expose-gc --max-old-space-size=350 gap12-extra-T-C5-pilot.js`. Source SHA-256 05806cf14c63cc86dbddf4bebf839f5cd5a23832cb6555aae8cd946559516329. The thirteen accepted constituent runs had no witness and no cap; the maximum is 32,176,955 visits and 22,279,542 exact keys. No incomplete runs are used, and this is not a full Lean formalization.

## Exact remaining gap-12 scope

Combine the ordinary-gap-12 exclusions and C=6 pilot, the symbolic local-screen/six-record proof of all extra-a one-up branches for a≥12, and this extra-T pilot. Only five k=7 templates remain at gap 12, all C=5, all no-up:

    extra a: (α,τ)=(0,0),(0,1),(1,0),(1,1);
    extra T: (α,τ)=(0,2).

For these five, the local-block symbolic screen leaves at most respectively 400,1296,57,527,464 path/link/mark records, total 2744. The screen is permissive and does not jointly place component circles. The actual minimum N(12,6) is 85 or 86: the even lower excludes k≤6, and the prior winding-two-return construction gives k≤8. No exact choice between 85 and 86, and no eventual κ_6 value, is asserted here.
