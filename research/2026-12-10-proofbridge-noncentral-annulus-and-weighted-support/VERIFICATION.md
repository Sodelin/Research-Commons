# What was checked

- **Hand and independently audited:** the strict six-vertex chart and boundaries at projected ties; support sign detection; full-profile equality by affine order-three symmetry and by the fan moment telescope; annular embedding, winding, and its specified fourth-shift crossing count; the frontier-to-cycle correspondence; and the Laplace cofactor support bounds. Further weighted 7:7 reductions distinguish literal occupied lines from virtual groups obtained by refinement.
- **Exact finite programs:** Python/SymPy expands only polynomial moment identities. Node verifies integer segment intersections and witnesses, completes the bounded offset searches, regenerates all reachable sparse-frontier edges and checks their integer potentials, and checks exact Gardner grid strata and pair masks. Search cutoffs for the complete named radii are proved, not fitted. The bounded radius exclusions do not transfer to untested radii.
- **Lean kernel:** Lean 4.19.0 checks the integer fan difference, edge weight identity, and all-degree six-edge coefficient cancellation. See [the exact tool receipt](LEAN.txt). No `sorryAx`; the algebra uses Lean's standard `propext` and `Quot.sound`. No claim to have formalized profiles, convex polygons, annular topology, or the finite enumerations in Lean.

## Commands

Run from this directory. All examples use no network.

```sh
sha256sum -c SHA256SUMS
lean NoncentralTelescoping.lean
python3 verify-degree-five.py
python3 verify-exact-switch.py
node verify-three-offset-annulus.js
node verify-asymmetric-third-extra.js
node verify-asymmetric-radii.js 8 9 10 11 12
node verify-four-extreme-five.js
node verify-gardner-seven-seven-boundary.js
```

The radius-12 exhaustive pass is the longest call. The verification transcript records all five exact radii, not an early stopped prefix. SymPy is needed for the two Python checks.
