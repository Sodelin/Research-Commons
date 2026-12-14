# Structural clock matching and the hidden equality transport

Transfers the synchronized-constructor idea from BinaryFamily.Agreement and the low-bit/rest reader from BinaryFamily.ClockTower. The first version stated only a structural match, but Lean's cases tactic generalized dependent inputs using Eq.ndrec. Printing the elaborated term exposed the transport. Explicit constructor equations removed this dependency.

The checked core takes two drain receipts and corresponding matching switch readings, then returns a structural match on the binary states. Its transitive declaration walk contains no Nat, Eq, Eq.rec, or Eq.ndrec. The optional adapter that turns a structural match into Lean equality still uses equality, and is outside the core dependency graph. Structural list recursion, Bool, Bin, Pos, Prop, constructor reduction and the stated input receipts remain. This is removal of a named transport primitive from the audited theorem, not removal of definitional conversion from Lean.

Reproducible: lake build under Lean 4.19.0 (32 build steps) then lake env lean audit/ClockShapePrimitives.lean. ClockShapeMatch source SHA-256 57ef4c524b32610e6748b4a74714e2c1548217e9da6d00ed27f6d2d8f9899ce9.
