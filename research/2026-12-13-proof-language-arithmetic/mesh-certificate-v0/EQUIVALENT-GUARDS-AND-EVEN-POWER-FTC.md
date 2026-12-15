# Equivalent guards, mesh-free squares, and even-power FTC

Lean 4.19.0 replay exited 0. The previous direct sign-crossing algorithm is unchanged.

- Semantic transfer is now explicit. A certificate stores the actual expression the verifier tested, its accepted tree, and all-input exact evaluator equality to the target. The reciprocal and denominator margin carry to the target, not the tree's syntactic acceptance. For x²+1 on [0,2], the compact 256-leaf tree tests true on its own syntax and false on the original Horner syntax. The 131072-leaf Horner certificate separately tests true. The exact transported margin holds for the original raw row.
- The separate structural sum-of-squares checker validates c plus a finite list of squares, with positive c and accepted checks for the component programs. The outer reciprocal needs no interval mesh. The x²+1 example accepts a single leaf at scale 1. The original checker cannot accept any tree at that scale starting at zero, despite the sound semantic margin. This is a completeness limit of that verifier at a fixed budget, not a denial of safety. The structural checker rejects zero constant in the fixture.
- EvenTail checks every denominator with positive constant, arbitrary finite nonnegative even-power coefficients, and vanishing odd terms on any ordered interval, including those crossing zero. It carries the checked denominator into the ordinary FTC conclusion for the quotient slope, for every polynomial numerator. This is the stated rational-function class, not the full FTC. The 1+x⁴ fixture on [-2,2] was typechecked, not an executed mesh test. Without the even-power restriction the nonnegative-input premise cannot simply be dropped: 1+x vanishes at −1.

The named main certificates use at most propext and Quot.sound; reciprocal equality, the old-checker rejection and the negative-input boundary are axiom-free. No reported theorem uses sorryAx or Classical.choice.

- `FastPositiveQuadratic1950.lean` SHA-256 `ef4c239c4bd5bdd415a39af58e3d54d5bad6ae587b50ac11e4b808b923a65aba`
- `CompactQuadratic1950.lean` SHA-256 `9230f435fbdc447f1296e7d2947313f4069c39a06d5c84a00a8d484c5c9d27a2`
- `CompactQuadraticAlias1950.lean` SHA-256 `4c12490e8b28c9d21d294e31c6e4b1d427546c5d997b8855a1c71affe064c1af`
- `EquivalentGuard1955.lean` SHA-256 `b23e584fe1b9048f0015b5e457f6424874d5959021b309741bfb5bc449fd1b8a`
- `QuadraticBoundary1955.lean` SHA-256 `9c2ccd2597445f779871949945c90ce58dc5f0fa7ce0243d1095883a797fe8c5`
- `EvenTail1955.lean` SHA-256 `feb5d9422ecb35ec6b72054a918f4e711860a515f7d85a7f24a87a2567fc3845`
- `SquareListGuard1955.lean` SHA-256 `d09610f7f70bbfeb7339029bb82947414afedbafa8ecef3f045a2b984e4ac249`
