# Intrinsic derivative order of named roots

For every nonzero rational polynomial and every completed named root in an ordered rational interval, the exponent from its checked squarefree factor layer equals its first nonvanishing formal derivative order in the original polynomial. All earlier derivatives vanish at that same name, and the derivative at the assigned order does not. Thus the label is independent of the checked basis and of the chosen equivalent completed name, not just a convention of the factor roster.

The key symbolic step differentiates a selected factor power and proves its new cofactor remains coprime to the selected squarefree factor. This step iterates through the claimed order; a separate derivative-strip theorem establishes that the actual gcd-with-derivative row vanishes at a name exactly when both the original and its formal derivative vanish there. Root semantics respect agreement of completed names by the polynomial's rational modulus.

The executable catalog lists an interval and a multiplicity label for every root class. Each interval isolates a root of its own labeled factor; intervals from different factors can geometrically overlap, but no two entries name the same root class. Coverage and the weighted count are proved; the catalog does not claim the displayed intervals are mutually disjoint. For (x−1)²(x+1)³, integer replay checks orders two and three directly at +1 and −1, with first surviving derivatives 16 and 24. This pass characterizes multiplicity by formal derivative order, not by maximal divisibility in an independently constructed completed field.

- [RootNameCongruence2320](RootNameCongruence2320.lean)
- [LabeledRootCatalog2320](LabeledRootCatalog2320.lean)
- [NamedDerivativeStrip2320](NamedDerivativeStrip2320.lean)
- [NamedDerivativeOrder2320](NamedDerivativeOrder2320.lean)
- [IntrinsicRootOrder2320](IntrinsicRootOrder2320.lean)
- [RationalMultiplicityAudit2320](RationalMultiplicityAudit2320.lean)

Lean 4.19.0 independently replayed all six files with exit 0. Principal theorems use propext and Quot.sound, without Classical.choice, sorryAx or a native-decision axiom.
