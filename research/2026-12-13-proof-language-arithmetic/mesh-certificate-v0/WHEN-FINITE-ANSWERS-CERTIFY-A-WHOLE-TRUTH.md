# When finite answers certify a whole truth

A truth may depend only on the complete answer record yet not have any finite certificate. Local finite certification always implies invariance on equal answer fibers. Every such invariant truth has local finite certificates exactly when each complete realized answer record is isolated from all other records by some finite list of queries. Necessity asks for the certificate of that record's own fiber; sufficiency uses the isolation list for each positive state. No uniform list or program for finding the lists is assumed. Both directions of the exact criterion are axiom-free.

For infinite Boolean streams, “all entries are zero” is determined by complete coordinate observations but not certified by any finite observation list. Constructively pick a coordinate above the largest queried index and flip it. The explicit Lean regression of that obstruction uses propext and Quot.sound and no sorryAx or Classical.choice. This is a checked distinction between complete determination and finite evidence, not a computational decision theorem.

Lean 4.19.0 standalone and the 1,597-module active import umbrella compiled successfully (incremental replay).
```
29b63943602044f2ca566f3869bec5fd666fa6ad07d35c58da7167390b77abe3  FiniteFiberEvidence0635.lean
ce5bad554aad1dbf60defcc49cd6c07dfe993712ec23ff209ce7ae447bef07ae  FiniteFiberFlatIntegration0635.lean
```
