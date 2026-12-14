# Symmetry in switches and unsigned ports

The two-switch clock realizes a quarter-turn. Swapping its two switches is a mirror: mirror–turn–mirror equals the reverse turn. The eight normal moves (four phases, each with or without a mirror) are distinguished by observing two adjacent inputs; any single input admits a collision. This is exact under the chosen corner-output observation rule, not a minimum for arbitrary encodings of symmetry groups.

Represent a point alternatively by two ordered pairs of arbitrary tokens. Quarter-turn swaps axes and reverses one pair; two quarter-turns reverse both pairs. The same two-switch corner actions transport to this presentation. Blank and marked tokens need not be numbers, but they must differ if the transport is to preserve distinctions. The unsigned implementation does not use negation, imaginary numbers, or arithmetic inputs.

The separate integer adapter reads a port pair as a difference. It verifies that turning is multiplication by the Gaussian-integer pair (0,1), whose square is (−1,0), and that these pair products compose as actions. This explains the quarter-turn rule for i but does not construct a full real or complex field from symmetry alone. Arithmetic on coordinate magnitudes, and for the complex field the relevant field structure, remains additional.

Lean 4.19.0 joint build exit 0, 31 steps. SHA-256 8c5a9ecbe79366ee9b955bd382ba18da09fd32f0853c066f00bb6ad1cb05a89d. Switch identities and the two-probe bound have no named axioms; integer transport/product laws use at most propext and Quot.sound.
