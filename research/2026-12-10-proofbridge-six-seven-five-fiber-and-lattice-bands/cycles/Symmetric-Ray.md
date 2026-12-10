# An exact lattice midpoint ray of higher cost

In the full consecutive menu {0,1,2,3,4}, the midpoint triple {1,2,3} has lattice radius R=2. For its full signed profile (0,m,-2m,m,0), the exact selected-row minimum is

    N = 4m-2, m>=1.

This is not the earlier even-offset midpoint ray on {0,2,4}, which has off-lattice bridges in the consecutive menu. Here all offsets are on the normalized midpoint lattice. The connected overhead is 2m-2, compared to the disconnected sign-count optimum 2m.

In sweep coordinates (p0,p3,p4), the profile is (0,m,0). Use the known polar vertex q=(-3,4,5) and terminal intercept -2. The independent replay regenerates all 217 sweep transitions and checks the integer potential inequalities for weight n+3p0-4p3-5p4 with initial height zero and terminal height -2. Thus every realization needs n>=4m-2. The seed 32 12 has two selected rows and visits state 8 after 32. At state 8 the tight return 42 02 14 s 30 adds (0,1,0) and costs four selected rows, with s a skip. Insert m-1 copies before the seed's departure from state 8. The return preserves the same sweep endpoint connections, giving equality for every m. Run node symmetric.js for all local checks and 128 direct literal cycles. The arbitrary repetition is a hand proof, not a Lean claim.
