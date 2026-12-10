# Exact consecutive-five adjacent ray, including its single finite defect

Let N(m) be the minimum row count of a simple connected alternating cycle with allowed integer offsets {0,1,2,3,4} and full signed profile (2m,−3m,0,m,0), for integer m≥1. Then

    N(m)=ceil((11m−6)/2) + 1_{m=2}.

Thus N(1)=3, N(2)=9, N(3)=14, N(4)=19. The least eventual drift step is two with row gain eleven, and the earliest onset of a constant drift (over any eventual step) is m=3. A separate full-menu periodicity theorem does not by itself determine this exact ray defect.

## Integer lower bound and the sole defect

Sweep rows in increasing order, using five live column slots for offsets 0 through 4. A slot stores its two sign-role bits; slots with precisely one occupied role are paired by the partial paths' endpoints. The next used row selects two different offsets with free respective sign roles, joining or extending paths. Closing a path is admissible only when it is the sole component, giving the terminal state; otherwise no closure is permitted. A sweep shift cannot discard a live slot. This graph accepts exactly the simple connected alternating cycles, up to row translation. The standalone replay regenerates all 50 reachable states and 217 arcs, including skips.

Give each selected row weight q_plus−q_minus−2 with q=(0,0,6,11,14), and a skip weight zero. The replay checks an exact integer feasible state potential with h(initial)=0 and h(terminal)=6. Thus 11m−2N≤6, or N≥ceil((11m−6)/2).

For m=2, eight rows would be the affine bound. By the established paired-crossing annular lower bound, this profile requires at least one canceling pair each at offsets 2 and 4. At eight rows there are exactly two canceled pairs total, fixing the plus histogram (4,0,1,2,1) and minus histogram (0,6,1,0,1). Exact memoized sweep reachability on (frontier, remaining plus and minus counts) rejects this histogram, with 119 visits and 84 memo keys. There is no numerical tolerance, pruning by slopes, or incomplete search.

## Literal witnesses and repetition

In a word XY denotes a positive offset X and negative offset Y at the current row, and s is a skipped row. Seed words are

    m=1: 31 01 01
    m=2: 31 01 02 30 04 21 41 s 01 01
    m=4: 41 01 04 21 31 32 04 21 31 32 04 21 41 42 04 01 41 s 01 01

After the first row of the m=1 or m=4 seed, respectively, the open sweep states are 7 or 10. Into those slots insert arbitrary copies of the respective return words

    from state 7 : 01 02 40 01 04 21 31 32 04 21 41 s
    from state 10: 01 04 21 31 32 04 21 41 s 01 02 40.

Both return to the same state, have 11 selected rows and signed gain (4,−6,0,2,0). Therefore the affine lower bound is attained by every odd m≥1 and every even m≥4. The separate m=2 seed has nine rows. The replay checks both exact return states and complete literal row and column injectivity, matching column sets, full signed counts and one connected cycle for 25 examples. Arbitrary repetitions follow from the return states.

The limiting slope is 11/2. An eventual constant drift in step P must therefore be 11P/2 (iterate the recurrence and divide by total winding), so P is even. Step two works from m=3, while any even step begun at m=2 misses the constant drift by one because exactly that initial argument is defective, proving the onset assertion.

## Replay boundary

Run node a2-verify.js. Native Node v24.22.3 exited zero and reproduced the 50-state / 217-arc exact potential, the 119-visit impossible histogram, and all 25 literal witnesses. No external packages or solver are needed. This is an exact finite integer certificate with a pumping argument, not a claim of Lean verification.
