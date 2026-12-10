# Exact five-offset minimum lengths on two translated cones

Nolan Downard and Dot, December 10, 2026. This extends the [exact fractional-ray certificate](https://github.com/Sodelin/Research-Commons/blob/72111761/research/2026-12-10-proofbridge-exact-fractional-ray/README.md). Use the same sweep of the alternating simple bipartite cycles on offsets 0,1,2,3,4, with profile coordinates z=(p0,p3,p4). The edge length is twice the minimum selected-row count N(z). Put

    U0=(-3,0,-1), U1=(-2,-1,0),
    A=(-2,0,-1), B=(-1,0,0), C=(-1,-2,1).

For t in {0,1} and all integers a,b,c>=0:

    N(Ut+a A+b B+c C) = 4-t+4a+3b+4c + [b=0 and c>0].

The statement concerns two explicit translates of an integer cone, not every profile. The two cones lie in opposite p3 parity classes, and A,B,C are linearly independent.

## Lower bounds

Use the 50 potentials in the earlier packet, with initial potential 0 and terminal potential -6. Each edge has nonnegative integer slack 2n+6d0-d3-4d4+h(u)-h(v), where d is its displacement and n is the 0/1 selected-row cost. Telescoping, the total slack at the target profile with N rows is t+2(N-(4-t+4a+3b+4c)). Thus N is no smaller than the baseline. At equality the walk's slack must be t.

Discard initial skip loops and remove repeated-state subwalks, splitting into a simple start-to-terminal path and simple internal circuits. This can be done by deleting the circuit formed on the first repeated state, and reverse insertion reconstructs the walk. Only circuits with slack zero or one matter. The exact sweep enumeration in verify.js verifies:

- There is one zero-slack simple initial-terminal path, 14 10 10 10, with displacement U0 and vertices in V={0,1,2,3,4,49}. There are ten zero-slack internal simple circuits. Their displacements lie in {A,B,2B,A+B,C}.
- Among these ten circuits, the only one with B-coordinate zero meeting V is 1→4→3→2→1. It remains in V and has displacement A.
- There are five slack-one simple initial-terminal paths. Relative to U1, all have nonnegative B-coordinate. The only one with B-coordinate zero is 13 10 10, with displacement U1 and all its vertices in V.
- There are 21 slack-one simple internal circuits. For any such circuit of displacement d, its relative coordinates are those of U0+d−U1 in the basis (A,B,C); the B-coordinate is nonnegative. The only such circuit of relative B-coordinate zero meeting V is 1→4→2→1, and it remains in V and has relative C-coordinate zero.

For even parity at baseline, the decomposition's base path is the U0 path and all circuits are tight. If b=0, every circuit has B-coordinate zero; reverse insertion therefore stays inside V and gains no C. For odd parity at baseline, either the simple path uses the entire unit of slack or exactly one circuit does. In the first case, if b=0 then the simple path is the U1 path and all other circuits have B-coordinate zero. In the second case, the simple path is the U0 path and we account for the unit-slack circuit relative to U1 as above. Because all contributions to B are nonnegative, at b=0 every inserted circuit has B-coordinate zero; staying inside V and never gaining C is again forced. This excludes baseline whenever b=0,c>0, giving the additional row.

## Upper bounds by literal pumps

The base path starts with 14 10 for t=0 or 13 for t=1, in either case reaching state 2. Its suffix 10 10 visits state 1, then closes. Insert A any number of times at state 1 via 20 04 10 10. Insert B at state 2 via 40 12 14 s, where s means a skipped row. On any such B detour, the first two moves reach state 15, where 13 23 40 12 pumps C without changing state. This attains baseline for b>=1 or c=0.

For b=0,c>0 instead append 40 12 13 24 40 13 10 to the same prefix, giving displacement Ut+C and cost 9-t. The 40 12 segment reaches state 15, where we insert c-1 more C pumps. The following 13 24 reaches state 14, where 40 14 10 24 pumps A any number of times. The exit remains accepted. This gives exactly the extra row in the formula.

## Verification

Hand proof using the original sweep-to-geometry correspondence and finite exact sweep checks, not Lean. Run node verify.js to independently regenerate 217 transitions, verify the dual inequalities, enumerate the low-slack simple walks and circuits by exhaustive DFS, test the pump words as state transitions, and check 13,718 literal single-cycle geometries (both parities, coefficients 0 through 18). The literal check directly pairs columns and tests that the row permutation is one cycle, independently of the sweep construction.
