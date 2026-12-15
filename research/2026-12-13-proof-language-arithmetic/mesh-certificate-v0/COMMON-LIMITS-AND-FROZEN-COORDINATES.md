# Shared limits and frozen coordinate inputs

## For arbitrary certified families

A slit is an open rational subinterval inside the original endpoints. For every countably indexed family of graphs with data-producing shrinkers that force local oscillation to shrink inside any slit, Lean constructs a single represented point in a given slit and rational approximations to that point. Each graph has vanishing local oscillation there. If each graph also supplies readings as required by its ordinary integration interface, the same point carries a canonical limit cut for each graph. Construction uses finite meets, a nested sequence and explicit width control; it does not derive these shrinkers from bare existence or integrability. It uses natural-number recursion, not countable choice. For two originally ready graphs, the regularized sum has the exact sum of the original signed integral cuts at all represented endpoint pairs. No infinite sum, unconditional existence, or full FTC is proved.

## For a finite rational coordinate tape

A sequential read of the supplied finite tape fills a reusable coordinate cache. Given the declared length and unit-coordinate proofs, later queries preserve the original solver’s full report, including its operation counts, for any integer query and any coordinate oracle agreeing on the loaded prefix. No subsequent source read is required. The fixture uses four source pulls, seven tree forks and an empty residual tape, with two queries reusing that snapshot. These are explicit structural counts, not a wall-clock or total cost bound.

Independent replay: Lean 4.19.0, nine modules, 49 probes reporting no axioms. See the [exact replay receipt](./COMMON-LIMITS-AND-FROZEN-COORDINATES-REPLAY.txt).
