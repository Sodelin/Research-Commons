# Sharp spike mesh rates, same-effort witness search, and one-flip queries

**Calculus.** [SpikeWorst](SpikeWorst.lean) constructs legal rational tags with actual sum strictly exceeding 1/(4M) on a uniform mesh exactly 1/(2M²), and also with one extra cell so the mesh is strictly smaller. Every such fine mesh has sum at most 3/M. This proves the square-root order along that mesh scale for the worst legal tags, not for every tag choice and not a derivative statement. The lower proof routes one ticket for each ordered numerator-denominator label and pays duplicate fractions with their actual reciprocal least denominator. Independently, [SpikeInventory](SpikeInventory.lean) constructs at least M²/8 distinct reduced interior rational points with denominators at most M for M≥4.

**Turns.** [TurnStream](TurnStream.lean) turns the full rational incoming cover into a four-entry witness at the same effort and precision without checking every quadruple. After the predecessor-based cycle anchor it needs at most n+1 updates; a fixed set of chord tests handles each arriving edge. Predecessor lookup may scan the table, so this is not a claim of linear running time.

**Arithmetic.** [PowerMedian](PowerMedian.lean) proves an adaptive one-flip strategy for all radix-power threshold channels within two queries of the sphere lower bound; the strategy may repeat physical queries. An integral sweep controls the weight of both branches. No exact general noisy optimum is claimed.

[Independent Lean 4.19 replay](SHARP-SPIKE-MESH-AND-SAME-EFFORT-SEARCH-RECEIPT.txt): 63 named probes, none reporting axioms.
