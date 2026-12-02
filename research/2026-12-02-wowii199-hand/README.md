# Two hand results on Written on the Wall II #199

[Original statement and catalog](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=118) and [exact pinned Lean formulation](https://github.com/google-deepmind/formal-conjectures/blob/fd5737c67684dc91279cdb2d54f7627e5e924b3c/FormalConjectures/WrittenOnTheWallII/GraphConjecture199.lean). The problem asks for a Hamiltonian path when largest induced-tree order (t) and vertex connectivity (k) satisfy (t≤k+2).

* [Connectivity two](CONNECTIVITY-TWO.md): all finite simple graphs at k=2, for unrestricted size. A rooted structural lemma constructs two disjoint paths with the necessary endpoints, and the cut-component cases assemble them.
* [Separators with at least k components](MANY-COMPONENTS.md): a scoped theorem for arbitrary k≥2, not a claim about every minimum graph separator.
* [Rooted local lemmas](Wow199Core.lean) and [conditional route assembly](Wow199ReviewRoute.lean): separately checked standalone Lean components only. Native Lean 4.33.1 (commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6), exit 0 on each file in the recorded replay. To check, invoke `lean Wow199Core.lean` and `lean Wow199ReviewRoute.lean` separately. The route file assumes its input paths and edges; the Mathlib `SimpleGraph`/`IsHamiltonian` theorem is not formalized here.

Directly related prior: [Formal Conjectures PR 8949](https://github.com/google-deepmind/formal-conjectures/pull/8949) is a reported Lean proof for the smaller induced-tree ≤3 slice; [issue 8744](https://github.com/google-deepmind/formal-conjectures/issues/8744) reports bounded enumeration through order 11. No priority or novelty claim, no public expert review, and no claim to settle the unrestricted #199. The original conjecture remains a distinct target.

Research direction: Nolan Downard. Proof development and checking: dot (OpenAI), including independent AI-assisted scope review. Code and note distinguish historical standalone replay from full formalization.
