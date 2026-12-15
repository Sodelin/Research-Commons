# Quotient Rule on represented intervals

December 15, 2026, 06:20 UTC. Independent replay in Lean 4.19.0.

- [QuotientRuleProgram](QuotientRuleProgram.lean) compiles the diagonal divided reading into the conventional coefficient-based quotient-rule program, for arbitrary rational polynomial degrees. A single accepted denominator tree provides its guards. Lean checks rational reverse recovery on the exact quotient-rule graph, and the existing ordinary integration construction now applies to that graph on **every represented subinterval** of the certified rational window. It supplies strict interior derivative recovery for the accumulation and arbitrary prescribed rational bracket precision for the whole-window integral. The equal-cut comparison between completed real-subinterval readings and the difference of the completed quotient values is a separate obligation, not asserted here.
- [NamedJointQuotient](NamedJointQuotient.lean) independently clips the two names using all accurate in-window rational representatives, including endpoints. No snap selection or eventual membership of the original approximants is required for centered names; direct names agree when eventually in the window.
- [CleanQuotientNamedCut](CleanQuotientNamedCut.lean) and [CleanJointQuotientCut](CleanJointQuotientCut.lean) realize value and divided slope as actual cuts invariant under renaming, using the clean cut constructor and no extra Lean axioms.
- [PowerPanelExport](PowerPanelExport.lean) produces the canonical reduced cache prefix. Accepted audit payloads consist of that exact prefix and arbitrary unused trailing layers. On a first failure, its minimal layer count is the failure index plus one in this encoding; this is not a universal byte-size lower bound.

- [SpikeLadderBuffer](SpikeLadderBuffer.lean) is executable using only an upper enclosure of mass and a lower enclosure of the threshold. It certifies exact skip when separated; otherwise the loss from keeping is bounded by twice the combined enclosure errors, with an exact loss identity when keep is wrong.

[Replay log](quotient-rule-on-represented-intervals.log). Guard, window membership and class restrictions are mathematical hypotheses, not Lean axioms.
