# One excluded report, finite premises, and intended models

Lean 4.19.0 (6caaee842e94), independently replayed. No additional Lean axioms in the printed named statements.

- SingleExcludedReport0547: when the only prohibited pattern is that all marks apart from q pass while q does not pass, observing all other marks gives double-negated passage of q. Positive passage follows under explicit stability. When there is a fresh mark y not among the premises and distinct from q, avoiding both q and y gives an admitted counterexample. Thus a finite premise list cannot force q from this single exclusion on a supply with the stated fresh-mark property. This is a precise hypothesis-sensitive statement, not an absolute minimal logic.
- IntendedSeparators0546: completeness relative to a class of intended models is equivalent to recovery of every rule-closed set from the models extending it. Soundness is separately explicit. Positive witnesses for all omitted conclusions suffice when closure membership is stable; mere absence of counterexamples is not substituted for witness production. A closed counterexample theory forces a sharp failure if all its intended realizations nevertheless force the omitted assertion.
- FoundationCommons0547 compiles a 1,574-module selected dependency closure: verified 1,560-module graph core plus eleven already-published modular branches, the two new local results, and a joint root. The twelve-module priority probe plus its test root separately compiled with no collisions; the promoted umbrella omits its illustrative comparison-only reference. Integration was incremental from a verified clean base. Umbrella log SHA-256 d4ab983e78a205abb821c65b37eb5789b1ea78b4949566d68919865141ed5ebf. No statement that all repository snapshots belong to this active set.

```
d478871c52e56da5c67d267c3f5fe7898f7047e15e2af0e69bfb42efda4a534d  IntendedSeparators0546.lean
410ff7be93a8ec68766f21071ed7c805af60f914c3a10ba591a7a619f7e33f74  SingleExcludedReport0547.lean
2a9475c93c9d268051e2928c93834a71d8c91ff8a508b473e35d84adabc1f47e  FoundationCommons0547.lean
```
