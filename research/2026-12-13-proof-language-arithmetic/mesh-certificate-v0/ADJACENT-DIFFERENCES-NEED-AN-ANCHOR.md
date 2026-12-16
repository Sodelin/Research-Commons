# Adjacent differences need an anchor

For eventually zero integer traces, the complete adjacent difference stream determines the entire trace. Equal differences leave a single constant offset; an index past both zero tails fixes that offset. If a zero anchor is supplied explicitly, a finite sum of differences reconstructs the initial value.

But for every finite menu of queried difference indices and every integer offset, there is an alternative eventually zero trace fitting exactly those observations while shifting the initial value by that offset. Shift the entire prefix through all queried endpoints, then restore the original trace. Thus a termination promise without a supplied anchor is structurally different from a finite observation certificate. The statement here concerns eventually zero integer traces. It does not verify the hand result for general real null sequences with a non-effective convergence modulus.

Lean 4.19.0 verified standalone and on the flattened active import umbrella (1,603 modules, incremental). The three audited declarations depend on propext and Quot.sound, not Classical.choice or sorryAx.
```
2b9eb6f17256eaa802e5497e29b72375c072f93b8a3b349c76bf3b77b26038ce  AnchoredDifferences0656.lean
14af2c577dbc0acdf03dbd646def26469831fe1316dbf3a4dad89d23670533d0  AnchoredDifferenceFlatIntegration0656.lean
```
