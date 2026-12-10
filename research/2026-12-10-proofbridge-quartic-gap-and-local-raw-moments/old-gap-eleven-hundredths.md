# Old-only adaptive exact peeling excludes discrepancy gap at least 11/100
20:30 lane. This strengthens all earlier old gap exclusions. There is an explicit old-exact impostor at gap at least 1/10, while every nontrivial measurable old-exact competitor has essential gap strictly less than 11/100. No conclusion below that upper threshold or about unrestricted raw18. The earlier conditional raw18 at gap .172 is vacuous by this old-only result.

Use the exact geometric and marginal proof in `old-gap-projection-peeling.md`. A discrepancy of declared Euclidean gap 11/100 has its entire smaller-radius probe neighborhood on its own side of the true oval and avoiding every open frozen region. Use the 45 exact rational probes there, with all nonzero lengths now 109/1000. The two rational arm boxes and their simultaneous negatives cover all possible sites, and the same exact plus/minus interval classification and old projection peeling apply. Starting at spatial depth 16, the consecutive signed outer box counts are
```
5004/6404
3148/1496
1228/1276
1028/488
460/456
448/188
188/180
188/104
124/104
124/52
64/52
64/44
44/44
44/40
```
The depth-16 peeling by itself stalls here and is not a certificate. Bisect each remaining physical box in both spatial coordinates, preserve its inherited sign, reapply the same geometric probe tests to each child, and repeat identical old projection peeling. We now get
```
148/132   (refined geometry output)
 92/12
  0/0
```
Every child lies in its original box; all candidate support inherited in a parent remains covered unless an individually exact probe or an exact projection deletion excludes it. The proof requires only absolute continuity of measurable pushforwards to discard interval endpoint-only overlaps, as above. The standalone exact certificate `old-gap-eleven-hundredths-replay.js` regenerates all polygon guards and these traces, total 15312 attempted spatial boxes. Numerical pretests only route to exact rational checks and never authorize removal. No statistical or grid-density inference is involved. Not Lean-compiled.
