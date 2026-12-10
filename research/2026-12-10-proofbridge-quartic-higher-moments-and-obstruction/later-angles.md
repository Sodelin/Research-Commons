# Positive angle ranges for raw moments of order twelve and fourteen

For the same smooth quartic target and the four exact Gardner profiles, the following further single-scalar repairs are verified. Normalize a new normal by quarter-turn and scalar to \(L=x+s y,\ |s|\le1\), excluding the directions that equal an old one (within this chart \(s=0,1/2\)).

| Moment order | Proven sufficient normalized slope ranges | Exact box certificate |
|---|---|---|
| 12 | \([-1,-7/10]\) and \([-3/10,1]\) | 23 nodes/depth 5 and 27 nodes/depth 6 |
| 14 | \([1/5,3/5]\) | 7 nodes/depth 2 |

On every listed slope interval exact matching of that additional raw moment excludes all measurable alternatives. These are sufficient intervals, not bounds on the full uniqueness region. In particular no twelfth-order polynomial score of total degree at most twelve exists at slope \(-1/2\), by the separate exact two-point sign obstruction; this does not decide measurable uniqueness there. All odd moments fail on every new normal because the known target and old-profile disk competitor are both centrally symmetric.

The proof uses exactly the homogeneous recurrence and differential kernel identity from [eighth and tenth construction](eight-ten.md). Restrict the exact rational Bernstein box in the slope coordinate \(s\) while retaining the full spatial box \([-21/5,21/5]^2\); every Bernstein leaf has strictly positive coefficients. Apply the resulting positive multiplier to the true sign score. The code in [check-later-angles.js](check-later-angles.js) is standalone and was run in hosted V8; it checks invertibility of all homogeneous matrices required through degree ten and all the listed positivity receipts. No numerical optimizer is used for the affirmative intervals, no higher-order bound for all fifth directions is asserted, and there is no Lean or universal Gardner closure.
