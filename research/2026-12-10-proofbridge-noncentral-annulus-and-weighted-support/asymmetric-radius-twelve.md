# Radius 12 addendum to the asymmetric two-extra frontier

Under the same normalized \(\{0,1,3\}\) hypotheses, at \(R=12\) the exact largest multiplicity with two canceled pairs is \(m=13\), for either permitted extreme. Here \(F=\lfloor(2R-1)/3\rfloor=7\), so the published two-extra band realizes \(8\le m\le13\). The cap from the accompanying radius-extension proof gives \(m\le21\) at \(k=2\). All eight intervening multiplicities \(14\le m\le21\) were excluded.

The same monotone cut-pruned depth-first checker used for radii 8–11 is invoked as `node verify-asymmetric-radii.js 12`. The visit counter includes calls that immediately reject. The independently run typed-array driver checked the following complete census, with neither a witness nor a search-cap abort:

| \(m\) | Candidate canceled pairs | DFS visits |
|---:|---:|---:|
| 14 | 115 | 268,784,986 |
| 15 | 95 | 287,462,782 |
| 16 | 76 | 277,703,753 |
| 17 | 60 | 231,251,190 |
| 18 | 45 | 156,808,635 |
| 19 | 33 | 81,768,734 |
| 20 | 22 | 31,372,947 |
| 21 | 14 | 8,655,178 |
| Total | 460 | 1,343,808,205 |

The full menu was checked; every sub-menu is included. This certifies no \(k=2\) above \(m=13\) at radius 12 only, not absence at larger budgets or any statement for untested radii.
