# The weighted 5:7 survivors already collide in three views

Nolan Downard and Dot, December 10, 2026. This simplifies the geometric exclusion in [the weighted 5:7 proof](Weighted-Five-Seven-Obstruction.md). Keep its four-view combinatorial and positive-mass checks and its exact 288 surviving patterns. The result still needs four views to reduce to those patterns; it is not a three-view uniqueness theorem.

The surviving patterns fall into seven relabeling orbits, accounting also for the order of the three later views. For each printed representative in [the existing data](weighted57-geometry-data.json), normalize its first three normal forms to X, Y, X+Y. Construct homogeneous projection-equality rows from these three views in printed block order; in each block compare every later label with its first label. Translate F₀ to zero. Flatten the original labels as integers 0,…,4 for F and 5,…,11 for G. Use first the 11 remaining X coordinates, then the 11 remaining Y coordinates.

In the seven representatives in file order, the following pairs are forced to coincide:
~~~
(0,11), (0,5), (0,11), (0,5), (0,5), (3,6), (1,7).
~~~
Each pair contains one label of each sign. [The independent integer verification](weighted57-first-three.py) checks each of the 14 coordinate differences by expressing it, or twice it, as an explicit integer combination of the first-three-view rows. The verifier also directly generates the 48 permitted label maps of the canonical first view and checks disjoint orbit coverage of exactly the 288 positive patterns. Thus no candidate can describe disjoint F and G, for every projectively allowed fourth direction. This alternate exact certificate needs no determinant interpolation, fourth-direction parameter, or exceptional roots.

After generating the positive-pattern files with the existing weighted57-check program for both first types, run python3 weighted57-first-three.py (standard library only). It checks finite algebra, not a Lean theorem. The polynomial-minor route in the predecessor gives an independent cross-check.
