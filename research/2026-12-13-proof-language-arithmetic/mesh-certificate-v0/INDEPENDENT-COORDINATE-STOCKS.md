# Independently scaled rational grids

Two partitions may specify their abscissae with different positive integer stocks, d and e. The hypothesis that they cover the same physical interval is exactly the two endpoint cross equalities. No shared interior boundaries or common original coordinate scale is required.

CoordinateStocks.lift scales the first grid's node numerators by e, and liftOther scales the other's by d, constructing grids over the same cleared endpoints. NativeCovers allows each half-open cell's window to be certified in the original grid's arithmetic using cross comparison with any positive-denominator sample. Lean transfers those coverage assumptions to the common scale d·e. The two original weighted scores scale by exactly e and d, respectively. The resulting comparison uses those original scores, their independently chosen ordinate stocks, and the cleared common interval width. For positive stocks its physical reading is that the integral-score difference is bounded by the interval length times the sum of the two window radii.

The comparison is conditional on the same covered interval and one approximating family behind the cell windows. The common clearance is constructed algebraically, not given as an additional starting hypothesis. This is a genuine rational-grid bridge, not proof that every real interval admits these certified windows, nor identification of the resulting real FTC.

Native Lean 4.19.0 (6caaee842e94), exit zero. CoordinateStocks.lean SHA-256 19f5e219c648112314d699820e9902d792fe2b0ab4a765d795322d2defb07790. scale_score prints propext only, independent prints propext and Quot.sound, with no Classical.choice.
