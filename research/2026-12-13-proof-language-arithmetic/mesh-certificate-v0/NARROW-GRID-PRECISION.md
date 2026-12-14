# Producing a narrow tagged receipt

The finite uniform-grid step now constructs the bracket rather than taking it as an input. In the atomic integer grid, each successive pair of samples has a supplied common value band of width w. The constructor tags each cell at its left endpoint, checks every atom in that cell, and joins the cells. Lean derives the existing TaggedSplit receipt with exact error budget n·w for n cells.

On a normalized unit interval, n cells with ordinate stock S give joint clearance n·S. A local precision inequality at stock S gives the requested global TaggedSplit tail inequality: the positive cell count cancels across the normalized error. Plan is a data-bearing rule choosing a grid and local-value certificates at each precision; at_every_precision turns it into the receipt. The nonconstant identity sample provides a concrete rule for all requested accuracies: choose n=3(m+1)+1, ordinate stock n, band width one tick. No real completion or countable choice is used in building the plan.

The scope is atomic evaluation on the registered grid. Bounds at two adjacent samples do not say anything about unregistered points in between. To connect a generally continuous real input, use its actual oscillation modulus to certify all real or cofinally tested rational probes in each cell, and add an ordinate rounding allowance. To identify the final integral also link different grids to the same function, rather than treating unrelated sample families as approximations. These obligations are not discharged here.

Native Lean 4.19.0 6caaee842e94, exit zero. Grid reports no axioms; normalized, at_every_precision and identityPlan report propext, but not Quot.sound or Classical.choice. SHA-256 774f9e5063ae0e6caea95a577f878130f656ddcc146cc6c7299b4ff7f4efe895.
