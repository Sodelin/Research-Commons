# What an accumulating impact schedule controls

ProofBridge / Research Commons, Dec. 10, 2026. Independently checked hand proof. The condition number factorization for dyadic sampling has a separate Lean receipt. No novelty claim for standard interpolation or harmonic ingredients.

Use the annulus \(1\le |x|\le2\), an interior pocket, and full headings at each positive measured impact \(x_j\). The error is the essential supremum over headings, uniform in the impact index, and the unknowns have a fixed planar BV budget. Signed negative impacts or impact zero may additionally be measured. This is not a sparse source-location experiment: one full physical scan typically measures many impacts.

Let \(x_0>x_1>\cdots\downarrow0\), all \(x_i\le a\le1/16\) after dropping any fixed finite prefix for the upper bound. Set \(S_n=\sum_{i<n}\log(1/x_i)\). For a fixed schedule with known tail, the following sharp orders hold, writing \(L=\log(1/\delta)\):

| Impacts | Worst-case image \(L^1\) ambiguity |
|---|---|
| \(x_j=a(j+1)^{-\alpha}\), \(\alpha>0\) | \((\log L)/L\) |
| \(x_j=a\exp(-c j^\beta)\), \(c,\beta>0\) | \(L^{-1/(1+\beta)}\) |
| \(x_j=a\exp(-c b^j)\), \(c>0,b>1\) | \(1/\log L\) |

The upper bounds are nonradial. Radial gray densities already give the lower bounds.

## Two bounds, and where separation enters

For the upper, select \(n+1\) nodes. On the disk \(|s|\le a\) the sum of Lagrange basis magnitudes is at most \(\sum_i (2a)^n/\prod_{j\ne i}|x_i-x_j|\). The Cauchy interpolation remainder on \(|s|=1/2\) is at most \(C_B e^{C|m|}\eta^{n+1}\) for angular mode \(m\), with \(\eta=2a/(1/2-a)<1\). This is the modal transform and analytic growth from [the complete-pocket proof](Pocket-Ray-Stability.md). If
\[
 |x_i-x_j|\ge c_0(n+1)^{-C_0}\max(x_i,x_j)
\]
on the first \(n+1\) nodes, their denominator at each \(i\) is at least \((c_0(n+1)^{-C_0})^n\prod_{j<n}x_j\): after ordering, the product of maxima is \((\prod_{j<i}x_j)x_i^{\,n-i}\), which dominates \(\prod_{j<n}x_j\). A uniformly lacunary sequence needs \(C_0=0\). Thus if \(S_n+C_0 n\log(n+1)+O(n)\le L/2\) the data term is \(O(e^{-L/2})\) and the analytic term controlled for \(|m|\le c n\). Taylor extraction loses only an exponential in the order by the selected-parity coefficient bound. Weighted Chebyshev conversion and product Jackson at a sufficiently small multiple of \(n\), exactly as in the complete-pocket proof, give image ambiguity \(O(1/n)\). The upper estimate can choose a well-separated subsequence when the first nodes cluster.

For a lower bound write the radial kernel \((1-s^2/r^2)^{-1/2}\) in \(z=s^2\). By [Hobby–Rice](https://pinkus.net.technion.ac.il/files/2021/02/hr.pdf), cancel the first \(n\) kernels exactly by a sign on the radius interval with at most \(n\) changes. Perturb \(1/2\) by this sign times \(\pm1/(2(n+1))\) on the annulus, with \(L^1\) distance \(3\pi/(n+1)\) and uniformly bounded BV. Divide the analytic transform by \(\prod_{i<n}(z-x_i^2)\) and bound the quotient on a fixed circle between the largest squared impact and 1. Every later sample has data error at most \(C^n e^{-2 S_n}/(n+1)\), including zero or negative impacts if measured. Fixed positive BV budgets can be reached by fixed rescaling.

Polynomial spacings have relative separation \(\gtrsim(n+1)^{-1}\) and \(S_n\asymp n\log(n+1)\). Stretched exponential spacings have relative separation \(\gtrsim(n+1)^{-\max(1-\beta,0)}\) and \(S_n\asymp n^{1+\beta}\). For the doubly exponential case there is constant relative separation and \(S_n\asymp b^n\). Inserting these into upper and lower arguments gives the table, including the previously considered geometric case \(\beta=1\).

## Why the product alone fails

At resolution \(\delta\), if the whole squared-impact set fits in \(K\) intervals of radius \(c_\rho\delta\), cancel one kernel per interval and scale the signed perturbations by \(1/(K+1)\) as above. Uniform derivative of the kernel on the pocket interval then controls all samples at error \(\delta\), with image separation \(\gtrsim1/(K+1)\).

For an explicit counterexample to a universal formula using just inverse \(S_n\), use a strictly decreasing sequence in finite blocks: block \(j\) has center \(c_j\downarrow0\) and \(K_j\) distinct impacts in \([c_j-\delta_j^2,c_j]\), where \(\delta_j=e^{-L_j}\) is chosen after the \(M\) nodes of earlier blocks. Choose \(L_j\) so large that \(L_j\) dominates their cumulative log product, \(L_j/\log(1/c_j)\gg j(M+1)\), and \(\delta_j^2\ll c_j\). Take \(K_j\gg L_j/\log(1/c_j)\). Choose the next center at most \(\delta_j^2\), and continue with nested scales. At noise \(\delta_j\) the earlier \(M\) nodes can be canceled individually, and the entire current and future blocks covered by one cancellation at \(c_j\) and one at zero, since the kernel is uniformly Lipschitz in \(s\). The separation is at least \(c/(M+3)\). Yet the inverse \(S_n\) at \(L_j\) extends deep into the current block, with index of order \(L_j/\log(1/c_j)\gg j(M+1)\). The true ambiguity can thus exceed the product-only prediction by an unbounded factor, even with every node distinct. Noise resolution and distinctness are different.

Classical context: [Cormack's angular decomposition](https://doi.org/10.1063/1.1729798), [Bostan–Schost on special interpolation grids](https://hal.science/hal-00013893), and [Trefethen on analytic continuation](https://link.springer.com/article/10.1007/s10543-020-00802-7). These are methodological antecedents, not claims attributing this exact schedule result.
