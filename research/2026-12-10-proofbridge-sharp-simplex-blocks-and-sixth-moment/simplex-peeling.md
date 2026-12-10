# Weighted block peeling from approximate pyramids

Let the calibrated coordinate diameter be bounded, every coordinate be at least \\( -O(\epsilon) \\), and let each coordinate have a genuine inscribed pyramid with base at \\(O(\epsilon)\\), apex at \\(1+O(\epsilon)\\), and Hausdorff error \\(O(\epsilon)\\). The measured centroid is \\(1/(d+1)+O(\delta)\\) in each coordinate, with \\(\delta\le\epsilon\\). Work in calibrated coordinates; this lemma does not require a volume floor. These hypotheses are verified in [the global proof](simplex-global.md).

## 1. Approximate pyramids have block apices

For each \(x\in Q\) and coordinate \(i\), write
\[
x=\lambda p_i+(1-\lambda)q+O(\epsilon),\qquad
q\in F_i,\quad 0\le\lambda\le1,\quad \lambda=x_i+O(\epsilon).
\]
In particular \(\|x-p_i\|\le C(1-x_i+\epsilon)\). Apply the decomposition with pyramid \(j\) to \(p_i\). Its \(i\)-coordinate gives
\(\lambda(1-(p_j)_i)\le C\epsilon\), where \(\lambda=(p_i)_j+O(\epsilon)\). If \((p_i)_j\ge1/2\), this puts \(p_j\) within \(O(\epsilon)\) of \(p_i\) by the preceding apex bound. If \((p_i)_j<1/2\), then \(p_i,p_j\) are separated by a fixed positive amount in coordinate \(j\). The same inequality and apex bound force \(\lambda=O(\epsilon)\), hence \((p_i)_j=O(\epsilon)\). Thus every apex coordinate is either low \(O(\epsilon)\) or high \(1+O(\epsilon)\). High relations form equivalence classes: high means the two apices are \(O(\epsilon)\)-close and vice versa (for sufficiently small residual), giving symmetry and transitivity. Each apex is within \(O(\epsilon)\) of its class indicator.

Coordinates in the same class agree to \(O(\epsilon)\) at every point \(x\in Q\): decompose \(x\) in pyramid \(j\) when the class contains \(i,j\); then \(x_i\ge\lambda-O(\epsilon)=x_j-O(\epsilon)\) since \(p_j\) is high in coordinate \(i\) and all base coordinates are bounded below by \(-C\epsilon\). Reverse \(i,j\) for the other inequality.

## 2. Peeling the blocks and recovering the base point

Choose one representative \(i_\ell\) per block and apply the above decomposition successively in each representative pyramid. At each step replace the current point \(x_{\ell-1}\) by its genuine base point \(x_\ell\in F_{i_\ell}\), tracking the leftover convex weight \(w_\ell=w_{\ell-1}(1-\lambda_\ell)\), started at one. Multiplying the step's error by the current weight gives
\[
x=\sum_{\ell} w_{\ell-1}\lambda_\ell p_{i_\ell}+w_m x_m+O(\epsilon).
\]
Each previously processed representative coordinate of the weighted leftover remains \(O(\epsilon)\): in the update it changes only by subtraction of a different block apex with low level \(O(\epsilon)\), times a weight at most one, and the weighted decomposition error. The newly processed coordinate is low at its genuine base point. There are at most \(d\) steps, so at the end all weighted representative coordinates are \(O(\epsilon)\), and all others follow by within-block consistency. Thus \(Q\) is within directed distance \(O(\epsilon)\) of the convex hull of zero and the block indicators.

For the other directed distance we must approximate the zero vertex, not just the apices. Start the same procedure at the measured centroid, whose coordinate in every representative is \(1/(d+1)+O(\delta)\). Summing representative coordinates in the displayed decomposition, each selected apex has representative-coordinate sum \(1+O(\epsilon)\); the weighted leftover is bounded below by \(-C\epsilon\). Hence the total selected weight is at most \(m/(d+1)+O(\epsilon)\le d/(d+1)+O(\epsilon)\), and \(w_m\) is bounded below. Since \(w_m x_m=O(\epsilon)\), the genuine point \(x_m\in Q\) approximates zero. Every block indicator is already near its genuine apex. Convexity gives the reverse directed bound and the stated \(O(\epsilon)\) Hausdorff modulus.

All block alternatives are realized in the limit by simplex lists which place all high levels in each block on its common vertex and use repeated all-low vertices for the remainder. Perturb this limiting list to affine independence; its joint barycentric law converges and each coordinate profile is exactly a cone marginal in the limit (one high level and \(d\) lows). The singleton partition gives the full-dimensional reference, the others are lower-dimensional, so a fixed positive volume floor excludes them for small enough residual. The peeling step preserves the input order of error; optimality for the moment problem is proved separately.
