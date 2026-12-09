# Pisot substitution consequences: aligned prime-position transfer

Nolan Downard / Research Commons, December 9, 2026. A hand corollary of the tagged mismatch bound in [Andrew Best and Yuval Peres, Theorem 2](https://hexagonmath.org/pdf/2612.00557v1#page=3), derived with AI assistance. **Conditional on that stated bound** for the given substitution; this is not another proof of the Pisot substitution conjecture or an independent certification of their manuscript. Existing special cases where the same mismatch estimate is independently known can use this corollary without the new preprint.

## Statement

Take a primitive substitution with inflation \(\lambda>1\), rationally independent Perron tile lengths, and the tagged-transposition estimate of Best–Peres for every letter pair, with constants \(C,\epsilon>0\). Let \(U,V\) be two fixed seed words with the same number of each letter, and let \(J\) be the length of any adjacent-swap path connecting them. Apply the substitution \(k\) times, then optionally replace each letter \(a\) by a fixed nonempty output word \(\tau(a)\). Let \(W_\tau=\max_a|\tau(a)|\) and \(N_k\) be the common output length, so \(N_k\asymp\lambda^k\) for fixed nonempty seeds. For every length-\(\ell\) output word \(w\) and every selection of common zero-based starting indices \(S_k\subseteq[0,N_k-\ell]\),
\[
\left|\#\{i\in S_k:\text{first output has }w\text{ at }i\}
-\#\{i\in S_k:\text{second output has }w\text{ at }i\}\right|
\le C' J W_\tau \ell N_k^{1-\epsilon}.
\]
In particular \(S_k\) can be prime indices, or prime indices in a fixed reduced arithmetic progression. Normalizing by \(\pi(N_k)\) gives a difference \(O(JW_\tau \ell N_k^{-\epsilon}\log N_k)\), so for every fixed \(\delta>0\) the difference of proportions tends to zero uniformly for \(\ell\le N_k^{\epsilon-\delta}\) (compare absolute normalized errors, not a relative error to an arbitrarily rare target).

An immediate consequence: a prime-indexed factor asymptotic proved separately for one seed transfers to every aligned anagram seed, as long as the expected factor count dominates the displayed error. The result also holds for weights on the index set bounded in absolute value, with the bound multiplied by the sup norm.

## Proof

Identify a physical tag by its letter and geometric start measured from the common origin. Equal geometric start means the difference of the two prefix letter-count vectors has scalar product zero with the Perron length vector. Rational independence forces the two prefix vectors to coincide. Thus every matching tag is at the **same integer index**, not simply near it. The same remains true after an arbitrary fixed letterwise expansion: the expanded prefix length is the scalar product of that same prefix-count vector with the output-length vector \((|\tau(a)|)_a\), so matching tiles become identical output blocks at precisely the same expanded indices. This does not require the output lengths to be proportional to the tile lengths.

For one adjacent swap in the seeds, the inflated left context is identical, the right context starts at the same place by equality of letter counts in the middle pair, and Best–Peres bounds the number of unmatched middle tags in either word by \(C\lambda^{(1-\epsilon)k}\). All matched tags yield disjoint aligned identical output blocks, hence the number of coordinates at which the expanded outputs can differ is at most \(W_\tau C\lambda^{(1-\epsilon)k}\). Sum over the \(J\) swaps. A length-\(\ell\) starting window can differ only if it contains one of those disagreeing coordinates; each coordinate belongs to at most \(\ell\) starting windows, regardless of the index selection. This proves the assertion.

In the irreducible Pisot setting the length independence used here follows from the minimal polynomial of the inflation: the rational relations on the Perron eigenvector form an invariant rational subspace, impossible unless zero (also Best–Peres, Lemma 2.2). Their Theorem 2 is the relevant input; their separate periodic-tiling implication for pure spectrum does not enter this corollary.

## Checked scope and next step

An exact replay for Fibonacci \(\sigma(a)=ab,\sigma(b)=a\) evaluated tags by the integer prefix-count pair and letter, and used output lengths 3 and 6. Through depths 0–12 every match had the same expanded start, and the length-2529 check at depth 12 had only 8 differing output letters (2 unmatched original tags on each side). This finite replay is not the proof.

The consequence is a **comparison on the same arithmetic index set**. It does not prove that either word individually has prime-generic statistics, does not justify translating the prime set by an arbitrary offset, and does not supply the parent-labelled transversal boundary cover from the [earlier transfer audit](../2026-12-09-prime-window-transfer-six-lane-stress-test/README.md). What it adds is a quantitative way to transfer an independently known prime estimate between aligned words despite a nonconstant letterwise time change. The next test is to identify a reference family whose prime counts are independently known, and to compare the *canonical* numeration word against that specific aligned family, not against a visually similar substitution word.
