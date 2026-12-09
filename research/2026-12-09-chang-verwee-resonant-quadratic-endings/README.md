# Two different numeration systems whose prime endings do not multiply

Nolan Downard / Research Commons. Hand proof and finite check; no claim of priority or Lean verification. Negative control for the [Fibonacci–Tribonacci product law](../2026-12-09-chang-verwee-abc-extension-ladder/README.md).

Use the quadratic unit systems with recurrences \(x^2-x-1\) and \(x^2-4x-1\), and compare complete one-digit endings 0 and 1, respectively, on the same input. Write \(r=(\sqrt5-1)/2\), \(s=r^3=2r-1\). The dominant roots are \(1/r\) and \(1/s=(1/r)^3\); the stable roots are \(-r,-s\). The torus phases have exact relation \(y=-ns\equiv 2(-nr)=2x\pmod1\).

The [exact quadratic detector](../2026-12-09-chang-verwee-six-way-audit/README.md#2-actual-p1-advance-all-fixed-quadratic-pisot-units-in-the-companion-family) assigns a one-digit block d the interval obtained by applying \(u\mapsto -t(d+u)\) to \([t-1,t]\) and reducing mod 1, where \(t=r\) or \(s\) respectively. The Fibonacci block 0 therefore occupies \(I=[0,r-r^2]\cup[1-r^2,1]\) on the circle; since \(r^2=1-r\), this is \([0,s]\cup[r,1]\). The other block 1 occupies \(J=[1-s-s^2,1-s^2]\). Under doubling, the first preimage interval lies in \((s,r)\), and the second lies in \((r,1)\): this follows directly by substitution, or from \(3/5<r<5/8\) and \(1/5<s<1/4\). Thus \(|I\cap 2^{-1}J|=s/2\).

Equidistribution of \(x=-nr\bmod1\) (Weyl for integers, Vinogradov for primes, also in a fixed reduced progression by rational twists) gives joint frequency \(s/2\approx0.118034\), not the product \(rs\approx0.145898\). Boundaries do not affect the limit. The two marginal laws still hold. This is exact resonance: the joint orbit runs on the graph of doubling, not the full product torus.

Finite check through 200,000: ascending recurrence weights starting at (1,2) and (1,4), descending greedy division, first remainder after the higher weights, plus Eratosthenes. The joint event occurred for 23,607 integers and 2,108 of 17,984 primes. An independent double-precision interval classification agreed with the greedy labels for this event on all 200,000 inputs. These checks support, rather than prove, the exact frequency.

Next: rather than ask if resonance always destroys the product for every pair of cylinders (it need not), use the torus subgroup to compute which pairs are biased and the direction of the bias.
