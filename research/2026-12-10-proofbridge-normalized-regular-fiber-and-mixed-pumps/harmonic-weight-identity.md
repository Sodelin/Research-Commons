# Explicit vertex weights for the normalized regular-fiber obstruction

Scope: a necessary algebraic/geometric constraint, not closure. Let Q be a strict convex N-gon with centroid zero, counterclockwise nonzero distinct complex vertices z_i, area A>0 and q(z)=prod_i(z-z_i). Suppose its pure moments E[z^k]=0 for k=1,...,N-1, as for any candidate in the normalized regular moment fiber. Let w_i=(lambda_i-lambda_{i-1})/(2i), with lambda_i=conjugate(e_i)/e_i and e_i=z_{i+1}-z_i. The complex Green identity gives sum(w_i z_i^{k+2}) = 0 for 1<=k<=N-1 and sum(w_i z_i^2)=2A (the independently audited vertex-count reduction gives the same formula). Therefore for every polynomial p of degree <=N-1,

    sum_i (w_i z_i^2/(2A)) p(z_i) = p(0).

Apply this to the i-th Lagrange basis polynomial q(z)/((z-z_i)q'(z_i)) to obtain

    w_i = -2A q(0)/(z_i^3 q'(z_i)).

This is also sufficient for vanishing of those pure moments, given the same geometric definitions. It couples the incident edge directions to every vertex, without needing extra measured moments or knowing the original reference.

Let e_i=|e_i|exp(i theta_i), choosing consecutive arguments so the turn alpha_i=theta_i-theta_{i-1} is in (0,pi). Then w_i = -sin(alpha_i) exp(-i(theta_i+theta_{i-1})). Removing the two neighboring factors from q'(z_i) yields the purely geometric identity

    z_i^3 prod_{j not in {i-1,i,i+1}}(z_i-z_j) / q(0)
      = -2A / (|e_i| |e_{i-1}| sin(alpha_i)).

In particular its imaginary part is zero and its real part is strictly negative. The factor sign follows because (z_i-z_{i-1})(z_i-z_{i+1})=-e_{i-1}e_i. For N=5 there are exactly two factors in this product, both diagonals at vertex i. This is useful algebraic screening for noncyclic pentagons but not a proof they cannot exist. The earlier constraints q'(0)=q''(0)=0 and the mixed measured moments still apply. Analytic derivation only; no full normalized regular polygon theorem or numerical exclusion asserted.
