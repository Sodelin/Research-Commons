# Exact containment and the noisy-high apex and outer estimates

Let the original moment and representative high errors be \(\delta,\tau\), respectively, on a fixed proper block branch. This supplies the apex and outer-bound inputs to [the three-block proof](three-noisy-highs.md). The projective construction and the associated endpoint/alignment definitions are those of the [preceding exact-high packet](https://github.com/Sodelin/Research-Commons/tree/003ac637a7bd4c94470e44f09a5e603cfe6aabac/research/2026-12-10-proofbridge-exact-high-support-block-rates).

## Actual-apex low and fixed section errors

Let \(b_i=\max_Q x_i\) and \(p_i\) be an actual \(i\)-high point. Continue in whitened coordinates. The same actual-apex section construction, now at \(b_i\), for a fixed comparison height \(b<b_i\), is
\[
V_{i,r}=p_i+\frac{b_i-r}{b_i-b}(K_{i,b}-p_i).
\]
It contains \(K_{i,r}\) exactly and also the image of any actual \(Q\)-point at a height below \(b\) sent through \(p_i\) to height \(r\). Its volume ratio differs from the fitted cone ratio by \(O(\tau+\delta)\), since the actual high level differs from the fitted one \(1+O(\delta)\) by \(O(\tau+\delta)\). Consequently in fixed comparison bands the excess is \(O(\tau+\delta)\), and for \(r\asymp h\to0\) with \(h\gg\delta\) it is
\[
|V_{i,r}\setminus K_{i,r}|\lesssim \tau+\delta/h^2. \tag{1}
\]
These statements use exact containment to convert volume difference to missing volume.

The actual representative apex coordinates are \(e_i+O(\sqrt\delta+\tau)\), by the same inner/outer band argument as in the exact-high case. More specifically the low coordinate floor and same-block consistency already have error \(O(\sqrt\delta)\). If a positive off-block leak \(h=x_j(p_i)\) were much larger than \(\sqrt\delta+\tau\), compare the inner i-cone from a fixed low interior section to \(p_i\) at i-heights in \([1/3,1/2]\). Its complement there has volume \(O(\tau+\delta)\) by fixed slice comparison. Its j-coordinates are at least \(c h\). In contrast, at j-heights in \([c h/4,c h/2]\), the corresponding outer section \(V_{j,r}\) has a uniformly positive volume in that i-band, using its uniform inball, its fixed-level representative projection and \(x_i(p_j)\to0\). The true section loses only \(O(\tau+\delta/h^2)=o(1)\). Integrating gives \(\gtrsim h\) volume in the inner-cone complement, a contradiction. Thus the required apex alignment follows.

## Upper

For the outer inclusion, repeat the nested projective-fiber proof with the **actual** p_i and their current levels \(b_i\); the affine matrix of their projected columns now satisfies \(A=I+O(\sqrt\delta+\tau)\). The translation identity \(\Phi(u+Le_i,y)\) depends only on the affine point \(p_i\), not its measured numerical height. On fixed positive u-boxes all measured heights stay in interior bands below \(b_i\) for small residual, and the exact radial containment above applies. The fiber-growth budget on fixed boxes is now \(O(\delta+\tau)\), from the fixed-band form of (1). The same positive-dimensional fiber dilation argument therefore gives \(H'\le1+O(\delta+\tau)\) in the apex-adapted projection. Transfer back to the original coordinates to obtain outer error \(O(\sqrt\delta+\tau)\).
