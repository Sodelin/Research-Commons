# The minimum number of actual normalized projection directions for regular polygon orbits

For every regular \(N\ge5\) polygon, no choice of two distinct fixed projective normals determines even its rotation orbit among positive-area \(N\)-gons from their complete **probability-normalized** profiles. Three equally spaced fixed normals with finite moment rows suffice by the companion radial theorem. Thus the sharp fixed-direction count for normalized global regular orbit identification is three for every \(N\ge5\). For \(N=3,4\) it is two (one never suffices, and the companion calibrated triangle/square constructions attain two). This is an actual full-profile obstruction at the reference, not an infinitesimal dimension argument.

## A two-ray affine alias through independent symmetries

Center the regular reference \(P\) at zero, let \(u,v\) be the two nonparallel unit normals, and let \(G\) be the symmetries of \(P\). For any \(g\in G\) choose \(b=g^\top v\) not parallel to \(u\), and define \(T\) uniquely by
\[
T^\top u=u,\qquad T^\top v=b.
\]
The two row vectors on the right are independent, so \(T\) is invertible and \(TP\) is a positive-area \(N\)-gon. If \(X\) is uniform probability on \(P\), then \(TX\) is uniform probability on \(TP\) and
\[
u\cdot TX=u\cdot X,\qquad
v\cdot TX=v\cdot gX\overset{\rm law}=v\cdot X.
\]
Hence both normalized profiles agree exactly, including every moment. For \(TP\) to be regular its covariance would be scalar (the reference covariance is scalar). This requires \(T\) to be a similarity. The preservation of the row lengths forces its scale one, so it would preserve \(u\cdot v\). We therefore obtain a nonregular alias whenever \(b\) is nonparallel to \(u\) and \(u\cdot b\ne u\cdot v\).

For \(N\ge5\), the rotations alone give \(N\) distinct signed choices for \(b\) on the unit circle. Exclude at most two parallel to \(u\) and at most two on the straight line \(u\cdot b=u\cdot v\). At least one choice survives. Thus no optimized fixed pair of normals suffices, including orthogonal or optimally calibrated pairs. One normal never suffices for any \(N\): an anisotropic stretch tangent to it preserves its normalized law and changes scalar covariance.

The regular-\(N\) three-ray sufficiency on the orbit follows from the two angular identities \(\sum_{j=0}^2(n_{\alpha+j\pi/3}\cdot z)^2=(3/2)|z|^2\), \(\sum_{j=0}^2(n_{\alpha+j\pi/3}\cdot z)^4=(9/8)|z|^4\). Two independent means give the centroid. These are the radial identification rows, without needing all mixed fourth moments. The statement counts directions for the **orbit**; whether the same three directions also suffice without extra phase directions depends on \(N\) and the phase geometry.

## Exact square-menu classification and the area distinction

For four vertices, any pair that is not orthogonal fails: \(b=-v\) is obtained by the half turn and changes signed inner product. For orthogonal normals, write their angle to a side-normal axis as \(\theta,\theta+\pi/2\). Reflect \(v\) across that side axis; the resulting \(u\cdot b=-\sin(2\theta)\) is neither 0 nor \(\pm1\) unless the given orthogonal pair is the side-normal pair or the diagonal pair. Thus all other orthogonal pairs fail by the same affine construction. The side-normal pair is sufficient from moments 1,2,4. The diagonal pair fails under the usual at-most-four cap: in its orthonormal coordinates the reference is \(\operatorname{conv}\{(\pm1,0),(0,\pm1)\}\), both marginals have levels \(-1,0,1\) and tent density \(1-|t|\), and the noncollinear triangle \(\operatorname{conv}\{(-1,-1),(0,1),(1,0)\}\) has those exact two normalized tent marginals. For competitors of *exactly* four extreme vertices, the diagonal pair instead succeeds for full profiles: unique support vertices and only one inner projected level force two vertices with \(x=0\) and two with \(y=0\), all vertices in \(\{-1,0,1\}^2\). If no vertex is on both axes this is the diamond. If the origin is a vertex, the other three are one corner and two opposite signed axial vertices, making the origin their barycenter, a contradiction.

The main obstruction is normalized, not raw. The affine alias scales area by \(|\det T|\), in general different from one. Indeed for any regular polygon, any orthogonal **raw** pair supplies area, centroid, and polar second integral; the fixed-area quadratic polygon moment lemma identifies the regular orbit exactly. If \(N\) is even and \(u,v\) are nonorthogonal, the choice \(b=-v\) above has \(|\det T|=1\), so that particular obstruction also defeats the raw pair. The normalized theorem does not assert raw no-go for every pair.

Compare the [calibrated triangle and square proof](two-ray-calibrated-triangle-square.md) and the [finite even-order degree distinction](two-ray-low-vertex-even-moments.md). The three-normal upper bound uses the [published unrestricted radial theorem](https://github.com/Sodelin/Research-Commons/blob/1bc0685494b4ad2e9db8f6f23436a3cbbe60127d/research/2026-12-10-proofbridge-unrestricted-radial-even-windings-and-6555/README.md). The [three calibrated rays](three-ray-oriented-lipschitz.md) also identify a known target orientation and give a local Lipschitz inverse at a higher degree.