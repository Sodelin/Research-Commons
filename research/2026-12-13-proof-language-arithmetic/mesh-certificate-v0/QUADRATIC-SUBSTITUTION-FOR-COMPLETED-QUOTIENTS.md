# Quadratic substitution for completed quotient integrals

`QuadraticQuotientMesh0305.completed` proves nonlinear substitution for the actual regularized quotient under a quadratic change of coordinates with a positive endpoint derivative guard. The mixed source mesh family, tagged with the signed Jacobian, is supplied and Cauchy and agrees with the quotient integral between the independently completed mapped endpoints.

- `MonotoneMeshImage0305.imageSpot` controls every point of the image cell by its endpoints without presuming a rational preimage.
- `NonlinearTaggedPush0305.pushBlock` keeps off-cell tags and zero-width leaves and bounds accumulated error by the interval width times the tolerance. `UniformNonlinearPush0305.quadratic` chooses one cutoff even when the expansion center varies.
- `QuadraticQuotientMesh0305.rate` derives separation of the image names from the positively guarded secants rather than taking it as an extra hypothesis. `DelayedApproxAgreement0305` derives Cauchy and agreement through approximate mesh matching at independent depths.
- `QuadraticReverseRate0305` verifies a decreasing separation bound; completed decreasing substitution is not claimed here.

The theorem explicitly requires a guarded target quotient chart, strictly separated source endpoints, and the endpoint certificate certifying positive derivative on the entire source window. It does not assert arbitrary nonlinear substitution. Lean 4.19.0 replayed all files, exit 0; the completed result uses only `propext` and `Quot.sound`, not choice or `sorryAx`.

```
ccb3d233eaa95c7dff17757a9107f0e9d2fabb7d207c62c3fb88118f6408f6a6  DelayedApproxAgreement0305.lean
50eff580e48acd4807889b316f5488d67fbc5d28843057b18a55bbfa9133334c  MonotoneMeshImage0305.lean
e7e941cc300e982c0a136fc8812826b4a530e72ada8405c5dbfd965ae91d7285  NonlinearTaggedPush0305.lean
03a32e1f8142fb247c963d7f94318d7a2c6f56742db1dca2881b1d5f2909f551  QuadraticChange0305.lean
39970d459d51a70df30336ff8193413ca20e1bb3e7b6bbc66d081474be627d46  QuadraticChangeWindow0305.lean
a0f9ab1c819cc58b41b5b630d829ce002770f58acdcc7093f696410773a11396  NonlinearCofinalPush0305.lean
45d3383f17eb3389002a6e4f16a612f6e90c28f2dafbcd19dfe203f44914d03b  QuadraticReverseRate0305.lean
18993063f93edb23aa28925e080bc769ecf7465e1276879b094ad6ba2b9f7c7e  CompletedControlledMap0305.lean
b8eaaeeca41cf581117786617cb7c15206fee01246e32e26ca1347c06bdaed87  ControlledMapOrder0305.lean
bab4e0da751fc9521405c28c77645c45ead864e6e53481c3d3af190f5f606bd1  NonlinearJointCompletion0305.lean
fbfb3cdfa5a2354b16d33abd7963e39552f319d0cae4bf58c41855692382cd9a  UniformNonlinearPush0305.lean
8723fdf8e629cba98a95ebe7e6f238eba026856b1eac9c49078fd367d971e4fb  QuadraticQuotientMesh0305.lean
```
