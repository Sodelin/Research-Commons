# Euler’s number as a Dedekind cut

`DeductiveEuler0340.e` constructs a completed point using the reciprocal-integral tests, not a supplied logarithm or exponential. For each rational x>1, x<e iff the entire reciprocal-integral reading from 1 to x lies strictly below 1, and e<x iff the reading lies strictly above 1. These tests uniquely determine the point. The theorem `twoThree` proves 2<e<3 by exact rational rectangles, not decimal approximations.

Locatedness splits two ordered rational candidates using the strict positive area between them; it never decides equality with height one. Roundedness preserves any strict comparison after a sufficiently small rational change in the endpoint, including aliases of the two chart-boundary values. The chart-defined cut is extended and identified with the raw integral tests at every rational x>1. No chosen rational sequence or classical choice is used.

`RepresentedLogBracket0340` also verifies cofinal upper and lower area bounds for the reciprocal integral with independently represented endpoints and strict monotonicity of the represented logarithm readout on a positive chart. `LogCofinalTarget0340` connects cofinal rational closeness (axiom-free) or lack of strict cut separation with agreement to an exact constant. The next step is to prove that the ordinary **represented** reciprocal integral at the constructed point e agrees with the constant one; the inverse-cut theorem does not assert this additional interface identity.

`ScaleInvariantReciprocal0335.cellCharacterize` verifies that exact scale invariance of all positive single tagged cells already forces the integrand to be proportional to 1/x. No continuity or integrability is assumed in the characterization.

Kernel dependencies of the main construction: propext and Quot.sound only; no sorryAx or Classical.choice.

```
0c440ec8e78d3b3df590a66e5b551e49e51cb0fdf464e05d5c76cb7ab2867e5b  ScaleInvariantReciprocal0335.lean
467b0918cfc9cd919db883db70c430ba1c8033d27b768235c20d220eb8ebb40d  LogLocatedHeight0335.lean
40a9b4f11f6452c699480274b5cb0e8d96d5f947c79492c7612f0c9ae5a296ca  LogUniformSlope0340.lean
cb0121e99bd0061abba3f2841dee7aa2a11da3923a766559f0e4ba5efaa7c25e  LogInverseCut0340.lean
43ed9834e6b33691de1d407bf516151e15e50ae96140a6023d8a40175d4c783a  LogInverseLocated0340.lean
5cca0ea44a6d3c80023c8e5ddaf5fc42039c2d81b157d84e6e35ff0274a9f273  LogInverseRounded0340.lean
d6cd31c37d7d173c5b80bf1e72d98dcac57edebddb446f599a125307c5c7faff  LogInverseGlobalTests0340.lean
5325803b6aeab743bc4ac7d37ddc5ea8e0c618dd3e9fc1f782f928d18169758e  LogSmallBracket0340.lean
4ae8824c9cee5d8bd281c44a7f3fb88692aafdeb507c2632439c927e685c33c4  LogInverseIdentification0340.lean
abdd488d05a2eb1b4a7bc6f019b2d372aa2adac9efc9a41b6a7306f3c63d5fd2  DeductiveEuler0340.lean
ee41d8c8307184c29d06eef2408e1222de1b5a548d8872e92554334c30dad057  LogCofinalTarget0340.lean
eace9fd5dcd84d01399b10013930b4284469c3ddb1af9b9c142fa9bb4307018c  RepresentedLogBracket0340.lean
```
