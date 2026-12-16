# Reverse FTC at arbitrary completed expansion centers

## Result and scope

`OrientedJointQuotientFTC0225.ftc` proves the represented reverse FTC for the guarded regularized quotient when the expansion center and both endpoints are arbitrary completed names in the chart. `atRoot` derives a single such chart from a certified root and exact denominator order. Positive spans use ordinary derivative tags evaluated at rational center samples; negative spans reverse the positive reading; zero width uses agreement of the two endpoint names, not equality of their representations. The direction is supplied by an endpoint comparison certificate.

`HostedJointDerivativeMesh0225.complete` exposes the result on the host's strictly ordered represented endpoint spans, whose separation provides a rational witness between the endpoints. Neither theorem is an identification with the older fixed-graph `RealWindow.readings` API for nonrational centers: exact derivative tags in that graph would have to be rational values. The new mesh name admits rational approximants to the center and endpoints at increasing precisions; it requires no chosen sequences or exact rational representative of any completed input.

## Why every reading converges

- `UniformRationalMesh0225.uniform` supplies one cutoff simultaneously for every rational center and all admitted meshes, endpoints and tags. Width-weighted accumulation pays for the error; there is no factor for the number of cells.
- `JointDerivativeMesh0225.supply` produces readings at every precision for strictly separated endpoint names. `JointMeshTransfer0225.result` works for any family whose readings satisfy the given mesh and approximation conditions, and compares against the **independently** evaluated endpoint difference.
- `RationalMeshCenter0225.sameGrid` independently proves that changing the center preserves a same-grid bound of interval width times the requested tag error.
- `OrientedCompletedIncrement0225` and `CompletedQuotientEndpointRecode0225` handle reversal and vanishing at coincident endpoints, keeping equality of represented quantities distinct from identity of names.

This is a local theorem for the regularized rational quotient. It is not a claim about every integrable real function or the original function across an uncanceled pole.

## Replay

Lean 4.19.0 commit `6caaee842e94`; exit 0 for every source in order. Main theorem receipts: `propext` and `Quot.sound`, no `Classical.choice`. Generic cofinal comparison and mesh supply use only `propext`.

- [CofinalMeshAgreement0225.lean](CofinalMeshAgreement0225.lean): `5c9592e5d8a2923c233285f5cdf96fe4a6134147f31965fa0bfcec2c433edeb2`
- [UniformRationalMesh0225.lean](UniformRationalMesh0225.lean): `35ba3e0c413883b4239733b024371fa51cbf099abd0506022bd6f03a6facbab8`
- [JointDerivativeMesh0225.lean](JointDerivativeMesh0225.lean): `e7d4af807c7bed5437628238d0abac0ce03e5b658fba9fd97225fe36a55fd417`
- [JointMeshTransfer0225.lean](JointMeshTransfer0225.lean): `8d87a12452ad703b03ed097676f5fc475feaa21d59ebc9e3036dc4925fa17ed2`
- [JointDerivativeMeshAgreement0225.lean](JointDerivativeMeshAgreement0225.lean): `3a7b34c5ef0da239f57f22a288797411139b1c21f08610bdb59cccc1fbf2575d`
- [RationalMeshCenter0225.lean](RationalMeshCenter0225.lean): `bb82f525cd8577b82472233b853fd5fcaa12e3e06d70d304e22f05ba662fdf1a`
- [OrientedCompletedIncrement0225.lean](OrientedCompletedIncrement0225.lean): `19a5b7ee3616912fd96bfed74df083a8db79c52300862c9d08c1c26427056211`
- [CompletedQuotientEndpointRecode0225.lean](CompletedQuotientEndpointRecode0225.lean): `d784d72d62893d213a4229fd318012d33053554b94e7ff92280217b09f8711be`
- [OrientedJointQuotientFTC0225.lean](OrientedJointQuotientFTC0225.lean): `9ffea8c4ae7cb178c020e593a14595af3a99b250310477ce3ee7a0eb047f22d0`
- [HostedJointDerivativeMesh0225.lean](HostedJointDerivativeMesh0225.lean): `291237e4de47425227b9d47e52ba297070ed8b3f6789f2beea9bbd76a8a2c00f`
