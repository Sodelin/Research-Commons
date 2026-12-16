# Synchronized normalized limits at completed algebraic poles

At a certified completed root of a live rational denominator, with its intrinsic derivative order k, Lean now constructs a supplied Cauchy family of actual normalized rational fraction readings. A reading is (y−x)^k N(y)/D(y), with D(y) nonzero. First obtain a rational evaluation point y near the root. Then independently refine rational center sample x far enough that the discarded low-slot contribution is small relative to the fixed nonzero D(y). The proof constructs the local guard and supplies such pairs at every precision. The completed family agrees with the stocked leading-coefficient name.

The key estimate is uniform smallness of the low-slot polynomial under center refinement, even with y fixed in the window. The exact cross correction transports this to the normalized readings via an explicit denominator-relative tolerance. No sampler or external relative-error certificate is supplied. The proof uses the existing computed intrinsic order or any equivalent checked order witness.

This is convergence for the stated synchronized rational family. It is not a claim for arbitrary independent pairs, nor a stand-alone one-sided metric asymptotic, signed limit, or improper-integral theorem at irrational poles.

Lean 4.19.0, checked independently; main dependencies at most [propext, Quot.sound], no classical choice or sorry.

```text
d38c277176545a841381be6d21102ecee071f6f6425c0e6c82269d529b780759  NamedPoleRelative0020.lean
be47bec3b88f905905b543dbc818c50665034fd390f1cc0692ef870c7f9a011c  NamedResidualSmall0020.lean
eead96bd7020b1a5a2b7e6ed155c2106481c076e43dfbf887250e459fa3c34e9  NamedResidualUniform0020.lean
717a7fcf4555a8684d07bf2da25abe186dd59cd68b0ed0d65a9cb8dcfcca8a85  NamedSynchronized0020.lean
96eaab50db88256ed75c4e1ed57382473d7368198fc320a34c25c696f8a54b24  ReciprocalCorrectionNear0020.lean
54c06bcdbbeec0f34502180bc8bcae14b1820508f976a717247c40a5f9913fd7  SynchronizedRelative0020.lean
e7bff306d643e572a200be88b32d1d8f3436a642389c479b00e72dc96df2c179  NamedSynchronizedLeading0020.lean
```
