# Building an irrational value with finite proof actions

This is the next six-lane test after the [portable rational mesh certificate](../mesh-certificate-v0/README.md). It constructs a named irrational endpoint from exact finite brackets rather than supplying a known answer or assuming a real square-root primitive.

At depth j let D=2^j. A certified numerator a satisfies a²≤2D²<(a+1)² and names the interval [a/D,(a+1)/D]. The starting bracket is [1,2]. On doubling D, a single midpoint comparison chooses 2a or 2a+1. A bracket by itself is finite; it is the compatible family at arbitrarily large scales, with a stated rational interpretation, that names the number.

## Six scoped results

1. **Construct the brackets.** [RootBody.lean](RootBody.lean) builds them directly in the finite proof-body grammar. It proves uniqueness at each scale, nesting even when certificates are independently generated, and arbitrarily small reciprocal widths. None of these new declarations prints named axioms; the explicit inductive grammar and recursion remain. Unary representations are reference semantics, not an efficient numerical claim.
2. **Construct the analytic witness.** [TaggedCube.lean](TaggedCube.lean) checks the cube telescope for any uneven rational mesh with tags inside the cells. The cleared error on [0,2] is at most 8D²H (sharp), where D is the mesh tick denominator and H is the maximum width in ticks. With endpoint-bracket and mesh widths ≤2^−(p+2), and the bracket upper endpoint ≤3/2, the certified mesh sum is within (15/16)·2^−p of every point of the rational cube-image bracket. This uses rational polynomial identities, not a calculus theorem. See [exact scope and units](TAGGED-CUBE.md).
3. **Reduce the transition.** [ResidualGuard.lean](ResidualGuard.lean) shows that with e=2D²−a² the new bit is 1 iff a<e, with no midpoint tie. It also checks a counterexample to dropping a altogether: two actual scales have the same e and same two low bits of a and D but opposite next bits. [BodyResidual.lean](BodyResidual.lean) implements the sufficient state by prefix cut and splice, without squaring, general multiplication, subtraction, or D in the core transition. Separate readback to Nat certifies the step's interpretation.
4. **Reduce how the output is named.** [CubeBracket.lean](CubeBracket.lean) proves that independently certified root brackets strictly overlap, and nest whenever the denominators divide. Cubing and dividing the endpoints by three yields nested output brackets. Their sharp dyadic width factor is 7/3 over all depths and 397/192 for j≥1; both are attained. The cube bracket contains the bracket obtained by simply multiplying the root bracket by 2/3 at every stage. [RationalRootAudit.lean](RationalRootAudit.lean) checks parity descent, and [DyadicName.lean](DyadicName.lean) proves no positive-denominator rational lies in every generated root bracket.
5. **Connect to typed evidence.** [Sqrt2Wire.lean](Sqrt2Wire.lean) proves the three-token contract, generator validity, and the distinction between invalid, valid but too coarse, and accurate. [BodyDyadicReadback.lean](BodyDyadicReadback.lean) proves the intrinsic proof-body generator emits the same numerator as its Nat model for every depth.
6. **Run it independently.** The executed [Node BigInt verifier](Sqrt2.mjs) takes three decimal integers `depth numerator requested-bits`. It checks either root width or image width (`--cube`) without floats and without a square-root function. It self-tests 18 targeted inputs, compares independent searches across 257 nested depths and at the supported maximum depth 4096, and rejects over-cap input as a resource limit. The CLI implementation is independently tested, not formally verified.

## Two actual replay paths

The [proof-body emitter](EmitBodySqrt2.lean) emits `3 11 1`, which the independent verifier reported as `ACCURATE` for the cube image with interval [1331/1536,1728/1536]. Separately, the [Nat-model emitter](EmitSqrt2.lean) and independent Node generator emitted identical wire data `8 362 6`, accepted with image interval [47437928/50331648,47832147/50331648].

```sh
node Sqrt2.mjs --self-test
lean -o RootBody.olean RootBody.lean
lean -o Sqrt2Wire.olean Sqrt2Wire.lean
LEAN_PATH=. lean -o BodyDyadicReadback.olean BodyDyadicReadback.lean
LEAN_PATH=. lean --run EmitBodySqrt2.lean | node Sqrt2.mjs --cube --bounds --require-pass
```

These finite Lean results support the stated rational-name interpretation of √2 and the corresponding integral of x² up to that endpoint. They do not construct arbitrary real limits, prove the general fundamental theorem of calculus, or formalize all real/Cauchy-completion semantics. Root certificates and arbitrary tagged mesh proofs are separate from the JS parser.
