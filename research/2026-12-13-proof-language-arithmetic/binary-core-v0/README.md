# Binary Family core v0

First jointly importable package in the [proof-language family](../FAMILY.md). It does not weld together the old self-contained snapshots. It names a single shared Body source, a single checked division contract, a structurally binary number model, and a separately verified connecting layer. There are no external dependencies.

- [Body](BinaryFamily/Body.lean): exact public proof-body foundation, including splice, substitution, cut and division. The earlier archival copies are not dependencies.
- [Binary](BinaryFamily/Binary.lean): zero or a positive number built from a high one and appended bits. Increment, add and multiply run on this representation. Lean proves injectivity, the exact width range, canonical MSB-first parsing, and both operation specifications. Leading zeros are not alternate encodings; zero is the one-digit word 0.
- [Transport](BinaryFamily/Transport.lean): explicit conversions in both directions, inverse laws, preservation of splice as addition and substitution as multiplication, and replay of Body division outputs through the same contract from binary tokens.
- [ByteWire](BinaryFamily/ByteWire.lean): Lean checks each token's ASCII bytes 48/49, rejects malformed or noncanonical spellings, and proves an exact decoder/printer round trip and the acceptance contract for the four isolated byte fields. This is a text transport of canonical bits, not a densely packed byte stream or a binary AST for proofs.
- [Emit](Emit.lean) and [independent Node check](check.mjs): executed replay of a Body-produced division witness through a separate parser/evaluator. The [wire record](example.bits) is `100101 101 111 10` and returned `VALID 37 5 7 2`. Leading zero was rejected as malformed; an in-range format with an invalid arithmetic claim was rejected separately. Whole-record whitespace parsing and the JS runtime are not formally verified.

Built as one package with Lake 5 / stock Lean 4.19.0, no external dependencies. `lake build` compiled both foundations, transport, byte wire, examples, and the aggregate import in the same dependency graph. New mathematical theorems report at most propext and Quot.sound, no Choice or sorryAx. Some operations use a Nat value in the specification or in the reused division contract; the binary add and multiply implementations themselves recurse on bits. No runtime speed result.

```sh
lake build
lake env lean --run Emit.lean | node check.mjs
```

Both the mesh and √2 Body emitters now build inside this package; see the [migration and byte-identical replay receipt](MIGRATION.md).

## Build order

1. The mesh and √2 Body emitters now share the import. Migrate the remaining analysis proofs separately, retaining scope and replay.
2. Add a packed canonical byte format and prove its parser/serializer pair. No reinterpretation of an unchecked host integer cast.
3. Add direct binary comparison/subtraction and a binary-internal division algorithm with the same verified contract. The current division replay decodes binary into the unbounded natural specification.
4. Keep number encoding distinct from the later format for proof terms, typing rules, and certificates themselves.
