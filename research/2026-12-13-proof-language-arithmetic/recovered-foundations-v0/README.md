# Recovered foundational source

These six standalone Lean files were previously preserved inside public research comments. They are now ordinary repository files, with their derivations unchanged. The extracted sources were replayed independently using stock Lean 4.19.0 (all exit 0), no sorryAx. They are cross-references and test inputs for the shared-core extraction, not yet a common library.

| Source | What is checked | Original checkpoint |
|---|---|---|
| [ClockDivmod](ClockDivmod.lean) | Positive-modulus lap/phase transition uniquely recovers Euclidean quotient/remainder; zero phase detects divisibility. | [Clock and arithmetic archive](https://github.com/Sodelin/Research-Commons/issues/29#issuecomment-7675271395) |
| [RobinsonArithmetic](RobinsonArithmetic.lean) | Explicit definitions and graph equivalences in the stated arithmetic model; not free induction or an arbitrary model result. | [Clock and arithmetic archive](https://github.com/Sodelin/Research-Commons/issues/29#issuecomment-7675271395) |
| [MatrixCarry](MatrixCarry.lean) | Exact fixed clearance and uniqueness under a supplied finite matrix witness; width still needs a bound. | [Clock and arithmetic archive](https://github.com/Sodelin/Research-Commons/issues/29#issuecomment-7675271395) |
| [FiniteTensor](FiniteTensor.lean) | Finite coordinate agreement, restriction/contraction and local multiplicity. No claim about arbitrary tensors or analytic completion. | [Finite tensor reconstruction](https://github.com/Sodelin/Research-Commons/issues/29#issuecomment-7675051359) |
| [SuccessorMultiplication](SuccessorMultiplication.lean) | Interprets the addition graph using successor and multiplication in the stated model. | [Successor/multiplication archive](https://github.com/Sodelin/Research-Commons/issues/29#issuecomment-7675092491) |
| [RelationalReplay](RelationalReplay.lean) | Finite trace witness capture/replay and local agreement; a small carrier alone cannot bound required hops. | [Finite relational replay archive](https://github.com/Sodelin/Research-Commons/issues/29#issuecomment-7675271604) |

The older positive ground Horn/Datalog correspondence is a separately scoped predecessor, not unrestricted linear logic. The comment documents that boundary, but does not include its full standalone source in this folder. Recover its exact artifact before treating it as an importable family module.
