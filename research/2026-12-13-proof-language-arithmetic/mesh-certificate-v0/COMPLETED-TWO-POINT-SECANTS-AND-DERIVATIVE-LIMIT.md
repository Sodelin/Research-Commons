# Completed two-point secants and derivative limit

`CompletedOffCenterSecant0215.exactIncrement` identifies two independently read completed quantities: the endpoint displacement times the supplied secant, and the difference of the regularized quotient at the endpoints. The common rational triple is only a witness to agreement. All later samples of each name can be independent.

`CompletedOffCenterSecant0215.diagonal` identifies the completed diagonal secant with the regularized quotient-rule derivative. `approaches` proves that as **both** completed endpoints approach any completed point in the same chart, their genuine secant name approaches that derivative. No distinctness condition or division by the displacement is needed. `atRoot` derives one local chart from an existing certified denominator root and its exact order, then couples this two-endpoint result with the derivative-series limit equality throughout it.

The numerator and denominator have a joint rational modulus via finite Horner recurrence, using one expansion center shared by the two endpoint readings. The previously derived guard at each endpoint gives the product guard; this is neither a new analytic assumption nor a new shrink. Cofinal equality then transfers exact algebra to independent completed names without choosing representatives.

This is a local differentiability result for the **regularized** quotient in the project's represented sense, not differentiability of an original pole or termwise integration. No physical time or synchronized stream is a premise. Positive reciprocal precision bounds remain part of the completion framework.

## Replay

Lean 4.19.0, commit `6caaee842e94`, exit 0 for each source in order. Main results use `propext` and `Quot.sound`, no `Classical.choice`; generic cofinal equality uses only `propext`.

- [CofinalSameAgreement0215.lean](CofinalSameAgreement0215.lean): `ff4e892f8ad2b7dad43cee9ad0c35efa5190c6caf78e3c4bca17e416895f20ab`
- [NamedTernaryPolynomial0215.lean](NamedTernaryPolynomial0215.lean): `4b8bca8b936f172294cb97ae71a9810edf0b8c06b36a3a07009c5dc285408693`
- [TernarySecantControl0215.lean](TernarySecantControl0215.lean): `094e9eeac434cdb1cb2396d818c6a1c22c032e5b96cbf9bddfe11735c0c414f5`
- [TernarySecantGuard0215.lean](TernarySecantGuard0215.lean): `784ea6456b6ecd7d71da235c9b7e5d83acfeb93128d03ce6d78a19e7dfc28a35`
- [NamedTernaryContinuity0215.lean](NamedTernaryContinuity0215.lean): `6aa9b9e8a49d3d6d88dd1bd0a555100991cee9e974dd36f1c0fc4cc3d5f79811`
- [CompletedOffCenterSecant0215.lean](CompletedOffCenterSecant0215.lean): `0c5097b51c84ec9085ed61913ede23dfd76c708dd67bbb37975b88f6291cfadb`
