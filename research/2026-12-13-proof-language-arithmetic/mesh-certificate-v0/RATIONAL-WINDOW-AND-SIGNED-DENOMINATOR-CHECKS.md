# Arbitrary rational windows, signed bounds, and equal endpoints

Lean 4.19.0 replay exited 0 for every file below.

- The adaptive quadratic lower-bound and quotient ordinary FTC theorem now accept any strictly ordered represented rational endpoints, including mixed-sign endpoints. Cross-multiplied coordinates are nonnegative throughout the interval and preserve the exact polynomial numerator. The reciprocal scale still has to satisfy the displayed stock inequality, and bounded subdivision has to accept. On [-2,3], the near-miss quadratic failed the unsplit test, accepted at depth one, and the original quotient FTC theorem checked for any polynomial numerator.
- The signed control checker proves simultaneous lower and upper bounds or a positive/negative reserve at arbitrary bounded depth. Positive reserve and negative reserve cannot both hold, even if tested at different depths. The negative fixture is unclassified at depth one and negative at depth two. This signed checker is currently on the control side, not yet wired into the raw negative-denominator FTC interface.
- Equal endpoints need no affine coordinates. For arbitrary raw polynomial rows at equivalent endpoints, the exact point test returns a rational zero or an actually verified leaf tree for the original reciprocal expression. The 2/1 versus 8/4 fixture passed both branches, including a negative common stock.
- An independent signed rebasing regression verifies centered positive, zero, and negative offsets. Nonnegative controls at zero offset are not mistaken for strict positivity.

Main proofs use propext and/or Quot.sound; numerical boundary fixtures marked axiom-free are separate. No reported theorem uses Classical.choice or sorryAx. No general fixed-depth success, all-degree adaptive checker, or unrestricted FTC claim.

- `BernsteinWindow2015.lean` SHA-256 `8c0bd8efe188602d676988e809e034dd297e994df3c03405540a3575efd1b068`
- `BernsteinSigned2015.lean` SHA-256 `fd0480d55fed54ba6c0f4f72074d823407b27b44455cc7062ddfaebfbb4671a1`
- `RawPointGuard2015.lean` SHA-256 `c36728ace493c589404cc048cbe89046660fcdd1d5a08a772d173d72028c9e1a`
- `SignedQuadraticRebase2015.lean` SHA-256 `b82916f80b413cca74daeb3300b59ac75032c6e8795018308dadeaf406924ae3`
