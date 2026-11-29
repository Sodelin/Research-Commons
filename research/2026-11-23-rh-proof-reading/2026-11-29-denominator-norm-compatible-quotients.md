# Norm-compatible quotients in the finite-layer denominator comparison

29 November 2026. Scoped hand deduction from the [rational denominator specialization](rh_denominators_v2/README.md) and [higher-torsion comparison](2026-11-24-torsion-and-smoothing.md). No new Lean run, class-group vanishing claim, numerical constants, or mathematical priority claim.

Use the ordinary Zℓ coefficients, an odd prime ℓ≥5, positive even twist e, and (ℓ−1) not dividing 2e. Write S for the indicated strict cohomology group, W=Qℓ/Zℓ(−e), and M_j=W[ℓ^j]. At b≥max(1,j−vℓ(e)) write F_b=Q(ζ_(ℓ^b)), Δ_b=Gal(F_b/Q), A_b=Cl(F_b){ℓ}. Let c_j(g) be the scalar by which g acts on M_j; it is the −e cyclotomic twist modulo ℓ^j and is well-defined for this b. Form the finite quotient

    Q_(b,j) = A_b / (ℓ^j A_b + Σ_(g∈Δ_b) (g−c_j(g)) A_b).

The representatives for c_j(g) do not matter modulo ℓ^j. Its finite dual Hom(Q_(b,j),W), forgetting the action on the target for this notation, is canonically Hom_Δ_b(A_b,M_j): every map factors through ℓ^j and its equivariance is precisely annihilation of the stated relations. The finite-layer theorem identifies this dual with S[ℓ^j]. No use of semisimplicity at the wild ℓ-power part of Δ_b is required.

## The transition maps, not only the orders

For b'≥b at the same j, ideal norm N_(b'/b) descends to a map Q_(b',j)→Q_(b,j): it is equivariant and the scalars for the two layers are compatible. Its dual is pullback by ideal norm. The finite-layer comparison is obtained by restricting the same global cohomology class and applying Artin reciprocity; restriction of a character on the abelian Galois group is pullback by ideal norm. Thus under the two identifications with S[ℓ^j], the dual map is the identity, so the norm on these finite quotients is an isomorphism. Merely knowing the equal cardinalities would not prove that. The claim is for this quotient, not for the full norm kernel.

Now allow both indices to grow, b_j=max(1,j−vℓ(e)). The norm and quotient reduction give Q_(b_(j+1),j+1)→Q_(b_j,j). Duality now identifies the map with the inclusion S[ℓ^j]→S[ℓ^(j+1)], using the genuine submodule inclusion M_j→M_(j+1), not multiplication by ℓ on W. It follows that the quotient maps are surjective. From finite length of S, these inclusions and hence the quotient maps eventually become isomorphisms. The inverse-limit quotient system is finite with length length(S); the admitted weighted log-length bound from the original source therefore applies without summing the same torsion through every layer. To see the orientation concretely, extension of ideals followed by norm is multiplication by the extension degree; for an ℓ-step it can be zero on an ℓ-torsion class even where the norm map above is an isomorphism.

Class field input: [norm functoriality of reciprocity](https://kskedlaya.org/cft/sec_connection.html). Source scope remains the [pinned rational bound](rh_denominators_v2/SOURCE-PINS.json). The possible infinite kernel of the full class-group inverse limit, wild equivariant quotients at other twists, and primes outside the admitted rational-bound range do not follow from this argument.
