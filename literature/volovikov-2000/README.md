# On the index of G-spaces

A. Yu. Volovikov, *On the index of G-spaces*, Sbornik: Mathematics 191(9), 1259–1277 (2000).

Source: doi:10.1070/SM2000v191n09ABEH000504 — https://www.mathnet.ru/eng/sm504

Formalized in this collection; the authors of the paper were not involved.

Studies filtration of the ideal-valued index of a G-space and numerical indices, with applications
to coincidences and G-category. Monotonicity and bounds for the first noninjectivity degree of Borel
cohomology; nonexistence of maps to linear representation spheres.

Formalization: TopComb.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Proposition 2.1(2) (noninjectivity-degree version) | `TopComb.Volovikov.volovikovIndex_anti` | proved | Lean defines the least degree of failure of injectivity in Borel cohomology. This is a degree-based index corresponding to the paper’s in X up to shift when the degree convention permits, not the general spectral-sequence filtration index i(X). |
| Proposition 2.5 (connectivity implication) | `TopComb.Volovikov.le_volovikovIndex_of_isNConnected` | proved-weaker | n-connected implies first noninjectivity degree ≥ n+2, a connectivity bound rather than the general cohomological-vanishing hypothesis. |
| Remark 2.6 (linear representation sphere consequence) | `TopComb.Volovikov.not_equivariant_of_isNConnected` | proved-weaker | The representation sphere case is proved; arbitrary cohomology spheres are not covered. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Volovikov.volovikovIndex_anti` | [Lean file](../../lib/TopComb/Index/FadellHusseini/VolovikovIndex.lean) | [Audit](../../lib/Audit/FadellHusseini.lean) |
| `TopComb.Volovikov.le_volovikovIndex_of_isNConnected` | [Lean file](../../lib/TopComb/Index/FadellHusseini/VolovikovIndex.lean) | [Audit](../../lib/Audit/FadellHusseini.lean) |
| `TopComb.Volovikov.not_equivariant_of_isNConnected` | [Lean file](../../lib/TopComb/Volovikov/Assembly.lean) | [Audit](../../lib/Audit/Equivariant.lean) |

## Differences from the paper

Distinguish minimum degree of a noninjective map from the filtration page at which a class dies. The
representation-sphere form is narrower.


## Not formalized

- General filtered ideal theory and union/join estimates, general cohomology spheres, Bourgin–Yang
  applications and G-category bounds not mapped.

## Sources consulted

- https://www.mathnet.ru/php/archive.phtml?jrnid=sm&option_lang=eng&paperid=504&wshow=paper
- https://www.mathnet.ru/links/75f3229b30abe16736dc19aa1b543dbf/sm504_eng.pdf (Propositions 2.1,
  2.5, Remark 2.6)
