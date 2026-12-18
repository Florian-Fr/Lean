# Non-parallelizability of the n-sphere for n > 7

Michel A. Kervaire, *Non-parallelizability of the n-sphere for n > 7*, Proceedings of the National
Academy of Sciences 44(3), 280–283 (1958).

Source: doi:10.1073/pnas.44.3.280 — https://doi.org/10.1073/pnas.44.3.280

Formalized in this collection; the authors of the paper were not involved.

Proves that the sphere S^(4s−1), s≥3, does not admit a tangent framing. The obstruction in the
special case of antipodally odd frames.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem (odd-frame restriction) | `TopComb.Adams.eq_zero_or_one_or_three_or_seven_of_frame` | proved-weaker | For a globally continuous pointwise independent tangent frame with odd vector fields, n∈{0,1,3,7}. Specialize n=4s−1, s≥3. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Adams.eq_zero_or_one_or_three_or_seven_of_frame` | [Lean file](../../lib/TopComb/Adams/OddGL.lean) | [Audit](../../lib/Audit/Adams.lean) |

## Differences from the paper

Printed theorem assumes no parity condition on the tangent frame. Lean adds oddness, and proves a
dimension restriction valid for all n with that assumption.


## Not formalized

- General parallelizability theorem, the homotopy-group lemmas used in the original argument, and
  division-algebra consequences (not mapped here).

## Sources consulted

- https://pmc.ncbi.nlm.nih.gov/articles/PMC335406/
- https://paperzz.com/doc/7338897/7rk-u-n-- (transcript of printed Theorem, p. 280)
