# On Quillen's Theorem A for posets

Jonathan Ariel Barmak, *On Quillen's Theorem A for posets*, Journal of Combinatorial Theory, Series
A 118(8), 2445–2453; DOI 10.1016/j.jcta.2011.06.008.

Source: arXiv:1005.0538 — https://arxiv.org/abs/1005.0538

Formalized in this collection; the authors of the paper were not involved.

Gives a proof of the fiber lemma for posets and upgrades it and related nerve theorems to simple
homotopy equivalences. Theorem 1.1 and ordinary homotopy-equivalence forms of Theorems 4.2 and 4.3.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.Nerve.exists_homotopyEquiv_orderComplexMap` | proved | If f:P→Q is order preserving, Q finite, every order complex of f⁻¹(↓y) contractible, the induced realization map is a homotopy equivalence. This exactly contains printed Theorem 1.1, which assumes P finite as well. |
| Theorem 4.2 (homotopy consequence) | `TopComb.Nerve.exists_homotopyEquiv_realizationMap_of_contractible_preimage` | proved-weaker | A simplicial map of finite complexes with contractible preimages of all closed simplices induces a homotopy equivalence (with that map as its forward function). |
| Theorem 4.3 (homotopy consequence) | `TopComb.Nerve.nonempty_homotopyEquiv_realization_nerve` | proved-weaker | A finite cover by subcomplexes with contractible nonempty intersections has the same homotopy type as the nerve. |
| Lemma 3.1 | `TopComb.Nerve.inclusionHomotopyEquiv_fullSub_diff` | proved | For a subset S of a possibly infinite poset and x ∈ S, if the order complex of the points of S comparable with and different from x is contractible, the inclusion of the order complex of S ∖ {x} into that of S is a homotopy equivalence. That complex is the join K(Û_x) * K(F̂_x), contractible when either factor is, so this contains the printed lemma. |
| Theorem 4.3 (homotopy consequence, precomplex form) | `TopComb.Nerve.nonempty_homotopyEquiv_nerve` | proved-weaker | A finite precomplex covered by finitely many nonempty subcomplexes with contractible nonempty intersections is homotopy equivalent to the nerve; the realization form nonempty_homotopyEquiv_realization_nerve is derived from it. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Nerve.exists_homotopyEquiv_orderComplexMap` | [Lean file](../../lib/TopComb/Nerve/FiberLemma.lean) | [Audit](../../lib/Audit/Nerve.lean) |
| `TopComb.Nerve.exists_homotopyEquiv_realizationMap_of_contractible_preimage` | [Lean file](../../lib/TopComb/Nerve/FiberLemma.lean) | [Audit](../../lib/Audit/Nerve.lean) |
| `TopComb.Nerve.nonempty_homotopyEquiv_realization_nerve` | [Lean file](../../lib/TopComb/Nerve/NerveLemma.lean) | [Audit](../../lib/Audit/Nerve.lean) |
| `TopComb.Nerve.inclusionHomotopyEquiv_fullSub_diff` | [Lean file](../../lib/TopComb/Nerve/MappingCylinder.lean) | [Audit](../../lib/Audit/Nerve.lean) |
| `TopComb.Nerve.nonempty_homotopyEquiv_nerve` | [Lean file](../../lib/TopComb/Nerve/NerveLemma.lean) | [Audit](../../lib/Audit/Nerve.lean) |

## Differences from the paper

Theorem 1.1 is stronger in dropping finiteness of P. Theorems 4.2–4.3 conclude simple homotopy
equivalence in print; Lean gives ordinary homotopy equivalence.

Theorem 1.1 follows the paper’s proof through the non-Hausdorff mapping cylinder (Section 3). The
poset P (the paper’s X) may be infinite, Q (the paper’s Y) is finite, the fibre is the order complex
of {x | f x ≤ y} (the paper’s f⁻¹(U_y)), and the homotopy equivalence has the realization of K(f) as
its underlying map.


## Not formalized

- Simple-homotopy strengthening, Theorems 1.2, 4.2–4.4 in their printed generality; the further
  statements of §5 are not mapped.
- Lemma 4.1 (simple homotopy form), Propositions 2.1 and 2.2 in the paper’s form, and Section 5
  (Theorem 5.1 (Björner), Lemmas 5.2 and 5.3, Theorem 5.4 (Quillen), Corollary 5.5) are not
  formalized.

## Sources consulted

- https://arxiv.org/pdf/1005.0538 (Theorems 1.1–1.2, 4.2–4.3)
- https://www.sciencedirect.com/science/article/pii/S0097316511001087
- https://arxiv.org/abs/1005.0538v1 (statements compared, including Lemma 3.1)
