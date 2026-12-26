module

public import TopComb.Carriers.WedgeDecomposition
public import TopComb.Connectivity.GlueComplex
public import TopComb.Connectivity.GlueReverse
public import TopComb.HomotopyLemmas.ContractibleSubcomplex

/-!
# Section 10: collapsing and gluing

A. Björner, *Topological methods*, Lemmas 10.2–10.4, pp. 1848–1849.

The realization of a subcomplex `Δ₀` of a simplicial complex `Δ` is the subset `poly Δ Δ₀` of
`Δ.Realization`. For subcomplexes of one complex, `Poly Δ₀` is the same space, seen in the
realization of the simplex on all vertices. All complexes may be infinite. The property
`IsConnBelow m` is `(m - 1)`-connectedness.
-/

public section

open Set Topology TopologicalSpace AbstractSimplicialComplex PreAbstractSimplicialComplex TopComb
open TopComb.Nerve TopComb.Carriers TopComb.HomotopyLemmas
open scoped ContinuousMap

universe u

namespace TopologicalMethods

variable {V : Type*}

/-- **Lemma 10.2** (contractible subcomplex lemma, p. 1848): let `Δ₀` be a contractible subcomplex
of a simplicial complex `Δ`. The projection `q : ‖Δ‖ → ‖Δ‖ / ‖Δ₀‖`, a quotient map that identifies
two different points if and only if both lie in `‖Δ₀‖`, is a homotopy equivalence. -/
theorem lemma_10_2 (Δ : AbstractSimplicialComplex V) (Δ₀ : PreAbstractSimplicialComplex V)
    [ContractibleSpace (poly Δ Δ₀)] {Z : Type*} [TopologicalSpace Z] (q : C(Δ.Realization, Z))
    (hq : IsQuotientMap q) (hqΔ : ∀ x y, q x = q y ↔ x = y ∨ x ∈ poly Δ Δ₀ ∧ y ∈ poly Δ Δ₀) :
    ∃ e : Δ.Realization ≃ₕ Z, e.toFun = q :=
  exists_homotopyEquiv_quotient_poly Δ Δ₀ hq hqΔ

/-- **Lemma 10.3 (i)** (gluing lemma, p. 1848): if `Δ₁` and `Δ₁ ∩ Δ₂` are contractible, then
`Δ₁ ∪ Δ₂` and `Δ₂` are homotopy equivalent; the inclusion of `Δ₂` is a homotopy equivalence. -/
theorem lemma_10_3_i (Δ₁ Δ₂ : PreAbstractSimplicialComplex V) (h₁ : ContractibleSpace (Poly Δ₁))
    (h : ContractibleSpace (Poly (Δ₁ ⊓ Δ₂))) :
    ∃ e : Poly Δ₂ ≃ₕ Poly (Δ₁ ⊔ Δ₂),
      ∀ x, (e x : (⊤ : AbstractSimplicialComplex V).Realization) = x :=
  exists_homotopyEquiv_inclusion_sup Δ₁ Δ₂

/-- **Lemma 10.3 (ii)** (gluing lemma, p. 1848), for `k = m ≥ 0`: if `Δ₁` and `Δ₂` are
`m`-connected and `Δ₁ ∩ Δ₂` is `(m - 1)`-connected, then `Δ₁ ∪ Δ₂` is `m`-connected. -/
theorem lemma_10_3_ii {V : Type} (Δ₁ Δ₂ : PreAbstractSimplicialComplex V) {m : ℕ}
    (h₁ : IsNConnected m (Poly Δ₁)) (h₂ : IsNConnected m (Poly Δ₂))
    (h : IsConnBelow m (Poly (Δ₁ ⊓ Δ₂))) : IsNConnected m (Poly (Δ₁ ⊔ Δ₂)) :=
  isConnBelow_succ_iff_isNConnected'.1 (isConnBelow_poly_sup ⊤
    (isConnBelow_succ_iff_isNConnected'.2 h₁) (isConnBelow_succ_iff_isNConnected'.2 h₂) h)

/-- **Lemma 10.3 (iii)** (gluing lemma, p. 1848), for `k = m - 1 ≥ -1`: if `Δ₁ ∪ Δ₂` and `Δ₁ ∩ Δ₂`
are `(m - 1)`-connected, then so are `Δ₁` and `Δ₂`. -/
theorem lemma_10_3_iii {V : Type} (Δ₁ Δ₂ : PreAbstractSimplicialComplex V) {m : ℕ}
    (hsup : IsConnBelow m (Poly (Δ₁ ⊔ Δ₂))) (hinf : IsConnBelow m (Poly (Δ₁ ⊓ Δ₂))) :
    IsConnBelow m (Poly Δ₁) ∧ IsConnBelow m (Poly Δ₂) :=
  ⟨isConnBelow_poly_of_sup_left ⊤ hsup hinf,
    isConnBelow_poly_of_sup_left (B := Δ₁) ⊤ (by rwa [sup_comm]) (by rwa [inf_comm])⟩

variable {I : Type*} [DecidableEq V] [DecidableEq I]

/-- **Lemma 10.4 (i)** (p. 1849): let `Δ` be the union of `Δ₀` and the subcomplexes `Δᵢ`, such that
`Δᵢ ∩ Δⱼ ⊆ Δ₀` for `i ≠ j`. If all `Δᵢ` with `i ≠ 0` are contractible, then `Δ` is homotopy
equivalent to the complex that arises from `Δ₀` by raising independent cones over the subcomplexes
`Δ₀ ∩ Δᵢ`. The index set may be infinite. -/
theorem lemma_10_4_i {Δ Δ₀ : PreAbstractSimplicialComplex V}
    (A : I → PreAbstractSimplicialComplex V) (hA₀ : Δ₀ ≤ Δ) (hA : ∀ i, A i ≤ Δ)
    (hcover : ∀ σ ∈ Δ, σ ∈ Δ₀ ∨ ∃ i, σ ∈ A i) (hinter : ∀ i j, i ≠ j → A i ⊓ A j ≤ Δ₀)
    (hcontr : ∀ i, ContractibleSpace (Poly (A i))) :
    Nonempty (Poly Δ ≃ₕ Poly (raiseCones Δ₀ A)) :=
  nonempty_homotopyEquiv_raiseCones hA₀ hA hcover (fun i j hij _ h h' => hinter i j hij ⟨h, h'⟩)
    hcontr

/-- **The cones in Lemma 10.4 (i)** (p. 1849): the faces of the complex `raiseCones Δ₀ A` are the
faces of `Δ₀` and, for every `i`, the faces of the cone over `Δ₀ ∩ Δᵢ` with apex `i`. -/
theorem lemma_10_4_mem_raiseCones {Δ₀ : PreAbstractSimplicialComplex V}
    {A : I → PreAbstractSimplicialComplex V} {σ : Finset (V ⊕ I)} :
    σ ∈ raiseCones Δ₀ A ↔ σ ∈ Δ₀.map (Function.Embedding.inl : V ↪ V ⊕ I) ∨
      ∃ i, σ ∈ (Δ₀ ⊓ A i).join (simplex {i}) :=
  mem_raiseCones

/-- **Lemma 10.4 (ii)** (p. 1849): let `Δ` be the union of `Δ₀` and the subcomplexes `Δᵢ`, such that
`Δᵢ ∩ Δⱼ ⊆ Δ₀` for `i ≠ j`. If `Δ₀` and all `Δᵢ` are contractible, then `Δ` is homotopy equivalent
to the wedge of the suspensions of the complexes `Δ₀ ∩ Δᵢ`. The index set may be infinite. -/
theorem lemma_10_4_ii {Δ Δ₀ : PreAbstractSimplicialComplex V}
    (A : I → PreAbstractSimplicialComplex V) (hA₀ : Δ₀ ≤ Δ) (hA : ∀ i, A i ≤ Δ)
    (hcover : ∀ σ ∈ Δ, σ ∈ Δ₀ ∨ ∃ i, σ ∈ A i) (hinter : ∀ i j, i ≠ j → A i ⊓ A j ≤ Δ₀)
    (hcontr₀ : ContractibleSpace (Poly Δ₀)) (hcontr : ∀ i, ContractibleSpace (Poly (A i))) :
    Nonempty (Poly Δ ≃ₕ Poly (onePointWedge.{u} (fun i => suspension (Δ₀ ⊓ A i))
      fun _ => Sum.inr true)) :=
  nonempty_homotopyEquiv_wedge_suspension hA₀ hA hcover
    (fun i j hij _ h h' => hinter i j hij ⟨h, h'⟩) hcontr₀ hcontr

end TopologicalMethods
