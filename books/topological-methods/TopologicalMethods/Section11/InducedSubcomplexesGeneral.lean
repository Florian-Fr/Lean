module

public import TopComb.InducedSubcomplexes.Overview
public import TopologicalMethods.Section11.InducedSubcomplexes

/-!
# Section 11: induced subcomplexes, general statements

A. Björner, *Topological methods*, items 11.11–11.14, pp. 1857–1858.

`K.restrict A` is the induced subcomplex of `K` on the set `A` of vertices. `IsConnBelow n X` says
that the space `X` is `(n - 1)`-connected, and `IsAcyclicBelow k K n` that the complex `K` is
`(n - 2)`-acyclic over `k`; so the statements of the chapter for the number `k` are those for
`n = k + 1` and for `n = k + 2`, and the value `n = 0` is allowed.

Theorem 11.14 is stated for the property CM, and for homotopy-CM complexes with the additional
condition that the links of dimension at least two of nonempty faces are simply connected. The
condition is vacuous for complexes of dimension at most two. For dimension three it cannot be
omitted (`theorem_11_14_homotopy_example`).
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti TauCeti.AbstractSimplicialComplex TopComb
  TopComb.InducedSubcomplexes TopologicalSpace
open scoped ContinuousMap

namespace TopologicalMethods

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {A : Set ι} {n N : ℕ}

/-! ### Lemma 11.11 -/

/-- **Lemma 11.11** (p. 1857): let `A` be a set of vertices of a finite-dimensional complex `K` such
that the link of every nonempty face without vertices in `A` is `(n - 1)`-connected. Then the
induced subcomplex on `A` is `(n - 1)`-connected if and only if `K` is. -/
theorem lemma_11_11 (hN : ∀ σ ∈ K, σ.card ≤ N)
    (hlk : ∀ σ ∈ K, (∀ v ∈ σ, v ∉ A) → IsConnBelow n (Nerve.Poly (link K σ))) :
    IsConnBelow n (Nerve.Poly (K.restrict A)) ↔ IsConnBelow n (Nerve.Poly K) :=
  isConnBelow_restrict_iff (fun σ hσ _ => hN σ hσ) hlk le_rfl

attribute [local instance] Classical.decEq in
/-- **Lemma 11.11** (p. 1857), as a statement on the inclusion: under the same hypotheses the
inclusion of the induced subcomplex is an `n`-connected map. -/
theorem lemma_11_11_inclusion {V : Type*} {K : AbstractSimplicialComplex V} {A : Set V}
    (hN : ∀ σ ∈ K, σ.card ≤ N)
    (hlk : ∀ σ ∈ K, (∀ v ∈ σ, v ∉ A) →
      IsConnBelow n (Nerve.Poly (link K.toPreAbstractSimplicialComplex σ))) :
    (K.restrictInclusion A).realizationMap.IsNConnected n :=
  isNConnected_restrictInclusion (fun σ hσ _ => hN σ hσ) hlk

/-- **After Lemma 11.12** (p. 1858), the homology version of Lemma 11.11: if the link of every
nonempty face without vertices in `A` is `(n - 2)`-acyclic over the ring `R`, the induced subcomplex
on `A` is `(n - 2)`-acyclic if and only if `K` is. -/
theorem lemma_11_11_homology {R : Type*} [CommRing R] (hN : ∀ σ ∈ K, σ.card ≤ N)
    (hlk : ∀ σ ∈ K, (∀ v ∈ σ, v ∉ A) → IsAcyclicBelow R (link K σ) n) :
    IsAcyclicBelow R (K.restrict A) n ↔ IsAcyclicBelow R K n := by
  rw [← isAcyclicBelow_fullSub_iff_restrict]
  exact isAcyclicBelow_fullSub_iff (fun σ hσ _ => hN σ hσ) hlk

/-- **After Lemma 11.12** (p. 1858), the homotopy version of Lemma 11.11: if the link of every
nonempty face without vertices in `A` is contractible, the induced subcomplex on `A` is homotopy
equivalent to `K`. -/
theorem lemma_11_11_contractible (hN : ∀ σ ∈ K, σ.card ≤ N)
    (hlk : ∀ σ ∈ K, (∀ v ∈ σ, v ∉ A) → ContractibleSpace (Nerve.Poly (link K σ))) :
    Nonempty (Nerve.Poly (K.restrict A) ≃ₕ Nerve.Poly K) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_fullSub (fun σ hσ _ => hN σ hσ) hlk
  exact ⟨(restrictHomeomorph K A).toHomotopyEquiv.trans e⟩

/-! ### Lemma 11.12 -/

section Posets

variable {P : Type*} [PartialOrder P] [DecidableEq P] {A : Set P}

/-- **Lemma 11.12** (p. 1858): let `A` be a subset of a poset `P` of finite rank such that `P_{> x}`
is `(n - 1)`-connected for every `x ∉ A`. Then `A` is `(n - 1)`-connected if and only if `P` is. -/
theorem lemma_11_12 (hN : ∀ σ ∈ orderComplex P, σ.card ≤ N)
    (h : ∀ x ∉ A, IsConnBelow n (orderComplex (Set.Ioi x)).Realization) :
    IsConnBelow n (orderComplex A).Realization ↔ IsConnBelow n (orderComplex P).Realization :=
  have := wellFoundedGT_compl_of_card_le (A := A) fun σ hσ _ => hN σ hσ
  isConnBelow_orderComplex_iff h le_rfl

/-- **Lemma 11.12** (p. 1858), as a statement on the inclusion: under the same hypotheses the
inclusion of `A` into `P` induces an `n`-connected map of order complexes. -/
theorem lemma_11_12_inclusion (hN : ∀ σ ∈ orderComplex P, σ.card ≤ N)
    (h : ∀ x ∉ A, IsConnBelow n (orderComplex (Set.Ioi x)).Realization) :
    (orderComplexMap (OrderHom.Subtype.val (· ∈ A))).realizationMap.IsNConnected n :=
  have := wellFoundedGT_compl_of_card_le (A := A) fun σ hσ _ => hN σ hσ
  isNConnected_orderComplexMap_subtype h

/-- **After Lemma 11.12** (p. 1858), the homology version of Lemma 11.12: if `P_{> x}` is
`(n - 2)`-acyclic over the ring `R` for every `x ∉ A`, then `A` is `(n - 2)`-acyclic if and only if
`P` is. -/
theorem lemma_11_12_homology {R : Type*} [CommRing R] (hN : ∀ σ ∈ orderComplex P, σ.card ≤ N)
    (h : ∀ x ∉ A, IsAcyclicBelow R (orderComplex (Set.Ioi x)).toPreAbstractSimplicialComplex n) :
    IsAcyclicBelow R (orderComplex A).toPreAbstractSimplicialComplex n ↔
      IsAcyclicBelow R (orderComplex P).toPreAbstractSimplicialComplex n :=
  isAcyclicBelow_orderComplex_iff (fun σ hσ _ => hN σ hσ) h

/-- **After Lemma 11.12** (p. 1858), the homotopy version of Lemma 11.12: if `P_{> x}` is
contractible for every `x ∉ A`, the inclusion of `A` into `P` induces a homotopy equivalence of
order complexes. -/
theorem lemma_11_12_contractible (hN : ∀ σ ∈ orderComplex P, σ.card ≤ N)
    (h : ∀ x ∉ A, ContractibleSpace (orderComplex (Set.Ioi x)).Realization) :
    ∃ e : (orderComplex A).Realization ≃ₕ (orderComplex P).Realization,
      e.toFun = (orderComplexMap (OrderHom.Subtype.val (· ∈ A))).realizationMap :=
  have := wellFoundedGT_compl_of_card_le (A := A) fun σ hσ _ => hN σ hσ
  exists_homotopyEquiv_orderComplexMap_subtype h

end Posets

/-! ### Theorem 11.13 -/

section CohenMacaulay

variable {d m : ℕ}

/-- **Theorem 11.13** (p. 1858) for CM complexes: let `K` be a pure CM complex of dimension `d` and
let `A` be a set of vertices such that `|A ∩ σ| = m` for every facet `σ`. Then the induced
subcomplex on `A` is CM. -/
theorem theorem_11_13_cohenMacaulay {k : Type*} [CommRing k] (h : IsCohenMacaulay k K)
    (hK : K.IsPure d) (hA : ∀ σ ∈ K, σ.card = d + 1 → (A ∩ σ : Set ι).ncard = m) :
    IsCohenMacaulay k (K.restrict A) :=
  isCohenMacaulay_restrict h hK hA

/-- **Theorem 11.13** (p. 1858) for homotopy-CM complexes: let `K` be a pure homotopy-CM complex of
dimension `d` and let `A` be a set of vertices such that `|A ∩ σ| = m` for every facet `σ`. Then the
induced subcomplex on `A` is homotopy-CM. -/
theorem theorem_11_13_homotopyCohenMacaulay (h : IsHomotopyCohenMacaulay K) (hK : K.IsPure d)
    (hA : ∀ σ ∈ K, σ.card = d + 1 → (A ∩ σ : Set ι).ncard = m) :
    IsHomotopyCohenMacaulay (K.restrict A) :=
  isHomotopyCohenMacaulay_restrict h hK hA

end CohenMacaulay

/-! ### Theorem 11.14 -/

section Balanced

variable {d : ℕ} {t : ι → ℕ}

omit [DecidableEq ι] in
/-- The completely balanced complexes of the chapter are the complexes that are balanced with
the colors `0, …, d`. -/
theorem completelyBalanced_iff :
    CompletelyBalanced K d t ↔ IsColorBalanced K t (range (d + 1)) := by
  refine ⟨fun h => ⟨h.injOn, h.exists_image_eq⟩, fun h₂ =>
    ⟨h₂.isPure (card_range _), fun σ hσ hc => ?_⟩⟩
  have him : σ.image t = range (d + 1) := eq_of_subset_of_card_le
    (image_subset_iff.2 fun v hv => h₂.mem_color hσ hv)
    (by rw [card_range, card_image_of_injOn (h₂.injOn σ hσ), hc])
  have := (h₂.injOn σ hσ).bijOn_image
  rwa [← coe_image, him, coe_range] at this

/-- **After Theorem 11.13** (p. 1858), homotopy version: the type-selected subcomplexes of a
completely balanced homotopy-CM complex are homotopy-CM. -/
theorem section_11_typeSelected_homotopyCohenMacaulay (h : IsHomotopyCohenMacaulay K)
    (hK : CompletelyBalanced K d t) {J : Finset ℕ} (hJ : J ⊆ range (d + 1)) :
    IsHomotopyCohenMacaulay (K.restrict (t ⁻¹' J)) := by
  have hb := completelyBalanced_iff.1 hK
  rw [← isHomotopyCohenMacaulay_map_iff Subtype.val_injective, ← fullSub_eq_map_restrict]
  exact isHomotopyCohenMacaulay_fullSub h hb.card_le (hb.hasUniformTrace hJ)

/-- **Theorem 11.14** (p. 1858): a nonempty completely balanced complex `K` of dimension `d` is CM
over `k` if and only if the type-selected subcomplex for every set `J ⊆ {0, …, d}` is
`(|J| - 2)`-acyclic over `k`. -/
theorem theorem_11_14 {k : Type*} [CommRing k] (hK : CompletelyBalanced K d t) (hne : K ≠ ⊥) :
    IsCohenMacaulay k K ↔
      ∀ J ⊆ range (d + 1), IsAcyclicBelow k (K.restrict (t ⁻¹' (J : Set ℕ))) J.card := by
  simp only [isCohenMacaulay_iff_colorSelected (completelyBalanced_iff.1 hK) hne,
    isAcyclicBelow_fullSub_iff_restrict]

variable {ι : Type} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {t : ι → ℕ}

/-- **Theorem 11.14** (p. 1858), homotopy version with a condition on the links: a nonempty
completely balanced complex `K` of dimension `d` is homotopy-CM if and only if the type-selected
subcomplex for every nonempty set `J ⊆ {0, …, d}` is `(|J| - 2)`-connected and the link of every
nonempty face `σ` with `dim link K σ = d - |σ| ≥ 2` is simply connected. -/
theorem theorem_11_14_homotopy (hK : CompletelyBalanced K d t) (hne : K ≠ ⊥) :
    IsHomotopyCohenMacaulay K ↔
      (∀ J ⊆ range (d + 1), J.Nonempty →
        IsConnBelow (J.card - 1) (Nerve.Poly (K.restrict (t ⁻¹' (J : Set ℕ))))) ∧
          ∀ σ ∈ K, σ.card + 2 ≤ d → SimplyConnectedSpace (Nerve.Poly (link K σ)) := by
  rw [isHomotopyCohenMacaulay_iff_colorSelected (completelyBalanced_iff.1 hK) hne, card_range]
  simp only [IsConnBelow.homeomorph_iff (restrictHomeomorph K _)]
  exact and_congr_right fun _ => forall₂_congr fun σ _ => by
    rw [show σ.card + 3 ≤ d + 1 ↔ σ.card + 2 ≤ d by omega]

/-- **Theorem 11.14** (p. 1858), homotopy version for complexes of dimension at most two: a nonempty
completely balanced complex `K` of dimension `d ≤ 2` is homotopy-CM if and only if the type-selected
subcomplex for every nonempty set `J ⊆ {0, …, d}` is `(|J| - 2)`-connected. -/
theorem theorem_11_14_homotopy_of_le_two (hK : CompletelyBalanced K d t) (hne : K ≠ ⊥)
    (hd : d ≤ 2) : IsHomotopyCohenMacaulay K ↔ ∀ J ⊆ range (d + 1), J.Nonempty →
      IsConnBelow (J.card - 1) (Nerve.Poly (K.restrict (t ⁻¹' (J : Set ℕ)))) := by
  rw [theorem_11_14_homotopy hK hne, and_iff_left_iff_imp]
  intro _ σ hσ hc
  have := (K.isRelLowerSet_faces hσ).1.card_pos
  omega

omit K t in
/-- **Theorem 11.14** (p. 1858), the condition on the links in dimension three: there is a finite
completely balanced complex `K` of dimension three whose type-selected subcomplex for every nonempty
set `J ⊆ {0, 1, 2, 3}` is `(|J| - 2)`-connected and which is not homotopy-CM. -/
theorem theorem_11_14_homotopy_example :
    ∃ (ι : Type) (_ : Finite ι) (_ : DecidableEq ι) (K : PreAbstractSimplicialComplex ι)
      (t : ι → ℕ), CompletelyBalanced K 3 t ∧ K ≠ ⊥ ∧
        (∀ J ⊆ range 4, J.Nonempty →
          IsConnBelow (J.card - 1) (Nerve.Poly (K.restrict (t ⁻¹' (J : Set ℕ))))) ∧
            ¬ IsHomotopyCohenMacaulay K := by
  obtain ⟨ι, h₁, h₂, K, t, hK, hne, hJ, hCM⟩ := exists_balanced_not_isHomotopyCohenMacaulay
  exact ⟨ι, h₁, h₂, K, t, completelyBalanced_iff.2 hK, hne, fun J h h' =>
    (IsConnBelow.homeomorph_iff (restrictHomeomorph K _) _).2 (hJ J h h'), hCM⟩

end Balanced

end TopologicalMethods
