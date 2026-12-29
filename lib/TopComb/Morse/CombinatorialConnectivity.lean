module

public import TopComb.CohenMacaulay.Homology
public import TopComb.Morse.CriticalChains
public import TopComb.Morse.Simplicial

@[expose] public section

/-!
# Combinatorially connected simplicial complexes

A finite simplicial complex `K` is *combinatorially `n`-connected* if it has a gradient vector field
with exactly one critical vertex and without critical simplices of the dimensions `1, …, n`. A
discrete vector field is a matching `M` on the poset of the nonempty faces of `K`
(`TopComb.PosetMatching`); a set of pairs of faces comes from a matching if and only if each pair
consists of a face and one of its facets and each face is in at most one pair
(`TopComb.PosetMatching.existsUnique_pairs_eq_iff`). It is a gradient vector field if it has no
nontrivial closed trajectory (`TopComb.PosetMatching.IsGradient`).

## Main definitions and results

* `TopComb.PosetMatching.isGradient_iff_isAcyclic`: a discrete vector field is a gradient vector
  field if and only if it is an acyclic matching.
* `TopComb.IsCombinatoriallyConnected`: combinatorially `n`-connected complexes.
* `TopComb.faceBoundary`: the simplicial boundary map on the chains of the nonempty faces.
* `TopComb.PosetMatching.IsGradient.faceBoundary_sum_criticalChain`: **the acyclicity lemma**: if a
  gradient vector field has no critical `q`-simplices, every `q`-cycle is the boundary of an
  explicit combination of critical chains.
* `TopComb.IsCombinatoriallyConnected.isAcyclicBelow`: the reduced homology of a combinatorially
  `n`-connected complex vanishes in the dimensions `0, …, n`.

## References

* P. C. Pramanik, *A combinatorial Dold theorem with a combinatorial proof*, arXiv:2612.13068.
-/

noncomputable section

open Finset PreAbstractSimplicialComplex TauCeti.SetLike
open Finsupp hiding weight

namespace TopComb

open SetChain AlgebraicMorse

variable {ι : Type*} {K : PreAbstractSimplicialComplex ι}

/-! ### Gradient vector fields -/

/-- A discrete vector field on a simplicial complex has no nontrivial closed trajectories if and
only if the matching is acyclic. -/
theorem PosetMatching.isGradient_iff_isAcyclic {M : PosetMatching (Face K)} :
    M.IsGradient ↔ M.IsAcyclic :=
  isGradient_iff_covBy.trans isAcyclic_iff_covBy_face.symm

/-- **Combinatorially `n`-connected complexes**: there is a gradient vector field `M` on `K` with
exactly one critical vertex and no critical simplices of the dimensions `1, …, n`. A simplex of
dimension `q` has `q + 1` vertices. Definition 1.2 of arXiv:2612.13068, there with the additional
condition that `n` is at most the dimension of `K`. -/
def IsCombinatoriallyConnected (K : PreAbstractSimplicialComplex ι) (n : ℕ) : Prop :=
  ∃ M : PosetMatching (Face K), M.IsGradient ∧ (∃! σ, σ ∈ M.critical ∧ σ.1.card = 1) ∧
    ∀ σ ∈ M.critical, ∀ q, σ.1.card = q + 1 → ¬ (1 ≤ q ∧ q ≤ n)

/-- A combinatorially `n`-connected complex is combinatorially `m`-connected for `m ≤ n`. -/
theorem IsCombinatoriallyConnected.mono {n m : ℕ} (h : IsCombinatoriallyConnected K n)
    (hm : m ≤ n) : IsCombinatoriallyConnected K m :=
  let ⟨M, h₁, h₂, h₃⟩ := h
  ⟨M, h₁, h₂, fun σ hσ q hq h => h₃ σ hσ q hq ⟨h.1, h.2.trans hm⟩⟩

/-! ### The boundary map on the nonempty faces -/

section Boundary

variable [LinearOrder ι] (R : Type*) [CommRing R]

variable (K) in
/-- The simplicial boundary map of a simplicial complex with ordered vertices, on the free module on
the nonempty faces. The coefficient of the facet `σ.erase v` of `σ` is `(-1)ʲ`, where `j` is the
number of the vertices of `σ` before `v`. The boundary of a vertex is zero. -/
def faceBoundary : Module.End R (Face K →₀ R) :=
  linearCombination R fun σ => (bdFace R σ.1).subtypeDomain (· ∈ K)

theorem weight_faceBoundary (σ τ : Face K) : weight (faceBoundary K R) σ τ = bdFace R σ.1 τ.1 := by
  rw [weight, faceBoundary, linearCombination_single, one_smul, subtypeDomain_apply]

variable {R}

theorem exists_erase_of_bdFace_ne_zero {s t : Finset ι} (h : bdFace R s t ≠ 0) :
    ∃ v ∈ s, s.erase v = t := by
  rw [bdFace_apply] at h
  obtain ⟨v, hv, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨v, hv, by_contra fun h' => h (ite_eq_right h')⟩

/-- The incidence number of a face and one of its facets has square one. -/
theorem weight_faceBoundary_mul_self (σ τ : Face K) (h : τ ⋖ σ) :
    weight (faceBoundary K R) σ τ * weight (faceBoundary K R) σ τ = 1 := by
  obtain ⟨v, hv, hτ⟩ : ∃ v ∈ σ.1, σ.1.erase v = τ.1 := by
    obtain ⟨v, hv, hvτ⟩ := Finset.exists_of_ssubset (show τ.1 ⊂ σ.1 from h.lt)
    refine ⟨v, hv, (Finset.eq_of_subset_of_card_le (subset_erase.2 ⟨h.le, hvτ⟩) ?_).symm⟩
    rw [card_erase_of_mem hv, PosetMatching.card_eq_of_covBy_face h, Nat.add_sub_cancel]
  rw [weight_faceBoundary, bdFace_apply, Finset.sum_eq_single_of_mem v hv, ite_eq_left hτ, sgn_sq]
  exact fun w hw hwv => ite_eq_right fun h => hwv ((erase_inj σ.1 hw).1 (h.trans hτ.symm))

/-- The incidence number of two faces is zero if the second one is not a facet of the first one. -/
theorem covBy_of_weight_faceBoundary_ne_zero (σ τ : Face K)
    (h : weight (faceBoundary K R) σ τ ≠ 0) : τ ⋖ σ := by
  rw [weight_faceBoundary] at h
  obtain ⟨v, hv, hτ⟩ := exists_erase_of_bdFace_ne_zero h
  have hlt : τ.1 ⊂ σ.1 := hτ ▸ erase_ssubset hv
  refine ⟨hlt, fun ρ hτρ hρσ => ?_⟩
  have h₁ := card_lt_card (show τ.1 ⊂ ρ.1 from hτρ)
  have h₂ := card_lt_card (show ρ.1 ⊂ σ.1 from hρσ)
  have h₃ := card_erase_add_one hv
  rw [hτ] at h₃
  omega

/-- The chains on the nonempty faces as chains on finite sets of vertices. The boundary maps are
compatible up to the coefficient of the empty face. -/
theorem mapDomain_faceBoundary (c : Face K →₀ R) :
    (faceBoundary K R c).mapDomain Subtype.val =
      bd R (c.mapDomain Subtype.val) - single ∅ (bd R (c.mapDomain Subtype.val) ∅) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
    rw [map_add, mapDomain_add, hc, hd, mapDomain_add, map_add, Finsupp.add_apply, single_add]
    abel
  | single σ r =>
    rw [mapDomain_single, bd_single, faceBoundary, linearCombination_single, mapDomain_smul,
      Finsupp.smul_apply, ← smul_single, ← smul_sub]
    congr 1
    ext s
    rw [Finsupp.sub_apply]
    by_cases hs : s ∈ K
    · have hne : s ≠ ∅ := (K.isRelLowerSet_faces hs).1.ne_empty
      rw [single_eq_of_ne hne, sub_zero]
      exact mapDomain_apply_of_injective Subtype.val_injective _ (⟨s, hs⟩ : Face K)
    · rw [mapDomain_of_notMem_range _ _ (by simpa using hs)]
      rcases s.eq_empty_or_nonempty with rfl | hne
      · rw [single_eq_same, sub_self]
      · rw [single_eq_of_ne hne.ne_empty, sub_zero]
        by_contra h
        obtain ⟨v, -, rfl⟩ := exists_erase_of_bdFace_ne_zero (Ne.symm h)
        exact hs ((K.isRelLowerSet_faces σ.2).2 (erase_subset _ _) hne)

variable (K R) in
theorem faceBoundary_comp_self : faceBoundary K R ∘ₗ faceBoundary K R = 0 := by
  refine LinearMap.ext fun c => mapDomain_injective Subtype.val_injective ?_
  have h0 : ∀ r : R, bd R (single (∅ : Finset ι) r) = 0 := fun r => by simp [bd_single, bdFace]
  rw [LinearMap.comp_apply, mapDomain_faceBoundary, mapDomain_faceBoundary, map_sub, bd_bd, h0]
  simp

end Boundary

/-! ### The acyclicity lemma -/

section Acyclicity

variable [LinearOrder ι] {R : Type*} [CommRing R] [Finite (Face K)]

/-- **The acyclicity lemma.** Let `M` be a gradient vector field on a finite simplicial complex `K`
without critical `q`-simplices, and let `η` be a `q`-cycle. Then `η` is the boundary of the sum of
the chains `η(σ) [M.up σ : σ] c(σ)`. Here `σ` runs over the simplices that are the smaller element
of a pair of `M`, and `c(σ)` is the critical chain of `M.up σ` for the gradient vector field without
the pair `(σ, M.up σ)`. Lemma 3.5 of arXiv:2612.13068, for all commutative rings of coefficients. -/
theorem PosetMatching.IsGradient.faceBoundary_sum_criticalChain {M : PosetMatching (Face K)}
    (hM : M.IsGradient) {q : ℕ} (hq : ∀ σ ∈ M.critical, σ.1.card ≠ q + 1) {η : Face K →₀ R}
    (hη : ∀ σ, η σ ≠ 0 → σ.1.card = q + 1) (hdη : faceBoundary K R η = 0) :
    faceBoundary K R (∑ᶠ σ ∈ M.lower, (η σ * weight (faceBoundary K R) (M.up σ) σ) •
      (M.erasePair σ).criticalChain (faceBoundary K R) (M.up σ)) = η :=
  hM.map_sum_criticalChain (rk := fun σ : Face K => σ.1.card) (fun _ _ h => card_eq_of_covBy_face h)
    weight_faceBoundary_mul_self covBy_of_weight_faceBoundary_ne_zero (faceBoundary_comp_self K R)
    hq hη hdη

/-- If a gradient vector field has no critical `q`-simplices, where `q ≥ 1`, then the homology in
dimension `q` vanishes: every cycle is a boundary. -/
theorem PosetMatching.IsGradient.acyc {M : PosetMatching (Face K)} (hM : M.IsGradient) {q : ℕ}
    (hq₁ : 1 ≤ q) (hq : ∀ σ ∈ M.critical, σ.1.card ≠ q + 1) : Acyc R (augFaces K) (q + 1) := by
  intro z hz hbz
  have hzK : ∀ s, z s ≠ 0 → s ∈ K ∧ s.card = q + 1 := fun s hs => by
    obtain ⟨h₁, h₂⟩ := (supp_iff R).1 hz s hs
    exact ⟨(mem_augFaces_of_nonempty (card_pos.1 (by omega))).1 h₁, h₂⟩
  let η : Face K →₀ R := z.subtypeDomain (· ∈ K)
  have hηz : η.mapDomain Subtype.val = z := by
    ext s
    by_cases hs : s ∈ K
    · exact mapDomain_apply_of_injective Subtype.val_injective _ (⟨s, hs⟩ : Face K)
    · rw [mapDomain_of_notMem_range _ _ (by simpa using hs)]
      by_contra h
      exact hs (hzK s (Ne.symm h)).1
  have hη : ∀ σ, η σ ≠ 0 → σ.1.card = q + 1 := fun σ hσ => (hzK σ.1 hσ).2
  have hdη : faceBoundary K R η = 0 := mapDomain_injective Subtype.val_injective (by
    rw [mapDomain_faceBoundary, hηz, hbz]
    simp)
  have hξ := hM.faceBoundary_sum_criticalChain hq hη hdη
  have hrk := fun σ hσ => hM.rank_eq_of_sum_criticalChain_ne_zero (d := faceBoundary K R)
    (rk := fun σ : Face K => σ.1.card) (fun _ _ h => card_eq_of_covBy_face h) hη (x := σ) hσ
  obtain ⟨ξ, hξ'⟩ : ∃ ξ, ξ = ∑ᶠ σ ∈ M.lower, (η σ * weight (faceBoundary K R) (M.up σ) σ) •
    (M.erasePair σ).criticalChain (faceBoundary K R) (M.up σ) := ⟨_, rfl⟩
  rw [← hξ'] at hξ hrk
  have hsupp : supp R (augFaces K) (q + 2) (ξ.mapDomain Subtype.val) := by
    rw [supp_iff]
    intro s hs
    by_cases hsK : s ∈ K
    · rw [show s = Subtype.val (⟨s, hsK⟩ : Face K) from rfl,
        mapDomain_apply_of_injective Subtype.val_injective] at hs
      exact ⟨.inr hsK, hrk _ hs⟩
    · exact absurd (mapDomain_of_notMem_range _ _ (by simpa using hsK)) hs
  refine ⟨_, hsupp, ?_⟩
  have h0 : bd R (ξ.mapDomain Subtype.val) ∅ = 0 := by
    by_contra h
    have := ((supp_iff R).1 (supp_bd R augFaces_down hsupp) ∅ h).2
    simp at this
  have h := mapDomain_faceBoundary ξ
  rw [hξ, hηz, h0, single_zero, sub_zero] at h
  exact h.symm

end Acyclicity

/-- A gradient vector field with only one critical vertex `r` connects every vertex with `r` by a
path of edges. -/
theorem PosetMatching.IsGradient.reflTransGen_edge [DecidableEq ι] [Finite (Face K)]
    {M : PosetMatching (Face K)} (hM : M.IsGradient) {r : ι}
    (hr : ∀ v (hv : {v} ∈ K), (⟨{v}, hv⟩ : Face K) ∈ M.critical → v = r) (v : ι) (hv : {v} ∈ K) :
    Relation.ReflTransGen (fun a b => ({a, b} : Finset ι) ∈ K) r v := by
  have hwf := (isAcyclic_iff_wellFounded (Set.toFinite _)).1 (isGradient_iff_isAcyclic.1 hM)
  have key : ∀ σ : Face K, ∀ v, σ.1 = {v} →
      Relation.ReflTransGen (fun a b => ({a, b} : Finset ι) ∈ K) r v := by
    intro σ
    induction σ using hwf.induction with
    | _ σ ih =>
      intro v hv
      by_cases hσ : σ ∈ M.lower
      · -- the edge `{v, w}` that is matched with `v`
        have hcard := card_up hσ
        rw [hv, card_singleton] at hcard
        have hvup : v ∈ (M.up σ).1 :=
          (show σ.1 ⊆ (M.up σ).1 from (lt_up hσ).le) (hv ▸ mem_singleton_self v)
        obtain ⟨w, hw⟩ := card_eq_one.1 ((card_erase_of_mem hvup).trans (by rw [hcard]))
        have hwv : w ≠ v ∧ w ∈ (M.up σ).1 := mem_erase.1 (hw ▸ mem_singleton_self w)
        have hup : (M.up σ).1 = {w, v} := by
          rw [← insert_erase hvup, hw, pair_comm]
        have hwK : {w} ∈ K := singleton_mem_of_mem (M.up σ).2 hwv.2
        refine .tail ?_ (hup ▸ (M.up σ).2 : ({w, v} : Finset ι) ∈ K)
        by_cases hτ : (⟨{w}, hwK⟩ : Face K) ∈ M.lower
        · refine ih ⟨{w}, hwK⟩ ⟨hτ, hσ, fun h => hwv.1 ?_, ?_⟩ w rfl
          · exact singleton_injective ((congrArg Subtype.val h).trans hv)
          · refine (show ({w} : Finset ι) ⊂ (M.up σ).1 from ?_)
            rw [hup]
            exact ⟨by simp, fun h => hwv.1 (mem_singleton.1 (h (by simp))).symm⟩
        · rw [hr w hwK ⟨hτ, ?_⟩]
          rintro ⟨τ, hτ', h⟩
          have h' := card_up hτ'
          rw [h, card_singleton] at h'
          exact (K.isRelLowerSet_faces τ.2).1.card_pos.ne' (by omega)
      · have hvK : {v} ∈ K := hv ▸ σ.2
        rw [show σ = ⟨{v}, hvK⟩ from Subtype.ext hv] at hσ
        rw [hr v hvK ⟨hσ, ?_⟩]
        rintro ⟨τ, hτ', h⟩
        have h' := card_up hτ'
        rw [h, card_singleton] at h'
        exact (K.isRelLowerSet_faces τ.2).1.card_pos.ne' (by omega)
  exact key ⟨{v}, hv⟩ v rfl

/-- **The homology of combinatorially connected complexes.** The reduced homology of a finite
combinatorially `n`-connected complex vanishes in the dimensions `-1, 0, …, n`, for every
commutative ring of coefficients. -/
theorem IsCombinatoriallyConnected.isAcyclicBelow [Finite (Face K)] {n : ℕ}
    (h : IsCombinatoriallyConnected K n) (R : Type*) [CommRing R] :
    IsAcyclicBelow R K (n + 2) := by
  classical
  obtain ⟨M, hM, ⟨ρ, ⟨-, hρ⟩, huniq⟩, hcrit⟩ := h
  obtain ⟨r, hr⟩ := card_eq_one.1 hρ
  have h₂ : IsAcyclicBelow R K 2 := by
    refine isAcyclicBelow_two_of_reflTransGen (hr ▸ ρ.2) (hM.reflTransGen_edge fun v hv hc => ?_)
    have := huniq ⟨{v}, hv⟩ ⟨hc, card_singleton v⟩
    exact singleton_injective ((congrArg Subtype.val this).trans hr)
  intro o j hj
  rcases lt_or_ge j 2 with hj₂ | hj₂
  · exact h₂ o j hj₂
  · obtain ⟨q, rfl⟩ : ∃ q, j = q + 1 := ⟨j - 1, by omega⟩
    exact hM.acyc (by omega) fun σ hσ hc => hcrit σ hσ q hc ⟨by omega, by omega⟩

end TopComb
