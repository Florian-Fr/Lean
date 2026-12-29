module

public import TopComb.BierSymmetry.CentralSymmetry

/-!
# Bier spheres that are not boundaries of centrally symmetric polytopes

Let `Δ = Δ*` be a complex on `n` vertices that contains all sets with two elements, and let the Bier
sphere of `Δ` be the boundary complex of a centrally symmetric polytope. The polytope has dimension
`n - 1` and `n` pairs of antipodal vertices, so there is a linear relation between vectors
from the `n` pairs. With a choice of signs its coefficients `c i` are nonnegative. A set `I` is in
`Δ` only if the sum of the `c i` with `i ∈ I` is less than the sum over the complement. This is the
criterion of McMullen and Shephard for the faces in terms of a centrally symmetric diagram, here of
dimension one.

## Main results

* `TopComb.BierSymmetry.exists_weights`: the numbers `c i`.
* `TopComb.BierSymmetry.not_isCsPolytopal_of_exchange`: **Proposition 3.4**: four faces of `Δ`
  that exclude such numbers.
* `TopComb.BierSymmetry.not_isCsPolytopal_of_isCsNeighborly`: the same with the assumption that the
  Bier sphere is cs `k`-neighborly, `k ≥ 2`.

## References

* P. McMullen, G. C. Shephard, *Diagrams for centrally symmetric polytopes*, Mathematika 15 (1968).
* T. Holleben, Y. Yang, *Polytopal Bier spheres and nonrealizable central symmetries*,
  arXiv:2608.07233, Section 3.2.
-/

@[expose] public section

open Finset Module PreAbstractSimplicialComplex TauCeti.SetLike TauCeti.PreAbstractSimplicialComplex

namespace TopComb.BierSymmetry

open Bier

variable {α : Type*} [Fintype α] [DecidableEq α] {Δ : Set (Finset α)} {hΔ : IsLowerSet Δ}

/-- The complex `Δ` is not empty and does not contain the whole set if it is self-dual. -/
theorem empty_mem_of_selfDual (hΔ : IsLowerSet Δ) (h : ∀ A, A ∈ Δ ↔ Aᶜ ∉ Δ) :
    ∅ ∈ Δ ∧ univ ∉ Δ := by
  have h₁ := h ∅
  rw [compl_empty] at h₁
  have : ∅ ∈ Δ := by
    by_contra hcon
    exact hcon (hΔ (empty_subset _) (not_not.mp fun hu => hcon (h₁.mpr hu)))
  exact ⟨this, h₁.mp this⟩

/-- **A centrally symmetric diagram of dimension one.** Let `Δ = Δ*` contain all sets with two
elements. If the Bier sphere of `Δ` is the boundary of a centrally symmetric polytope, there are
nonnegative numbers `c i`, not all zero, such that the sum over each face of `Δ` is less than the
sum over its complement. -/
theorem exists_weights (hα : 2 ≤ Fintype.card α) (hsd : ∀ A, A ∈ Δ ↔ Aᶜ ∉ Δ)
    (hpair : ∀ i j, ({i, j} : Finset α) ∈ Δ) (h : IsCsPolytopal (bierPre Δ hΔ)) :
    ∃ c : α → ℝ, (∀ i, 0 ≤ c i) ∧ c ≠ 0 ∧ ∀ I ∈ Δ, ∑ i ∈ I, c i < ∑ i ∈ Iᶜ, c i := by
  classical
  obtain ⟨hemp, huniv⟩ := empty_mem_of_selfDual hΔ hsd
  have hsing : ∀ i, ({i} : Finset α) ∈ Δ := fun i => by simpa using hpair i i
  have hv : ∀ v, v ∈ (bierPre Δ hΔ).vertices := fun v =>
    vertices_bierPre_eq_univ hsd hsing ▸ Set.mem_univ v
  obtain ⟨n, P, hneg, p, hreal⟩ := h
  obtain ⟨hp, hanti⟩ := hreal.isPolarSupport_of_neg_eq hneg
  have hdim := hreal.finrank_vectorSpan_eq (isCombinatorialSphere_bierPre hα Δ hΔ hemp
    fun hu => huniv (hu ▸ Set.mem_univ _))
  have hmemP : ∀ v, p v ∈ P := fun v => by
    have : p v ∈ P.extremePoints ℝ :=
      hreal.image_vertices (σ := {v}) (hv v) ▸ Set.mem_image_of_mem p (hv v)
    exact this.1
  -- the points of the two copies are antipodal
  have hswap : ∀ v, p v.swap = -p v := fun v => by
    obtain ⟨w, -, hw⟩ := hanti v (hv v)
    suffices w = v.swap by rw [← this, hw]
    by_contra hne
    have hedge : ({v, w} : Finset (α ⊕ α)) ∈ bierPre Δ hΔ := by
      rcases v with i | i <;> rcases w with j | j
      · have : ({.inl i, .inl j} : Finset (α ⊕ α)) = ({i, j} : Finset α).map .inl := by
          ext x; rcases x with x | x <;> simp
        rw [this]
        exact map_inl_mem_bierPre.mpr ⟨insert_nonempty _ _, hpair i j, huniv⟩
      · have h₁ : ({.inl i, .inr j} : Finset (α ⊕ α)).toLeft = {i} := by ext; simp
        have h₂ : ({.inl i, .inr j} : Finset (α ⊕ α)).toRight = {j} := by ext; simp
        refine mem_bierPre.mpr ⟨insert_nonempty _ _, by rw [h₁]; exact hsing i,
          by rw [h₂]; exact (hsd _).mp (hsing j), ?_⟩
        rw [h₁, h₂, disjoint_singleton]
        exact fun e => hne (by simp [e])
      · have h₁ : ({.inr i, .inl j} : Finset (α ⊕ α)).toLeft = {j} := by ext; simp
        have h₂ : ({.inr i, .inl j} : Finset (α ⊕ α)).toRight = {i} := by ext; simp
        refine mem_bierPre.mpr ⟨insert_nonempty _ _, by rw [h₁]; exact hsing j,
          by rw [h₂]; exact (hsd _).mp (hsing i), ?_⟩
        rw [h₁, h₂, disjoint_singleton]
        exact fun e => hne (by simp [e])
      · have : ({.inr i, .inr j} : Finset (α ⊕ α)) = ({i, j} : Finset α).map .inr := by
          ext x; rcases x with x | x <;> simp
        rw [this]
        exact map_inr_mem_bierPre.mpr ⟨insert_nonempty _ _, hemp, (hsd _).mp (hpair i j)⟩
    obtain ⟨g, hg, -⟩ := hp.exists_dual _ hedge
    have h₁ := hg v (by simp)
    have h₂ := hg w (by simp)
    rw [hw, map_neg, h₁] at h₂
    norm_num at h₂
  -- a linear relation
  have hW : ∀ i, p (.inl i) ∈ vectorSpan ℝ P := fun i => by
    have h₁ : p (.inl i) -ᵥ p (.inr i) ∈ vectorSpan ℝ P :=
      vsub_mem_vectorSpan ℝ (hmemP _) (hmemP _)
    have h₂ : p (.inr i) = -p (.inl i) := hswap (.inl i)
    rw [h₂, vsub_eq_sub, sub_neg_eq_add, ← two_smul ℝ] at h₁
    exact ((vectorSpan ℝ P).smul_mem_iff two_ne_zero).mp h₁
  obtain ⟨c, hc, i₀, hi₀⟩ : ∃ c : α → ℝ, ∑ i, c i • p (.inl i) = 0 ∧ ∃ i, c i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hli : LinearIndependent ℝ fun i => (⟨p (.inl i), hW i⟩ : vectorSpan ℝ P) := by
      refine Fintype.linearIndependent_iff.mpr fun c hc => hcon c ?_
      simpa using congrArg Subtype.val hc
    have := hli.fintype_card_le_finrank
    omega
  -- signs
  let z : α → α ⊕ α := fun i => if 0 ≤ c i then .inl i else .inr i
  have hz : ∀ i, |c i| • p (z i) = c i • p (.inl i) := fun i => by
    by_cases hi : 0 ≤ c i
    · simp only [z, ite_eq_left hi, abs_of_nonneg hi]
    · have : p (.inr i) = -p (.inl i) := hswap (.inl i)
      simp only [z, ite_eq_right hi, abs_of_neg (not_le.mp hi), this, smul_neg, neg_smul, neg_neg]
  have hz' : ∀ i j, z i ≠ (z j).swap := fun i j => by
    by_cases hi : 0 ≤ c i <;> by_cases hj : 0 ≤ c j <;> simp only [z, hi, hj, ite_true, ite_false]
    · simp
    · simpa using fun e : i = j => hj (e ▸ hi)
    · simpa using fun e : i = j => hi (e ▸ hj)
    · simp
  have hzl : ∀ i j, z i = .inl j → i = j := fun i j => by
    by_cases hi : 0 ≤ c i <;> simp [z, hi]
  have hzr : ∀ i j, z i = .inr j → i = j := fun i j => by
    by_cases hi : 0 ≤ c i <;> simp [z, hi]
  have hsum : ∑ i, |c i| • p (z i) = 0 := by rw [← hc]; exact sum_congr rfl fun i _ => hz i
  refine ⟨fun i => |c i|, fun i => abs_nonneg _, fun h₀ => hi₀ (abs_eq_zero.mp (congrFun h₀ i₀)),
    fun I hI => ?_⟩
  rcases I.eq_empty_or_nonempty with rfl | hne
  · rw [sum_empty, compl_empty]
    exact sum_pos' (fun i _ => abs_nonneg _) ⟨i₀, mem_univ _, abs_pos.mpr hi₀⟩
  have hface : I.image z ∈ bierPre Δ hΔ := by
    refine mem_bierPre.mpr ⟨hne.image _, hΔ (fun i hi => ?_) hI,
      (hsd _).mp (hΔ (fun i hi => ?_) hI), disjoint_left.mpr fun i hi hi' => ?_⟩
    · obtain ⟨j, hj, he⟩ := mem_image.mp (mem_toLeft.mp hi)
      exact hzl j i he ▸ hj
    · obtain ⟨j, hj, he⟩ := mem_image.mp (mem_toRight.mp hi)
      exact hzr j i he ▸ hj
    · obtain ⟨j, -, he⟩ := mem_image.mp (mem_toLeft.mp hi)
      obtain ⟨j', -, he'⟩ := mem_image.mp (mem_toRight.mp hi')
      exact hz' j j' (by rw [he, he']; rfl)
  obtain ⟨g, hg₁, hg₂⟩ := hp.exists_dual _ hface
  have hg₃ : ∀ i, -1 < g (p (z i)) := fun i => by
    have := hg₂ (z i).swap (hv _) fun hcon => by
      obtain ⟨j, -, he⟩ := mem_image.mp hcon
      exact hz' j i he
    rw [hswap, map_neg] at this
    linarith
  have hsum' := congrArg g hsum
  rw [map_sum, map_zero, ← sum_add_sum_compl I] at hsum'
  simp only [map_smul, smul_eq_mul] at hsum'
  rw [sum_congr rfl fun i hi => by rw [hg₁ _ (mem_image_of_mem z hi), mul_one]] at hsum'
  by_contra hcon
  have h₁ : ∑ i ∈ Iᶜ, |c i| * (1 + g (p (z i))) ≤ 0 := by
    simp only [mul_add, mul_one, sum_add_distrib]
    linarith [not_lt.mp hcon]
  have hterm : ∀ i ∈ Iᶜ, 0 ≤ |c i| * (1 + g (p (z i))) := fun i _ =>
    mul_nonneg (abs_nonneg _) (by linarith [hg₃ i])
  have h₂ := (sum_eq_zero_iff_of_nonneg hterm).mp (le_antisymm h₁ (sum_nonneg hterm))
  have h₃ : ∀ i ∈ Iᶜ, |c i| = 0 := fun i hi =>
    (mul_eq_zero.mp (h₂ i hi)).resolve_right (by linarith [hg₃ i])
  rw [sum_eq_zero (s := Iᶜ) fun i hi => by rw [h₃ i hi, zero_mul], add_zero] at hsum'
  have h₄ := (sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg (c i)).mp hsum'
  refine hi₀ (abs_eq_zero.mp ?_)
  by_cases hi : i₀ ∈ I
  · exact h₄ i₀ hi
  · exact h₃ i₀ (mem_compl.mpr hi)

/-- **Proposition 3.4 of arXiv:2608.07233**, combinatorial form. Let `Δ = Δ*` contain all sets with
two elements. Let `C` and `D` be sets that contain neither `r` nor `l`, such that `C ∪ {r}`, the
complement of `C ∪ {l}`, `D ∪ {l}` and the complement of `D ∪ {r}` are faces of `Δ`. Then the Bier
sphere of `Δ` is not the boundary of a centrally symmetric polytope. -/
theorem not_isCsPolytopal_of_exchange (hsd : ∀ A, A ∈ Δ ↔ Aᶜ ∉ Δ)
    (hpair : ∀ i j, ({i, j} : Finset α) ∈ Δ) {r l : α} {C D : Finset α} (hrC : r ∉ C) (hlC : l ∉ C)
    (hrD : r ∉ D) (hlD : l ∉ D) (h₁ : insert r C ∈ Δ) (h₂ : (insert l C)ᶜ ∈ Δ)
    (h₃ : insert l D ∈ Δ) (h₄ : (insert r D)ᶜ ∈ Δ) : ¬ IsCsPolytopal (bierPre Δ hΔ) := by
  intro h
  have hrl : r ≠ l := fun he => (hsd _).mp h₁ (he ▸ h₂)
  have hα : 2 ≤ Fintype.card α := by
    rw [← card_pair hrl]
    exact card_le_univ _
  obtain ⟨c, -, -, hc⟩ := exists_weights hα hsd hpair h
  have e₁ := hc _ h₁
  have e₂ := hc _ h₂
  have e₃ := hc _ h₃
  have e₄ := hc _ h₄
  have t₁ := sum_add_sum_compl (insert r C) c
  have t₂ := sum_add_sum_compl (insert l C) c
  have t₃ := sum_add_sum_compl (insert l D) c
  have t₄ := sum_add_sum_compl (insert r D) c
  rw [compl_compl] at e₂ e₄
  rw [sum_insert hrC] at e₁ t₁
  rw [sum_insert hlC] at e₂ t₂
  rw [sum_insert hlD] at e₃ t₃
  rw [sum_insert hrD] at e₄ t₄
  linarith

/-- **Proposition 3.4 of arXiv:2608.07233.** Let `Δ = Δ*` be a complex on `n` vertices such that the
Bier sphere of `Δ` is cs `k`-neighborly for some `k` with `2 ≤ k ≤ n`. Let `C` and `D` be sets that
contain neither `r` nor `l`, such that `C ∪ {r}`, the complement of `C ∪ {l}`, `D ∪ {l}` and the
complement of `D ∪ {r}` are faces of `Δ`. Then the Bier sphere of `Δ` is not cs-polytopal.

For `|C| = |D| = (n - 2) / 2`, `n` even, and `k ≤ (n - 2) / 2` this is the statement in the paper.
The proof does not use the number of elements of `C` and `D`. -/
theorem not_isCsPolytopal_of_isCsNeighborly (hsd : ∀ A, A ∈ Δ ↔ Aᶜ ∉ Δ) {ι : α ⊕ α → α ⊕ α} {k : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ Fintype.card α) (hcs : IsCsNeighborly (bierPre Δ hΔ) ι k)
    {r l : α} {C D : Finset α} (hrC : r ∉ C) (hlC : l ∉ C)
    (hrD : r ∉ D) (hlD : l ∉ D) (h₁ : insert r C ∈ Δ) (h₂ : (insert l C)ᶜ ∈ Δ)
    (h₃ : insert l D ∈ Δ) (h₄ : (insert r D)ᶜ ∈ Δ) : ¬ IsCsPolytopal (bierPre Δ hΔ) := by
  have hsing : ∀ i, ({i} : Finset α) ∈ Δ := fun i => by
    by_cases hi : i ∈ insert l C
    · rcases mem_insert.mp hi with rfl | hi
      · exact hΔ (singleton_subset_iff.mpr (mem_insert_self _ _)) h₃
      · exact hΔ (singleton_subset_iff.mpr (mem_insert_of_mem hi)) h₁
    · exact hΔ (singleton_subset_iff.mpr (mem_compl.mpr hi)) h₂
  have hv := vertices_bierPre_eq_univ (hΔ := hΔ) hsd hsing
  rw [hcs.eq_swap hv hk hkn] at hcs
  refine not_isCsPolytopal_of_exchange hsd (fun i j => ?_) hrC hlC hrD hlD h₁ h₂ h₃ h₄
  refine (map_inl_mem_bierPre.mp (hcs.mem_of_card_le (σ := ({i, j} : Finset α).map .inl) ?_
    (by simp) (fun v _ => hv ▸ Set.mem_univ v) (fun v hv => ?_) ?_)).2.1
  · rw [ncard_vertices_eq hv]
    omega
  · obtain ⟨j, -, rfl⟩ := mem_map.mp hv
    simp
  · rw [card_map]
    exact card_le_two.trans hk

end TopComb.BierSymmetry
