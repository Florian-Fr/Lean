module

public import NeuralCodes.GoodCover
public import NeuralCodes.Mandatory
public import NeuralCodes.OrderComplex

/-!
# Theorem 3.13: locally good codes are good-cover codes

For a nonempty set `σ` of neurons, let `R_σ ⊆ ℝ^n` be the open convex region where `σ` is a
superlevel set of the positive part of `x`: `x_k > 0` and `x_k > x_j` for `k ∈ σ`, `j ∉ σ`. Two such
regions meet only if their sets are nested, and a chain of sets has a common point. Put
`U_i = ⋃ {R_σ | σ ∈ C, i ∈ σ}` and `X = ⋃ {R_σ | σ ∈ C}` (with `R_∅ = ℝ^n`). The codeword of a point
is the largest codeword whose region contains it, so these sets realize `C`.

For `τ ≠ ∅`, `U_τ` is the union of the regions `R_σ`, `σ ∈ Γ_τ = {σ ∈ C | τ ⊆ σ}`. They form a good
open cover of `U_τ` (intersections are convex) whose nerve is the order complex of `Γ_τ`. If `C`
contains its mandatory faces, that order complex is contractible
(`NeuralCodes.contractibleSpace_oc_superCodewords`), hence so is `U_τ` by the nerve theorem.

The formal proof uses the superlevel regions; for `{123, 1, ∅}` the cover of Proposition 3.10(2)
is not good (`NeuralCodes.proposition_3_10_two_code310`). The superlevel regions are the open
stars of the barycenters `b_σ` in the barycentric subdivision of the simplex, as in Proposition
3.2.

## Main results

* `NeuralCodes.goodRealization`: the realization of `C` by the sets `U_i`.
* `NeuralCodes.Code.ContainsMandatory.isGoodCover`: a code containing its mandatory faces is a
  good-cover code.
* `NeuralCodes.theorem_3_13`: a code is locally good if and only if it is a good-cover code.
-/

@[expose] public section

noncomputable section

open Set PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TopComb.Nerve

namespace NeuralCodes

variable {n : ℕ}

/-! ### Superlevel regions -/

/-- The region where `σ` is a superlevel set of the positive part of `x`: `0 < x_k` and
`x_j < x_k` for `k ∈ σ`, `j ∉ σ`. -/
def region (σ : Finset (Fin n)) : Set (E n) :=
  ⋂ k ∈ σ, ({x | 0 < x k} ∩ ⋂ j ∈ Finset.univ \ σ, {x | x j < x k})

theorem mem_region {σ : Finset (Fin n)} {x : E n} :
    x ∈ region σ ↔ ∀ k ∈ σ, 0 < x k ∧ ∀ j, j ∉ σ → x j < x k := by
  simp only [region, mem_iInter₂, mem_inter_iff, mem_ofPred_eq, Finset.mem_sdiff,
    Finset.mem_univ, true_and]

theorem isOpen_region (σ : Finset (Fin n)) : IsOpen (region σ) :=
  isOpen_biInter_finset fun _ _ => (isOpen_lt continuous_const (by fun_prop)).inter
    (isOpen_biInter_finset fun _ _ => isOpen_lt (by fun_prop) (by fun_prop))

theorem convex_region (σ : Finset (Fin n)) : Convex ℝ (region σ) := by
  intro x hx y hy a b ha hb hab
  rw [mem_region] at hx hy ⊢
  intro k hk
  obtain ⟨hx0, hxj⟩ := hx k hk
  obtain ⟨hy0, hyj⟩ := hy k hk
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hab' : 0 < a ∨ 0 < b := by
    by_contra h
    rw [not_or, not_lt, not_lt] at h
    linarith
  refine ⟨?_, fun j hj => ?_⟩
  · rcases hab' with h | h
    · nlinarith [mul_pos h hx0, mul_nonneg hb hy0.le]
    · nlinarith [mul_pos h hy0, mul_nonneg ha hx0.le]
  · have h1 := sub_pos.mpr (hxj j hj)
    have h2 := sub_pos.mpr (hyj j hj)
    rcases hab' with h | h
    · nlinarith [mul_pos h h1, mul_nonneg hb h2.le]
    · nlinarith [mul_pos h h2, mul_nonneg ha h1.le]

/-- Two regions meet only if their sets are nested. -/
theorem subset_or_subset_of_mem_region {σ ρ : Finset (Fin n)} {x : E n} (hσ : x ∈ region σ)
    (hρ : x ∈ region ρ) : σ ⊆ ρ ∨ ρ ⊆ σ := by
  by_contra h
  rw [not_or, Finset.not_subset, Finset.not_subset] at h
  obtain ⟨⟨a, haσ, haρ⟩, ⟨b, hbρ, hbσ⟩⟩ := h
  have h1 := ((mem_region.mp hσ) a haσ).2 b hbσ
  have h2 := ((mem_region.mp hρ) b hbρ).2 a haρ
  linarith

/-- The indicator point of `σ`. -/
def indicator (σ : Finset (Fin n)) : E n :=
  WithLp.toLp 2 fun k => if k ∈ σ then (1 : ℝ) else 0

theorem indicator_mem_region (σ : Finset (Fin n)) : indicator σ ∈ region σ := by
  rw [mem_region]
  intro k hk
  simp only [indicator, PiLp.toLp_apply, hk, ite_true]
  exact ⟨one_pos, fun j hj => by simp [hj]⟩

/-- The indicator point of `σ` lies in no other region of a nonempty set. -/
theorem eq_of_indicator_mem_region {σ ρ : Finset (Fin n)} (hρ : ρ.Nonempty)
    (h : indicator σ ∈ region ρ) : ρ = σ := by
  rw [mem_region] at h
  have hρσ : ρ ⊆ σ := by
    intro k hk
    by_contra hkσ
    have := (h k hk).1
    simp [indicator, hkσ] at this
  refine Finset.Subset.antisymm hρσ fun j hjσ => ?_
  by_contra hjρ
  obtain ⟨k, hk⟩ := hρ
  have := (h k hk).2 j hjρ
  simp [indicator, hjσ, hρσ hk] at this

/-- The point of a chain of sets: its `k`-th coordinate counts the sets containing `k`. -/
def chainPoint (ρs : Finset (Finset (Fin n))) : E n :=
  WithLp.toLp 2 fun k => ((ρs.filter (k ∈ ·)).card : ℝ)

/-- A chain of sets has a common point in its regions. -/
theorem chainPoint_mem_region {ρs : Finset (Finset (Fin n))}
    (hch : ∀ p ∈ ρs, ∀ q ∈ ρs, p ⊆ q ∨ q ⊆ p) {σ : Finset (Fin n)} (hσ : σ ∈ ρs) :
    chainPoint ρs ∈ region σ := by
  rw [mem_region]
  intro k hk
  simp only [chainPoint, PiLp.toLp_apply]
  refine ⟨Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨σ, Finset.mem_filter.mpr ⟨hσ, hk⟩⟩),
    fun j hj => Nat.cast_lt.mpr (Finset.card_lt_card ?_)⟩
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun ρ hρ => ?_, fun heq => ?_⟩
  · obtain ⟨hρs, hjρ⟩ := Finset.mem_filter.mp hρ
    refine Finset.mem_filter.mpr ⟨hρs, ?_⟩
    rcases hch σ hσ ρ hρs with h | h
    · exact h hk
    · exact (hj (h hjρ)).elim
  · have : σ ∈ ρs.filter (j ∈ ·) := by rw [heq]; exact Finset.mem_filter.mpr ⟨hσ, hk⟩
    exact hj (Finset.mem_filter.mp this).2

/-! ### The realization -/

variable (C : Code n)

/-- `U_i`: the union of the regions of the codewords containing `i`. -/
def goodU (i : Fin n) : Set (E n) :=
  ⋃ σ ∈ C, ⋃ (_ : i ∈ σ), region σ

variable {C}

theorem mem_goodU {i : Fin n} {x : E n} : x ∈ goodU C i ↔ ∃ σ ∈ C, i ∈ σ ∧ x ∈ region σ := by
  simp only [goodU, mem_iUnion, exists_prop]

theorem isOpen_goodU (i : Fin n) : IsOpen (goodU C i) :=
  isOpen_biUnion fun σ _ => isOpen_iUnion fun _ => isOpen_region σ

/-- The codewords whose region contains `x` have a largest element, if any. -/
theorem exists_top_codeword {x : E n} {σ : Finset (Fin n)} (hσ : σ ∈ C) (hx : x ∈ region σ) :
    ∃ M ∈ C, x ∈ region M ∧ ∀ ρ ∈ C, x ∈ region ρ → ρ ⊆ M := by
  classical
  let F := C.filter fun ρ => x ∈ region ρ
  obtain ⟨M, hM⟩ := Finset.exists_maximal (s := F) ⟨σ, Finset.mem_filter.mpr ⟨hσ, hx⟩⟩
  obtain ⟨hMC, hMx⟩ := Finset.mem_filter.mp hM.prop
  refine ⟨M, hMC, hMx, fun ρ hρ hρx => ?_⟩
  rcases subset_or_subset_of_mem_region hρx hMx with h | h
  · exact h
  · exact hM.2 (Finset.mem_filter.mpr ⟨hρ, hρx⟩) h

/-- The codeword of a point is the largest codeword whose region contains it. -/
theorem setOf_mem_goodU_eq {x : E n} {M : Finset (Fin n)} (hM : M ∈ C) (hMx : x ∈ region M)
    (htop : ∀ ρ ∈ C, x ∈ region ρ → ρ ⊆ M) : {i | x ∈ goodU C i} = (M : Set (Fin n)) := by
  ext i
  simp only [mem_ofPred_eq, mem_goodU, Finset.mem_coe]
  exact ⟨fun ⟨ρ, hρ, hiρ, hρx⟩ => htop ρ hρ hρx hiρ, fun hi => ⟨M, hM, hi, hMx⟩⟩

variable (C) in
/-- The realization of `C` by superlevel regions in `ℝ^n`. -/
def goodRealization : Realization C n where
  X := ⋃ σ ∈ C, region σ
  U := goodU C
  subset i := iUnion₂_mono fun σ _ => iUnion_subset fun _ => subset_rfl
  code σ := by
    constructor
    · intro hσ
      rcases σ.eq_empty_or_nonempty with rfl | hne
      · refine ⟨0, mem_iUnion₂.mpr ⟨∅, hσ, by simp [mem_region]⟩, ?_⟩
        ext i
        simp only [mem_ofPred_eq, mem_goodU, Finset.coe_empty, mem_empty_iff_false, iff_false]
        rintro ⟨ρ, -, hiρ, hρ⟩
        have := ((mem_region.mp hρ) i hiρ).1
        simp at this
      · refine ⟨indicator σ, mem_iUnion₂.mpr ⟨σ, hσ, indicator_mem_region σ⟩, ?_⟩
        refine setOf_mem_goodU_eq hσ (indicator_mem_region σ) fun ρ _ hρ => ?_
        rcases ρ.eq_empty_or_nonempty with rfl | hρne
        · exact Finset.empty_subset σ
        · exact (eq_of_indicator_mem_region hρne hρ).le
    · rintro ⟨x, hx, hxσ⟩
      obtain ⟨σ', hσ', hxσ'⟩ := mem_iUnion₂.mp hx
      obtain ⟨M, hM, hMx, htop⟩ := exists_top_codeword hσ' hxσ'
      rw [setOf_mem_goodU_eq hM hMx htop] at hxσ
      rwa [← Finset.coe_injective hxσ]

/-- For nonempty `τ`, `U_τ` is the union of the regions of the codewords containing `τ`. -/
theorem iInter_goodU_eq {τ : Finset (Fin n)} (hτ : τ.Nonempty) :
    ⋂ i ∈ τ, goodU C i = ⋃ σ ∈ superCodewords C τ, region σ := by
  ext x
  simp only [mem_iInter₂, mem_iUnion₂, mem_goodU]
  constructor
  · intro h
    obtain ⟨i₀, hi₀⟩ := hτ
    obtain ⟨σ, hσ, -, hσx⟩ := h i₀ hi₀
    obtain ⟨M, hM, hMx, htop⟩ := exists_top_codeword hσ hσx
    refine ⟨M, ⟨hM, fun i hi => ?_⟩, hMx⟩
    obtain ⟨ρ, hρ, hiρ, hρx⟩ := h i hi
    exact htop ρ hρ hρx hiρ
  · rintro ⟨σ, ⟨hσ, hτσ⟩, hσx⟩ i hi
    exact ⟨σ, hσ, hτσ hi, hσx⟩

/-! ### The cover of `U_τ` by regions -/

section Cover

variable (C) (τ : Finset (Fin n))

/-- The union of the regions of the codewords containing `τ`. -/
abbrev regionUnion : Set (E n) := ⋃ σ ∈ superCodewords C τ, region σ

/-- The cover of `regionUnion C τ` by the regions of the codewords containing `τ`. -/
def regionCover : superCodewords C τ → Set (regionUnion C τ) :=
  fun σ => {y | (y : E n) ∈ region σ.1}

theorem regionCover_nonempty (hτ : τ.Nonempty) (σ : superCodewords C τ) :
    (regionCover C τ σ).Nonempty := by
  have hσne : σ.1.Nonempty := hτ.mono σ.2.2
  exact ⟨⟨indicator σ.1, mem_iUnion₂.mpr ⟨σ.1, σ.2, indicator_mem_region _⟩⟩,
    indicator_mem_region _⟩

theorem mem_iInter_regionCover (ρ : Finset (superCodewords C τ)) (y : regionUnion C τ) :
    y ∈ ⋂ σ ∈ ρ, regionCover C τ σ ↔ (y : E n) ∈ ⋂ σ ∈ ρ, region σ.1 := by
  simp only [mem_iInter₂, regionCover, mem_ofPred_eq]

theorem map_nerve_regionCover (hτ : τ.Nonempty) :
    (AbstractSimplicialComplex.nerve (regionCover C τ)
        (regionCover_nonempty C τ hτ)).toPreAbstractSimplicialComplex.map
        (Function.Embedding.subtype (· ∈ superCodewords C τ)) =
      oc (superCodewords C τ) := by
  classical
  refine SetLike.ext fun ρ' => ?_
  rw [mem_map_iff, mem_fullSub_orderComplex]
  simp only [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.mem_nerve_iff, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨ρ, ⟨hne, y, hy⟩, rfl⟩
    rw [mem_iInter_regionCover, mem_iInter₂] at hy
    refine ⟨hne.image _, fun p hp q hq => ?_, fun p hp => ?_⟩
    · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨σ', hσ', rfl⟩ := Finset.mem_image.mp hq
      exact subset_or_subset_of_mem_region (hy σ hσ) (hy σ' hσ')
    · obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hp
      exact σ.2
  · rintro ⟨hne, hch, hS⟩
    have himg : (ρ'.subtype (· ∈ superCodewords C τ)).image Subtype.val = ρ' := by
      have h := Finset.subtype_map_of_mem hS
      rwa [Finset.map_eq_image, Function.Embedding.coe_subtype] at h
    obtain ⟨σ₀, hσ₀⟩ := hne
    have hpt : chainPoint ρ' ∈ regionUnion C τ :=
      mem_iUnion₂.mpr ⟨σ₀, hS σ₀ hσ₀, chainPoint_mem_region hch hσ₀⟩
    refine ⟨ρ'.subtype _, ⟨?_, ⟨chainPoint ρ', hpt⟩, ?_⟩, himg⟩
    · rw [← Finset.image_nonempty (f := (Subtype.val : superCodewords C τ → Finset (Fin n))),
        himg]
      exact ⟨σ₀, hσ₀⟩
    · rw [mem_iInter_regionCover, mem_iInter₂]
      intro σ hσ
      exact chainPoint_mem_region hch (Finset.mem_subtype.mp hσ)

/-- **The union of the regions above `τ` is contractible** if `C` contains its mandatory faces. -/
theorem contractibleSpace_regionUnion (hC : C.ContainsMandatory) (hτ : τ.Nonempty)
    (hne : (regionUnion C τ).Nonempty) : ContractibleSpace (regionUnion C τ) := by
  classical
  have hτΔ : τ ∈ C.complex := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨σ, ⟨hσ, hτσ⟩, -⟩ := mem_iUnion₂.mp hx
    exact Code.mem_complex.mpr ⟨hτ, σ, hσ, hτσ⟩
  have hU := regionCover_nonempty C τ hτ
  have hopen : ∀ σ, IsOpen (regionCover C τ σ) :=
    fun σ => (isOpen_region σ.1).preimage continuous_subtype_val
  have hcover : ⋃ σ, regionCover C τ σ = univ := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨σ, hσ, hyσ⟩ := mem_iUnion₂.mp y.2
    exact mem_iUnion.mpr ⟨⟨σ, hσ⟩, hyσ⟩
  have hgood : ∀ ρ : Finset (superCodewords C τ), ρ.Nonempty →
      (⋂ σ ∈ ρ, regionCover C τ σ).Nonempty →
        ContractibleSpace ↥(⋂ σ ∈ ρ, regionCover C τ σ) := by
    intro ρ hρ ⟨y, hy⟩
    obtain ⟨σ₀, hσ₀⟩ := hρ
    have hB : (⋂ σ ∈ ρ, region σ.1) ⊆ regionUnion C τ := fun x hx =>
      mem_iUnion₂.mpr ⟨σ₀.1, σ₀.2, mem_iInter₂.mp hx σ₀ hσ₀⟩
    have hconv : Convex ℝ (⋂ σ ∈ ρ, region σ.1) :=
      convex_iInter₂ fun σ _ => convex_region σ.1
    have hBne : (⋂ σ ∈ ρ, region σ.1).Nonempty :=
      ⟨(y : E n), (mem_iInter_regionCover C τ ρ y).mp hy⟩
    have : ContractibleSpace ↥(⋂ σ ∈ ρ, region σ.1) := hconv.contractibleSpace hBne
    exact (subtypeSubtypeHomeomorph _ hB (mem_iInter_regionCover C τ ρ)).contractibleSpace
  obtain ⟨e⟩ := AbstractSimplicialComplex.nerveHomotopyEquiv_of_pseudoMetric
    (regionCover C τ) hopen hU hcover hgood
  have : ContractibleSpace (Poly (oc (superCodewords C τ))) :=
    contractibleSpace_oc_superCodewords hC τ hτΔ
  let N := (AbstractSimplicialComplex.nerve (regionCover C τ) hU).toPreAbstractSimplicialComplex
  let e₁ : Poly N ≃ₜ Poly (N.map (Function.Embedding.subtype (· ∈ superCodewords C τ))) :=
    TopComb.Nerve.relabelHomeomorph N (Function.Embedding.subtype (· ∈ superCodewords C τ))
  let e₂ : Poly (N.map (Function.Embedding.subtype (· ∈ superCodewords C τ))) ≃ₜ
      Poly (oc (superCodewords C τ)) :=
    congrHomeomorph (map_nerve_regionCover C τ hτ)
  have hpoly : ContractibleSpace (Poly N) := (e₁.trans e₂).contractibleSpace
  have hreal :
      ContractibleSpace (AbstractSimplicialComplex.nerve (regionCover C τ) hU).Realization :=
    (TopComb.Nerve.realizationHomeomorph _).contractibleSpace
  exact e.contractibleSpace

end Cover

/-- **A code containing its mandatory faces is a good-cover code**, realized by superlevel regions
in `ℝ^n`. -/
theorem Code.ContainsMandatory.isGoodCover (hC : C.ContainsMandatory) : C.IsGoodCover := by
  refine ⟨n, goodRealization C, isOpen_goodU, fun τ hτ hne => ?_⟩
  change ContractibleSpace ↥(⋂ i ∈ τ, goodU C i)
  change (⋂ i ∈ τ, goodU C i).Nonempty at hne
  rw [iInter_goodU_eq hτ] at hne ⊢
  exact contractibleSpace_regionUnion C τ hC hτ hne

/-- **Theorem 3.13.** A code is locally good if and only if it is a good-cover code. -/
theorem theorem_3_13 : C.LocallyGood ↔ C.IsGoodCover :=
  ⟨fun h => (proposition_2_18.mp h).isGoodCover, Code.IsGoodCover.locallyGood⟩

end NeuralCodes
