import SphericalRips.RipsPentAdm

/-!
# Pair-covering sets

Manuscript, Section `sec:attachments`, §"Pair-covering sets". Let `n ≥ 1`. A finite set `X ⊂ S^n`
of diameter less than `ζ_{n-1}` is *pair-covering* if every two of its points lie in a common
positive basis contained in `X`. For `k ≥ 1`, the condition that a set contains no pair-covering
subset of `k` points is admissible: it is inherited by subsets, and on labeled tuples with full
positive span it is open and closed, because the list of positive bases among the labels is
locally constant (Lemma `lem:band`(2)) and a positive basis has distinct points.

* `PairCovering X`: every two distinct points of `X` lie in a positive basis `B ⊆ X` (positive
  bases in the sense of §`subsec:dependences`, `IsPosBasis`).
* `NoPairCov k P`: no `k`-point subset of `P` is pair-covering.
* `PairCovLab x L`: the labeled form, for a set `L` of labels of a tuple `x`;
  `pairCovLab_iff_image` compares it with `PairCovering (L.image x)` in the band, and
  `not_noPairCov_iff` expresses `¬ NoPairCov k` of the points of a tuple by labels.
* `cAdm_noPairCov`, `hereditary_noPairCov`: the admissibility of `NoPairCov k`; `cAdm_and`,
  `hereditary_and`: conjunctions of admissible conditions are admissible.
* `pairCovering_map`: pair-covering sets are preserved by linear isometries.
* `isPosBasis_of_pos_dep`: in the band, `d + 1` labels carrying a dependence with positive
  coefficients form a positive basis.
-/

noncomputable section

open Finset Real Topology Filter
open scoped RealInnerProductSpace

namespace SphericalRips.Law

/-! ## Definitions -/

section Defs

variable {m : ℕ}

/-- **Pair-covering sets** (manuscript, §"Pair-covering sets"): every two distinct points of `X`
lie in a common positive basis contained in `X`. -/
def PairCovering (X : Finset (Eu m)) : Prop :=
  ∀ u ∈ X, ∀ v ∈ X, u ≠ v → ∃ B ⊆ X, IsPosBasis (id : Eu m → Eu m) B ∧ u ∈ B ∧ v ∈ B

/-- The condition that a finite set contains no pair-covering subset of `k` points. -/
def NoPairCov (k : ℕ) (P : Finset (Eu m)) : Prop :=
  ∀ T ⊆ P, T.card = k → ¬ PairCovering T

/-- The labeled form of pair-covering: every two distinct labels of `L` lie in a common positive
basis of labels contained in `L`. -/
def PairCovLab {ι : Type*} [DecidableEq ι] (x : ι → Eu m) (L : Finset ι) : Prop :=
  ∀ i ∈ L, ∀ j ∈ L, i ≠ j → ∃ B ⊆ L, IsPosBasis x B ∧ i ∈ B ∧ j ∈ B

end Defs

/-! ## Labels and points -/

section Labels

variable {m : ℕ} {ι : Type*} [DecidableEq ι] {x : ι → Eu m}

/-- Labels that are pair-covered carry distinct points. -/
theorem PairCovLab.injOn {L : Finset ι} (h : PairCovLab x L) : Set.InjOn x L := by
  intro i hi j hj hij
  by_contra hne
  obtain ⟨B, -, hB, hiB, hjB⟩ := h i hi j hj hne
  exact hne (hB.injOn hiB hjB hij)

/-- Every subset of the points of a tuple is the image of a set of labels on which the tuple is
injective. -/
theorem exists_labels [Fintype ι] {T : Finset (Eu m)} (hT : T ⊆ univ.image x) :
    ∃ L : Finset ι, L.image x = T ∧ Set.InjOn x L := by
  have hs : ∀ v : T, ∃ i, x i = v := fun v => by
    obtain ⟨i, -, hi⟩ := mem_image.mp (hT v.2); exact ⟨i, hi⟩
  choose s hs using hs
  refine ⟨univ.image s, ?_, ?_⟩
  · ext v
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, ⟨w, rfl⟩, rfl⟩; rw [hs w]; exact w.2
    · intro hv; exact ⟨s ⟨v, hv⟩, ⟨⟨v, hv⟩, rfl⟩, hs _⟩
  · intro i hi j hj hij
    obtain ⟨w, -, rfl⟩ := mem_image.mp (mem_coe.mp hi)
    obtain ⟨w', -, rfl⟩ := mem_image.mp (mem_coe.mp hj)
    rw [hs w, hs w'] at hij
    rw [Subtype.ext hij]

/-- **Labels and points.** In the band, for a set `L` of labels on which `x` is injective, `L` is
pair-covered among the labels exactly when its set of points is pair-covering. -/
theorem pairCovLab_iff_image {L : Finset ι} (hN : NoSmall x L)
    (hN' : NoSmall (id : Eu m → Eu m) (L.image x)) (hinj : Set.InjOn x L) :
    PairCovLab x L ↔ PairCovering (L.image x) := by
  constructor
  · intro h u hu v hv huv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    have hij : i ≠ j := fun e => huv (by rw [e])
    obtain ⟨B, hBL, hB, hiB, hjB⟩ := h i hi j hj hij
    refine ⟨B.image x, image_subset_image hBL, ?_, mem_image_of_mem x hiB,
      mem_image_of_mem x hjB⟩
    exact (isPosBasis_iff_image hN hN' hBL (image_subset_image hBL) (hinj.mono hBL)).mp hB
  · intro h i hi j hj hij
    have hxij : x i ≠ x j := fun e => hij (hinj hi hj e)
    obtain ⟨B', hB'L, hB', hiB', hjB'⟩ :=
      h (x i) (mem_image_of_mem x hi) (x j) (mem_image_of_mem x hj) hxij
    set B := L.filter (fun l => x l ∈ B') with hB
    have hBL : B ⊆ L := filter_subset _ _
    have hBim : B.image x = B' := by
      ext v
      simp only [hB, mem_image, mem_filter]
      constructor
      · rintro ⟨l, ⟨-, hl⟩, rfl⟩; exact hl
      · intro hv
        obtain ⟨l, hl, rfl⟩ := mem_image.mp (hB'L hv)
        exact ⟨l, ⟨hl, hv⟩, rfl⟩
    refine ⟨B, hBL, ?_, mem_filter.mpr ⟨hi, hiB'⟩, mem_filter.mpr ⟨hj, hjB'⟩⟩
    rw [isPosBasis_iff_image hN hN' hBL (image_subset_image hBL) (hinj.mono hBL), hBim]
    exact hB'

/-- In the band, `¬ NoPairCov k` of the points of a tuple is the existence of `k` labels that are
pair-covered. -/
theorem not_noPairCov_iff [Fintype ι] {k : ℕ} (hN : NoSmall x univ)
    (hN' : NoSmall (id : Eu m → Eu m) (univ.image x)) :
    ¬ NoPairCov k (univ.image x) ↔ ∃ L : Finset ι, L.card = k ∧ PairCovLab x L := by
  constructor
  · intro h
    simp only [NoPairCov, not_forall, not_not] at h
    obtain ⟨T, hT, hTk, hTpc⟩ := h
    obtain ⟨L, hLT, hinj⟩ := exists_labels hT
    refine ⟨L, ?_, ?_⟩
    · rw [← hTk, ← hLT, card_image_of_injOn hinj]
    · rw [pairCovLab_iff_image (noSmall_mono hN (subset_univ L))
        (noSmall_mono hN' (image_subset_image (subset_univ L))) hinj, hLT]
      exact hTpc
  · rintro ⟨L, hLk, hL⟩ hno
    have hinj := hL.injOn
    refine hno (L.image x) (image_subset_image (subset_univ L))
      (by rw [card_image_of_injOn hinj, hLk]) ?_
    exact (pairCovLab_iff_image (noSmall_mono hN (subset_univ L))
      (noSmall_mono hN' (image_subset_image (subset_univ L))) hinj).mp hL

omit [DecidableEq ι] in
/-- Pair-covering of labels depends only on the list of positive bases. -/
theorem pairCovLab_congr [Fintype ι] [DecidableEq ι] {y : ι → Eu m}
    (h : posBasesOf x = posBasesOf y) (L : Finset ι) : PairCovLab x L ↔ PairCovLab y L := by
  have hB : ∀ B, IsPosBasis x B ↔ IsPosBasis y B := fun B => by
    rw [← mem_posBasesOf, h, mem_posBasesOf]
  simp only [PairCovLab, hB]

end Labels

/-! ## Admissibility -/

section Adm

variable {m N : ℕ} {α : ℝ}

/-- `NoPairCov k` is inherited by subsets. -/
theorem hereditary_noPairCov (k : ℕ) : Hereditary (NoPairCov (m := m) k) :=
  fun _ _ hST hT U hUS hU => hT U (hUS.trans hST) hU

/-- `NoPairCov k` of the points of a band tuple is locally constant along the band. -/
theorem eventually_noPairCov_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (hα : BandParam m α)
    {x : ι → Eu m} (hx : x ∈ bandTup m ι α) (k : ℕ) :
    ∀ᶠ y in 𝓝 x, y ∈ bandTup m ι α →
      (NoPairCov k (univ.image y) ↔ NoPairCov k (univ.image x)) := by
  filter_upwards [eventually_posBases_eq (hα.noSmall hx univ)] with y hy hyb
  rw [← not_iff_not, not_noPairCov_iff (hα.noSmall hyb univ) (noSmall_image_of_mem_bandTup hα hyb),
    not_noPairCov_iff (hα.noSmall hx univ) (noSmall_image_of_mem_bandTup hα hx)]
  simp only [pairCovLab_congr hy]

/-- **`NoPairCov k` is admissible** (manuscript, §"Pair-covering sets"): among the labeled
`N`-tuples with pair bound `-α` in the band and full positive span, those whose points contain no
pair-covering `k`-subset form an open and closed set. -/
theorem cAdm_noPairCov (hα : BandParam m α) (k : ℕ) : CAdm m N α (NoPairCov k) :=
  cAdm_of_eventually hα fun _ hx _ => eventually_noPairCov_iff hα hx k

/-- Conjunctions of admissible conditions are admissible. -/
theorem cAdm_and {C C' : Finset (Eu m) → Prop} (hC : CAdm m N α C) (hC' : CAdm m N α C') :
    CAdm m N α fun P => C P ∧ C' P := by
  have : {x : bandTup m (Fin N) α |
      FullPosSpan (x : Fin N → Eu m) ∧ (C (univ.image (x : Fin N → Eu m)) ∧
        C' (univ.image (x : Fin N → Eu m)))} =
      {x : bandTup m (Fin N) α |
        FullPosSpan (x : Fin N → Eu m) ∧ C (univ.image (x : Fin N → Eu m))} ∩
      {x : bandTup m (Fin N) α |
        FullPosSpan (x : Fin N → Eu m) ∧ C' (univ.image (x : Fin N → Eu m))} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]; tauto
  unfold CAdm
  rw [this]
  exact hC.inter hC'

/-- Conjunctions of hereditary conditions are hereditary. -/
theorem hereditary_and {C C' : Finset (Eu m) → Prop} (hC : Hereditary C) (hC' : Hereditary C') :
    Hereditary fun P => C P ∧ C' P :=
  fun S T hST hT => ⟨hC S T hST hT.1, hC' S T hST hT.2⟩

end Adm

/-! ## Positive bases from positive dependences, and invariance -/

section Dep

variable {m : ℕ} {ι : Type*} [DecidableEq ι] {x : ι → Eu m}

/-- **Positive bases from positive dependences.** In the band, `m + 1` labels carrying a linear
dependence with positive coefficients form a positive basis. -/
theorem isPosBasis_of_pos_dep {S B : Finset ι} (hN : NoSmall x S) (hBS : B ⊆ S)
    (hc : B.card = m + 1) (c : ι → ℝ) (hpos : ∀ i ∈ B, 0 < c i)
    (hsum : ∑ i ∈ B, c i • x i = 0) : IsPosBasis x B := by
  rw [isPosBasis_iff_of_noSmall hN hBS]
  refine ⟨hc, ?_⟩
  have hne : B.Nonempty := by rw [← card_pos, hc]; omega
  set s := ∑ i ∈ B, c i with hs
  have hs0 : 0 < s := sum_pos hpos hne
  refine ⟨fun i => if i ∈ B then c i / s else 0, fun i => ?_, fun i hi => by simp [hi], ?_, ?_⟩
  · by_cases h : i ∈ B
    · simp only [h, ↓reduceIte]; exact div_nonneg (hpos i h).le hs0.le
    · simp [h]
  · rw [sum_congr rfl fun i hi => (show (if i ∈ B then c i / s else 0) = c i / s by
      simp only [hi, ↓reduceIte]), ← sum_div, div_self hs0.ne']
  · rw [sum_congr rfl fun i hi => (show (if i ∈ B then c i / s else 0) • x i = (1 / s) • (c i • x i)
      by simp only [hi, ↓reduceIte, smul_smul]; ring_nf), ← smul_sum, hsum, smul_zero]

omit [DecidableEq ι] in
/-- Linear isometries preserve positive bases (labeled form). -/
theorem isPosBasis_liso [DecidableEq ι] (L : Eu m →ₗᵢ[ℝ] Eu m) {B : Finset ι} :
    IsPosBasis (fun i => L (x i)) B ↔ IsPosBasis x B := by
  have hbal : ∀ {S : Finset ι} {p : ι → ℝ}, IsBal (fun i => L (x i)) S p ↔ IsBal x S p := by
    intro S p
    have h : ∑ i ∈ S, p i • L (x i) = L (∑ i ∈ S, p i • x i) := by simp [map_sum, map_smul]
    simp only [IsBal, h, map_eq_zero_iff L L.injective]
  have hdep : depSub (fun i => L (x i)) B = depSub x B := by
    ext δ
    have h : ∑ i ∈ B, δ i • L (x i) = L (∑ i ∈ B, δ i • x i) := by simp [map_sum, map_smul]
    change ((∀ i, i ∉ B → δ i = 0) ∧ ∑ i ∈ B, δ i = 0 ∧ ∑ i ∈ B, δ i • L (x i) = 0) ↔
      ((∀ i, i ∉ B → δ i = 0) ∧ ∑ i ∈ B, δ i = 0 ∧ ∑ i ∈ B, δ i • x i = 0)
    rw [h, map_eq_zero_iff L L.injective]
  simp only [IsPosBasis, hdep, hbal]

end Dep

section Map

variable {m : ℕ}

/-- **Pair-covering is invariant under linear isometries** (in the band). -/
theorem pairCovering_map (L : Eu m ≃ₗᵢ[ℝ] Eu m) {X : Finset (Eu m)} {α : ℝ}
    (hα : BandParam m α) (hunit : ∀ v ∈ X, ‖v‖ = 1)
    (hpair : ∀ v ∈ X, ∀ u ∈ X, v ≠ u → -α ≤ ⟪v, u⟫) :
    PairCovering (X.image L) ↔ PairCovering X := by
  have hN : NoSmall (id : Eu m → Eu m) X :=
    noSmall_of_pairBound (fun v hv => hunit v hv) hα.1 hα.2 fun v hv u hu h => hpair v hv u hu h
  have hNL : NoSmall (fun v => L v) X :=
    noSmall_of_pairBound (fun v hv => by rw [LinearIsometryEquiv.norm_map]; exact hunit v hv)
      hα.1 hα.2 fun v hv u hu h => by
        rw [LinearIsometryEquiv.inner_map_map]; exact hpair v hv u hu h
  have hN' : NoSmall (id : Eu m → Eu m) (X.image L) := by
    refine noSmall_of_pairBound (fun v hv => ?_) hα.1 hα.2 fun v hv u hu h => ?_
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
      rw [id, LinearIsometryEquiv.norm_map]; exact hunit w hw
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hu
      rw [id, id, LinearIsometryEquiv.inner_map_map]
      exact hpair w hw z hz fun e => h (by rw [e])
  have hinj : Set.InjOn (fun v => L v) X := fun v _ u _ e => L.injective e
  have key : PairCovLab (fun v => L v) X ↔ PairCovering (X.image L) :=
    pairCovLab_iff_image hNL hN' hinj
  have key' : PairCovLab (id : Eu m → Eu m) X ↔ PairCovering X := by
    rw [pairCovLab_iff_image hN (by rwa [image_id]) (Set.injOn_id _), image_id]
  rw [← key, ← key']
  simp only [PairCovLab]
  have hB : ∀ B : Finset (Eu m), IsPosBasis (fun v => L v) B ↔ IsPosBasis id B := fun B =>
    isPosBasis_liso (x := id) L.toLinearIsometry
  simp only [hB]

end Map

end SphericalRips.Law
