module

public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import TopComb.Arrangement.Zaslavsky.GeneralPosition

/-!
# General position and linear independence of affine forms

A finite family of affine forms `f i` on a vector space `V` of dimension `d` is in general position
(`AffineArrangement.IsGeneralPosition`) if and only if the linear parts of any `k ≤ d` of the forms
are linearly independent, and any `d + 1` of the forms are linearly independent in the space of all
affine forms. This turns general position into finitely many conditions of linear independence.

## Main results

* `AffineArrangement.isGeneralPosition_iff_linearIndepOn`: the criterion above.
* `AffineArrangement.isGeneralPosition_iff_of_card`: for at least `d` hyperplanes it suffices that
  any `d` of them have exactly one common point and any `d + 1` have none.
* `AffineArrangement.IsGeneralPosition.comp_injective`: subfamilies are in general position.
* `AffineArrangement.finite_setOf_not_isGeneralPosition`: if the forms `h i` are in general
  position, then so are the forms `s • f i + h i`, for all but finitely many numbers `s`.
* `AffineArrangement.exists_isGeneralPosition`: over an infinite field there are finite families in
  general position of every size.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 6.1.
-/

@[expose] public section

open Module Polynomial

namespace TopComb.AffineArrangement

variable {ι κ K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {f h : ι → V →ᵃ[K] K} {t : Finset ι} {x v : V}

theorem sum_smul_apply (s : Finset ι) (c : ι → K) (f : ι → V →ᵃ[K] K) (x : V) :
    (∑ i ∈ s, c i • f i) x = ∑ i ∈ s, c i * f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih, smul_apply,
      smul_eq_mul]

/-! ### Flats and the span of the linear parts -/

section Flats

variable [FiniteDimensional K V]

/-- The dimension of a flat that is not empty and the rank of the linear parts of its equations add
up to the dimension of the space. -/
theorem finrank_direction_flat_add (hx : x ∈ flat f ⊤ t) :
    finrank K (flat f ⊤ t).direction +
      finrank K (Submodule.span K ((fun i => (f i).linear) '' (t : Set ι))) = finrank K V := by
  have h1 : (flat f ⊤ t).direction =
      (Submodule.span K ((fun i => (f i).linear) '' (t : Set ι))).dualCoannihilator := by
    refine SetLike.coe_injective ?_
    rw [Submodule.coe_dualCoannihilator_span]
    ext v
    rw [SetLike.mem_coe, mem_direction_flat hx]
    simp
  rw [h1, add_comm]
  exact Subspace.finrank_add_finrank_dualCoannihilator_eq _

/-- A nonempty flat has codimension `#t` if and only if the linear parts of the forms are linearly
independent. -/
theorem linearIndepOn_iff_finrank_direction (hx : x ∈ flat f ⊤ t) :
    LinearIndepOn K (fun i => (f i).linear) (t : Set ι) ↔
      finrank K (flat f ⊤ t).direction + t.card = finrank K V := by
  have h1 := finrank_direction_flat_add hx
  have h2 : Set.range (fun i : (t : Set ι) => (f i).linear) =
      (fun i => (f i).linear) '' (t : Set ι) := by
    rw [Set.image_eq_range]
  rw [LinearIndepOn, linearIndependent_iff_card_eq_finrank_span, Set.finrank, h2]
  simp only [Finset.coe_sort_coe, Fintype.card_coe]
  omega

/-- Linearly independent linear forms take arbitrary values at a suitable vector. -/
theorem exists_forall_linear_eq {l : ι → Dual K V} (hl : LinearIndepOn K l (t : Set ι))
    (c : ι → K) : ∃ v, ∀ i ∈ t, l i v = c i := by
  let e : V →ₗ[K] t → K := LinearMap.pi fun i => l i
  have h1 : LinearMap.ker e = (Submodule.span K (l '' (t : Set ι))).dualCoannihilator := by
    refine SetLike.coe_injective ?_
    rw [Submodule.coe_dualCoannihilator_span]
    ext v
    simp [e, funext_iff]
  have h2 := Subspace.finrank_add_finrank_dualCoannihilator_eq (Submodule.span K (l '' (t : Set ι)))
  have h3 := e.finrank_range_add_finrank_ker
  have h4 : finrank K (Submodule.span K (l '' (t : Set ι))) = t.card := by
    have := linearIndependent_iff_card_eq_finrank_span.1 hl
    rw [Set.finrank, ← Set.image_eq_range] at this
    simpa using this.symm
  have h5 : LinearMap.range e = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [h1] at h3
    rw [finrank_fintype_fun_eq_card, Fintype.card_coe]
    omega
  obtain ⟨v, hv⟩ := LinearMap.range_eq_top.1 h5 fun i => c i
  exact ⟨v, fun i hi => congrFun hv ⟨i, hi⟩⟩

/-- Hyperplanes with linearly independent linear parts have a common point. -/
theorem flat_nonempty_of_linearIndepOn
    (ht : LinearIndepOn K (fun i => (f i).linear) (t : Set ι)) :
    (flat f ⊤ t : Set V).Nonempty := by
  obtain ⟨v, hv⟩ := exists_forall_linear_eq ht fun i => -f i 0
  refine ⟨v, mem_flat.2 ⟨AffineSubspace.mem_top K V v, fun i hi => ?_⟩⟩
  have h1 := linear_sub (f i) v 0
  rw [sub_zero, hv i hi] at h1
  linear_combination -h1

theorem linearIndepOn_card_le {l : ι → Dual K V} (hl : LinearIndepOn K l (t : Set ι)) :
    t.card ≤ finrank K V := by
  have := LinearIndependent.fintype_card_le_finrank hl
  rw [Subspace.dual_finrank_eq] at this
  simpa using this

/-- **General position** in terms of the linear parts of at most `dim V` forms. -/
theorem isGeneralPosition_iff : IsGeneralPosition f ↔
    (∀ t : Finset ι, t.card ≤ finrank K V →
      LinearIndepOn K (fun i => (f i).linear) (t : Set ι)) ∧
    ∀ t : Finset ι, finrank K V < t.card → ¬(flat f ⊤ t : Set V).Nonempty := by
  constructor
  · refine fun hf => ⟨fun t ht => ?_, fun t => (hf t).2⟩
    obtain ⟨⟨x, hx⟩, h2⟩ := (hf t).1 ht
    exact (linearIndepOn_iff_finrank_direction hx).2 h2
  · refine fun hf t => ⟨fun ht => ?_, hf.2 t⟩
    obtain ⟨x, hx⟩ := flat_nonempty_of_linearIndepOn (hf.1 t ht)
    exact ⟨⟨x, hx⟩, (linearIndepOn_iff_finrank_direction hx).1 (hf.1 t ht)⟩

/-- In general position the linear parts of at most `dim V` forms are linearly independent. -/
theorem IsGeneralPosition.linearIndepOn (hf : IsGeneralPosition f) (ht : t.card ≤ finrank K V) :
    LinearIndepOn K (fun i => (f i).linear) (t : Set ι) :=
  (isGeneralPosition_iff.1 hf).1 t ht

omit [FiniteDimensional K V] in
/-- In general position there are at most `dim V` of the hyperplanes through a point. -/
theorem IsGeneralPosition.card_le (hf : IsGeneralPosition f) (hx : x ∈ flat f ⊤ t) :
    t.card ≤ finrank K V := by
  by_contra h
  exact (hf t).2 (not_le.1 h) ⟨x, hx⟩

omit [FiniteDimensional K V] in
/-- In general position no hyperplane contains an intersection of other hyperplanes, if this
intersection is not empty. -/
theorem IsGeneralPosition.not_flat_le (hf : IsGeneralPosition f) (hx : x ∈ flat f ⊤ t) {i : ι}
    (hi : i ∉ t) : ¬flat f ⊤ t ≤ hyperplane (f i) := by
  classical
  intro h
  have h1 : flat f ⊤ (insert i t) = flat f ⊤ t := by
    refine le_antisymm (flat_anti (Finset.subset_insert i t)) fun y hy => ?_
    rw [mem_flat] at hy ⊢
    refine ⟨hy.1, Finset.forall_mem_insert _ _ _ |>.2 ⟨mem_hyperplane.1 (h (mem_flat.2 hy)), hy.2⟩⟩
  have h2 := ((hf t).1 (hf.card_le hx)).2
  have h3 := ((hf (insert i t)).1 (hf.card_le (x := x) (h1 ▸ hx))).2
  rw [h1, Finset.card_insert_of_notMem hi] at h3
  omega

/-- **Criterion for general position by linear independence**: the linear parts of any
`k ≤ dim V` forms are linearly independent, and any `dim V + 1` forms are linearly independent in
the space of affine forms. -/
theorem isGeneralPosition_iff_linearIndepOn : IsGeneralPosition f ↔
    (∀ t : Finset ι, t.card ≤ finrank K V →
      LinearIndepOn K (fun i => (f i).linear) (t : Set ι)) ∧
    ∀ t : Finset ι, t.card = finrank K V + 1 → LinearIndepOn K f (t : Set ι) := by
  classical
  rw [isGeneralPosition_iff]
  refine and_congr_right fun h1 => ⟨fun h2 t ht => ?_, fun h2 t ht => ?_⟩
  · rw [linearIndepOn_finset_iff]
    intro c hc i hi
    obtain ⟨x, hx⟩ := flat_nonempty_of_linearIndepOn (h1 (t.erase i) (by
      rw [Finset.card_erase_of_mem hi]
      omega))
    have h3 := congrArg (fun g : V →ᵃ[K] K => g x) hc
    have h4 : ∀ j ∈ t, j ≠ i → f j x = 0 := fun j hj hji =>
      (mem_flat.1 hx).2 j (Finset.mem_erase.2 ⟨hji, hj⟩)
    simp only [sum_smul_apply, zero_apply] at h3
    rw [Finset.sum_eq_single i (fun j hj hji => by rw [h4 j hj hji, mul_zero])
      (fun h => absurd hi h)] at h3
    refine (mul_eq_zero.1 h3).resolve_right fun h6 => ?_
    refine h2 t (by omega) ⟨x, mem_flat.2 ⟨AffineSubspace.mem_top K V x, fun j hj => ?_⟩⟩
    by_cases hji : j = i
    · rw [hji, h6]
    · exact h4 j hj hji
  · rintro ⟨x, hx⟩
    obtain ⟨s, hst, hs⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt ht)
    have h3 : LinearIndepOn K (fun i => (f i).linear) (s : Set ι) := by
      have h4 := h2 s hs
      rw [linearIndepOn_finset_iff] at h4 ⊢
      refine fun c hc => h4 c ?_
      ext y
      have h5 : ∀ i ∈ s, c i * f i y = c i * (f i).linear (y - x) := fun i hi => by
        rw [linear_sub, (mem_flat.1 hx).2 i (hst hi), sub_zero]
      have h6 := LinearMap.congr_fun hc (y - x)
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h6
      rw [sum_smul_apply, Finset.sum_congr rfl h5, h6]
      rfl
    have := linearIndepOn_card_le h3
    omega

/-- **Criterion for simple arrangements**: a family of at least `d = dim V` hyperplanes is in
general position if any `d` of them have exactly one common point and any `d + 1` of them have
none. -/
theorem isGeneralPosition_iff_of_card [Fintype ι] (hι : finrank K V ≤ Fintype.card ι) :
    IsGeneralPosition f ↔
      (∀ t : Finset ι, t.card = finrank K V → ∃ v, (flat f ⊤ t : Set V) = {v}) ∧
        ∀ t : Finset ι, t.card = finrank K V + 1 → (flat f ⊤ t : Set V) = ∅ := by
  constructor
  · refine fun hf => ⟨fun t ht => ?_, fun t ht =>
      Set.not_nonempty_iff_eq_empty.1 ((hf t).2 (by omega))⟩
    obtain ⟨⟨x, hx⟩, h2⟩ := (hf t).1 ht.le
    refine ⟨x, Set.eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => ?_⟩⟩
    have h3 : (flat f ⊤ t).direction = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    have h4 := AffineSubspace.vsub_mem_direction hy hx
    rw [h3, Submodule.mem_bot] at h4
    exact vsub_eq_zero_iff_eq.1 h4
  · rintro ⟨h1, h2⟩
    rw [isGeneralPosition_iff]
    constructor
    · intro t ht
      obtain ⟨s, hts, -, hs⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ t) ht
        (by rwa [Finset.card_univ])
      obtain ⟨v, hv⟩ := h1 s hs
      have hv' : v ∈ flat f ⊤ s := by
        rw [← SetLike.mem_coe, hv]
        rfl
      refine ((linearIndepOn_iff_finrank_direction hv').2 ?_).mono (Finset.coe_subset.2 hts)
      rw [show (flat f ⊤ s).direction = ⊥ from ?_, finrank_bot, zero_add, hs]
      rw [Submodule.eq_bot_iff]
      intro w hw
      have h3 : w +ᵥ v ∈ (flat f ⊤ s : Set V) := AffineSubspace.vadd_mem_of_mem_direction hw hv'
      rw [hv, Set.mem_singleton_iff, vadd_eq_add] at h3
      simpa using h3
    · intro t ht h
      obtain ⟨s, hst, hs⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt ht)
      have h3 := h2 s hs
      exact (h.mono (flat_anti hst)).ne_empty h3

end Flats

/-! ### Operations that preserve general position -/

/-- A subfamily of a family in general position is in general position. -/
theorem IsGeneralPosition.comp_injective (hf : IsGeneralPosition f) {e : κ → ι}
    (he : Function.Injective e) : IsGeneralPosition (f ∘ e) := by
  classical
  intro t
  have h1 : flat (f ∘ e) ⊤ t = flat f ⊤ (t.image e) := by
    ext x
    simp
  rw [h1, ← Finset.card_image_of_injective t he]
  exact hf _

/-- Nonzero multiples of the forms do not change the flats. -/
theorem flat_smul {c : ι → K} (hc : ∀ i, c i ≠ 0) (E : AffineSubspace K V) :
    flat (fun i => c i • f i) E t = flat f E t := by
  ext x
  simp [hc]

theorem isGeneralPosition_smul_iff {c : ι → K} (hc : ∀ i, c i ≠ 0) :
    IsGeneralPosition (fun i => c i • f i) ↔ IsGeneralPosition f := by
  refine forall_congr' fun t => ?_
  rw [flat_smul hc]

/-- General position does not depend on the choice of coordinates. -/
theorem IsGeneralPosition.comp_affineEquiv [FiniteDimensional K V] (hf : IsGeneralPosition f)
    (e : W ≃ᵃ[K] V) : IsGeneralPosition fun i => (f i).comp e.toAffineMap := by
  have := Module.Finite.equiv e.linear.symm
  have hd : finrank K W = finrank K V := e.linear.finrank_eq
  rw [isGeneralPosition_iff] at hf ⊢
  constructor
  · intro t ht
    have h1 := hf.1 t (hd ▸ ht)
    have h2 : LinearMap.ker e.linear.toLinearMap.dualMap = ⊥ :=
      LinearMap.ker_eq_bot.2 (LinearMap.dualMap_injective_of_surjective e.linear.surjective)
    have h3 := LinearIndependent.map' (v := fun i : (t : Set ι) => (f i).linear) h1 _ h2
    exact h3
  · rintro t ht ⟨x, hx⟩
    exact hf.2 t (hd ▸ ht) ⟨e x, mem_flat.2 ⟨AffineSubspace.mem_top K V _, fun i hi =>
      (mem_flat.1 hx).2 i hi⟩⟩

/-! ### Families in general position are generic -/

/-- If the vectors `a i` are linearly independent, then the vectors `s • b i + a i` are linearly
independent for all numbers `s` with finitely many exceptions. -/
theorem finite_setOf_not_linearIndependent [Finite κ] {a : κ → V} (ha : LinearIndependent K a)
    (b : κ → V) : {s : K | ¬LinearIndependent K fun i => s • b i + a i}.Finite := by
  classical
  have := Fintype.ofFinite κ
  obtain ⟨g, hg⟩ := (Fintype.linearCombination K a).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (linearIndependent_iff_injective_fintypeLinearCombination.1 ha))
  have hg' : ∀ i j, g (a i) j = if i = j then 1 else 0 := fun i j => by
    have h1 := congrFun (LinearMap.congr_fun hg (Pi.single i 1)) j
    rw [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul] at h1
    rw [h1, LinearMap.id_apply, Pi.single_apply]
    simp only [eq_comm]
  let M : Matrix κ κ K[X] := .of fun i j => X * C (g (b i) j) + if i = j then 1 else 0
  have hM : ∀ s, M.det.eval s = (Matrix.of fun i j => g (s • b i + a i) j).det := fun s => by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [M, hg', h] <;> ring
  have h0 : M.det ≠ 0 := fun h => by
    have h1 := hM 0
    rw [h, eval_zero] at h1
    rw [show (Matrix.of fun i j => g ((0 : K) • b i + a i) j) = 1 by
      ext i j
      simp [hg', Matrix.one_apply], Matrix.det_one] at h1
    exact zero_ne_one h1
  refine (M.det.roots.toFinset.finite_toSet).subset fun s hs => ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots h0, IsRoot.def]
  by_contra h1
  refine hs (LinearIndependent.of_comp g ?_)
  rw [hM] at h1
  exact Matrix.linearIndependent_rows_of_det_ne_zero h1

/-- **Families in general position are generic**: if the forms `h i` are in general position, then
the forms `s • f i + h i` are in general position for all numbers `s` with finitely many
exceptions. -/
theorem finite_setOf_not_isGeneralPosition [Finite ι] [FiniteDimensional K V]
    (hh : IsGeneralPosition h) (f : ι → V →ᵃ[K] K) :
    {s : K | ¬IsGeneralPosition fun i => s • f i + h i}.Finite := by
  classical
  rw [isGeneralPosition_iff_linearIndepOn] at hh
  have h1 := Set.finite_iUnion fun t : {t : Finset ι // t.card ≤ finrank K V} =>
    finite_setOf_not_linearIndependent (hh.1 t.1 t.2) fun i => (f i).linear
  have h2 := Set.finite_iUnion fun t : {t : Finset ι // t.card = finrank K V + 1} =>
    finite_setOf_not_linearIndependent (hh.2 t.1 t.2) fun i => f i
  refine (h1.union h2).subset fun s hs => ?_
  rw [Set.mem_ofPred_eq, isGeneralPosition_iff_linearIndepOn, not_and_or] at hs
  rcases hs with hs | hs
  · push Not at hs
    obtain ⟨t, ht, hs⟩ := hs
    exact Or.inl (Set.mem_iUnion.2 ⟨⟨t, ht⟩, hs⟩)
  · push Not at hs
    obtain ⟨t, ht, hs⟩ := hs
    exact Or.inr (Set.mem_iUnion.2 ⟨⟨t, ht⟩, hs⟩)

variable (ι K V) in
/-- Over an infinite field there are families in general position of every finite size. -/
theorem exists_isGeneralPosition [Finite ι] [Infinite K] [FiniteDimensional K V] :
    ∃ f : ι → V →ᵃ[K] K, IsGeneralPosition f := by
  have := Fintype.ofFinite ι
  let a : ι ↪ K := ((Fintype.equivFin ι).toEmbedding.trans Fin.valEmbedding).trans
    (Infinite.natEmbedding K)
  obtain ⟨e⟩ : Nonempty (V ≃ₗ[K] (Fin (finrank K V) → K)) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by simp)
  exact ⟨_, (isGeneralPosition_momentForm (finrank K V) a.injective).comp_affineEquiv
    e.toAffineEquiv⟩

end TopComb.AffineArrangement
