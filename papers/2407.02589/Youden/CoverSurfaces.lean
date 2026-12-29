module

public import Youden.CoverAmbiguous
public import TopComb.Arrangement.Regions
public import TopComb.Combinatorics.SeparatingCapacityMoments

@[expose] public section

/-!
# Regions, orthants, surfaces with prescribed points, and functions with three values

Theorems 2, 2', 3 and 4 of T. M. Cover, *Geometrical and statistical properties of systems of linear
inequalities with applications in pattern recognition*, IEEE Trans. Electronic Computers EC-14
(1965), 326–334. The numbers are given by `TopComb.separableCount`.

* `natCard_regions` (Theorem 2): `n` hyperplanes in general position through the origin divide a
  space of dimension `d` into `separableCount n d` regions.
* `card_orthants` (Theorem 2'): a subspace of dimension `d` in general position in `ℝⁿ` meets
  `separableCount n d` open orthants.
* `card_surfaceSeparations_of_mem` (Theorem 3): the number of dichotomies of `n` points that are
  separated by a surface `{y | ⟪w, φ y⟫ = 0}` through `k` prescribed points is
  `separableCount n (d - k)`.
* `card_signFunctions` (Theorem 4): the number of functions `x i ↦ sign ⟪w, x i⟫` with `w ≠ 0`, for
  `n ≥ d` vectors in general position in dimension `d`. The vector `w = 0` gives one function more
  (`card_signFunctions_add_one`), and for `n ≤ d` all `3 ^ n` functions occur
  (`card_signFunctions_of_le`).
* `sum_card_extreme_div` (display (39)): the average number of extreme vectors of the separable
  dichotomies of `n ≥ 1` vectors is `TopComb.averageExtreme n d`, whose limit is determined in
  `TopComb.tendsto_averageExtreme`.
-/

noncomputable section

namespace Youden.Cover

open Finset Module TopComb
open scoped Classical RealInnerProductSpace

section General

variable {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A family of functionals is in general position if and only if any `finrank ℝ E` or fewer of them
are linearly independent, for subfamilies with arbitrary index sets. -/
theorem GeneralPosition.linearIndependent {f : Fin n → Dual ℝ E} (h : GeneralPosition f)
    {κ : Type*} [Finite κ] {e : κ → Fin n} (he : Function.Injective e)
    (hκ : Nat.card κ ≤ finrank ℝ E) : LinearIndependent ℝ fun j => f (e j) := by
  let g := Finite.equivFin κ
  have h1 := h ⟨e ∘ g.symm, he.comp g.symm.injective⟩ hκ
  have h2 := h1.comp g g.injective
  convert h2 using 2 with j
  simp

/-- The common zeros of functionals `z i` are the points at which all elements of the span of the
functionals vanish. -/
theorem eq_dualCoannihilator_span {ι : Type*} {z : ι → Dual ℝ E} {W : Submodule ℝ E}
    (hW : ∀ v, v ∈ W ↔ ∀ i, z i v = 0) :
    W = (Submodule.span ℝ (Set.range z)).dualCoannihilator := by
  ext v
  rw [hW, Submodule.mem_dualCoannihilator]
  constructor
  · intro hv φ hφ
    induction hφ using Submodule.span_induction with
    | mem φ hφ =>
      obtain ⟨i, rfl⟩ := hφ
      exact hv i
    | zero => rfl
    | add a b _ _ ha hb => rw [LinearMap.add_apply, ha, hb, add_zero]
    | smul c a _ ha => rw [LinearMap.smul_apply, ha, smul_zero]
  · exact fun hv i => hv _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Functionals `z i` are linearly independent if and only if the dimension of the space of their
common zeros is smaller by the number of the functionals than the dimension of the space. -/
theorem linearIndependent_iff_finrank_add_card [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    {z : ι → Dual ℝ E} {W : Submodule ℝ E} (hW : ∀ v, v ∈ W ↔ ∀ i, z i v = 0) :
    LinearIndependent ℝ z ↔ finrank ℝ W + Fintype.card ι = finrank ℝ E := by
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq (Submodule.span ℝ (Set.range z))
  rw [← eq_dualCoannihilator_span hW] at h
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank]
  omega

/-- If the functionals `z i` and `g j` are linearly independent together, the restrictions of the
functionals `g j` to the space `W` of the common zeros of the functionals `z i` are linearly
independent. -/
theorem linearIndependent_restrict [FiniteDimensional ℝ E] {κ ι : Type*}
    {z : ι → Dual ℝ E} {g : κ → Dual ℝ E} (h : LinearIndependent ℝ (Sum.elim z g))
    {W : Submodule ℝ E} (hW : ∀ v, v ∈ W ↔ ∀ i, z i v = 0) :
    LinearIndependent ℝ fun j => (g j).comp W.subtype := by
  obtain ⟨-, h2, h3⟩ := linearIndependent_sum.1 h
  have hker : LinearMap.ker W.dualRestrict = Submodule.span ℝ (Set.range z) := by
    rw [Submodule.dualRestrict_ker_eq_dualAnnihilator, eq_dualCoannihilator_span hW]
    exact Subspace.dualCoannihilator_dualAnnihilator_eq
  exact h2.map (f := W.dualRestrict) (by
    rw [hker]
    exact h3.symm)

/-- The dichotomies that are separated by a vector of a subspace on which the functionals are in
general position. -/
theorem card_separations_of_mem [FiniteDimensional ℝ E] (W : Submodule ℝ E) {f : Fin n → Dual ℝ E}
    (h : GeneralPosition fun i => (f i).comp W.subtype) :
    (univ.filter fun A : Finset (Fin n) =>
      ∃ v ∈ W, (∀ i ∈ A, 0 < f i v) ∧ ∀ i ∉ A, f i v < 0).card =
        separableCount n (finrank ℝ W) := by
  rw [← card_strictSeparations_eq_separableCount (E := W) (f := fun i => (f i).comp W.subtype) @h]
  congr 1
  ext A
  rw [mem_filter, mem_strictSeparations]
  constructor
  · rintro ⟨-, v, hv, h1⟩
    exact ⟨⟨v, hv⟩, h1⟩
  · rintro ⟨v, h1⟩
    exact ⟨mem_univ _, v, v.2, h1⟩

end General

/-! ### Regions and orthants -/

/-- **Theorem 2 of Cover (1965)** (L. Schläfli): the complement of `n` hyperplanes `ker (f i)` in
general position through the origin of a real vector space of dimension `d` has
`separableCount n d` connected components. General position means that any `d` or fewer of the
functionals `f i` are linearly independent. -/
theorem natCard_regions {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {f : Fin n → Dual ℝ V} (h : GeneralPosition f) :
    Nat.card (ConnectedComponents (arrangementComplement fun i => LinearMap.ker (f i))) =
      separableCount n (finrank ℝ V) := by
  rw [← card_strictSeparations_eq_separableCount (f := f) @h, ← Fintype.card_coe,
    ← Nat.card_eq_fintype_card]
  -- a component is sent to the set of the functionals that are positive on it
  let P : (arrangementComplement fun i => LinearMap.ker (f i)) → Finset (Fin n) :=
    fun x => univ.filter fun i => 0 < f i x
  have hP : ∀ x y, P x = P y ↔ arrangementSigns f x = arrangementSigns f y := fun x y => by
    have hx := mem_complement_ker.1 x.2
    have hy := mem_complement_ker.1 y.2
    rw [Finset.ext_iff, funext_iff]
    refine forall_congr' fun i => ?_
    simp only [P, mem_filter, mem_univ, true_and, arrangementSigns]
    rcases lt_or_gt_of_ne (hx i) with h1 | h1 <;> rcases lt_or_gt_of_ne (hy i) with h2 | h2 <;>
      simp [sign_neg, sign_pos, h1, h2, h1.not_gt, h2.not_gt]
  let Q : ConnectedComponents (arrangementComplement fun i => LinearMap.ker (f i)) →
      Finset (Fin n) := Quotient.lift P fun x y hxy =>
    (hP x y).2 (connectedComponents_mk_eq_iff.1 (Quotient.sound hxy))
  refine Nat.card_congr (Equiv.ofBijective (fun c => ⟨Q c, ?_⟩) ⟨?_, ?_⟩)
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    refine mem_strictSeparations.2 ⟨x, fun i hi => (mem_filter.1 hi).2, fun i hi => ?_⟩
    exact lt_of_le_of_ne (not_lt.1 fun h' => hi (mem_filter.2 ⟨mem_univ _, h'⟩))
      (mem_complement_ker.1 x.2 i)
  · intro a b hab
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
    exact connectedComponents_mk_eq_iff.2 ((hP x y).1 (congrArg Subtype.val hab))
  · rintro ⟨A, hA⟩
    obtain ⟨v, h1, h2⟩ := mem_strictSeparations.1 hA
    have hv : v ∈ arrangementComplement fun i => LinearMap.ker (f i) :=
      mem_complement_ker.2 fun i => by
        by_cases hi : i ∈ A
        exacts [(h1 i hi).ne', (h2 i hi).ne]
    refine ⟨ConnectedComponents.mk ⟨v, hv⟩, Subtype.ext ?_⟩
    change P ⟨v, hv⟩ = A
    ext i
    simp only [P, mem_filter, mem_univ, true_and]
    exact ⟨fun h' => by_contra fun hi => (h2 i hi).not_gt h', h1 i⟩

/-- A subspace `L` of `ℝⁿ` of dimension `d` is in general position (with respect to the coordinate
hyperplanes) if its intersection with any `k ≤ d` coordinate hyperplanes has dimension `d - k`. -/
def SubspaceGeneralPosition {n : ℕ} (L : Submodule ℝ (Fin n → ℝ)) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ finrank ℝ L →
    finrank ℝ ↥(L ⊓ ⨅ i ∈ S, LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i)) +
      S.card = finrank ℝ L

/-- The coordinate `i` as a functional on a subspace of `ℝⁿ`. -/
def coordOn {n : ℕ} (L : Submodule ℝ (Fin n → ℝ)) (i : Fin n) : Dual ℝ L :=
  (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i).comp L.subtype

theorem linearIndependent_coordOn_iff {n : ℕ} (L : Submodule ℝ (Fin n → ℝ)) (S : Finset (Fin n)) :
    LinearIndependent ℝ (fun i : S => coordOn L i) ↔
      finrank ℝ ↥(L ⊓ ⨅ i ∈ S, LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i)) +
        S.card = finrank ℝ L := by
  set K := ⨅ i ∈ S, LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)
  have h := linearIndependent_iff_finrank_add_card (z := fun i : S => coordOn L i)
    (W := K.comap L.subtype) fun v => by simp [K, coordOn]
  rw [h, Fintype.card_coe, ← Submodule.map_comap_subtype,
    Submodule.finrank_map_subtype_eq]

/-- A subspace of `ℝⁿ` of dimension `d` is in general position if and only if any `d` or fewer of
the coordinates are linearly independent functionals on it. -/
theorem subspaceGeneralPosition_iff {n : ℕ} {L : Submodule ℝ (Fin n → ℝ)} :
    SubspaceGeneralPosition L ↔ GeneralPosition (coordOn L) := by
  constructor
  · intro h m e hm
    have h1 := (linearIndependent_coordOn_iff L (univ.map e)).2 (h _ (by simpa using hm))
    exact h1.comp (fun j => ⟨e j, mem_map_of_mem _ (mem_univ j)⟩) fun a b hab =>
      e.injective (congrArg Subtype.val hab)
  · intro h S hS
    exact (linearIndependent_coordOn_iff L S).1
      (h.linearIndependent (e := Subtype.val) Subtype.val_injective (by simpa using hS))

/-- **Theorem 2' of Cover (1965)** (L. Schläfli): a subspace of dimension `d` in general position in
`ℝⁿ` meets `separableCount n d` of the `2ⁿ` open orthants. The orthant for a set `A` of indices
consists of the points whose coordinates are positive for the indices in `A` and negative for the
other indices. -/
theorem card_orthants {n : ℕ} {L : Submodule ℝ (Fin n → ℝ)} (h : SubspaceGeneralPosition L) :
    (univ.filter fun A : Finset (Fin n) =>
      ∃ x ∈ L, (∀ i ∈ A, 0 < x i) ∧ ∀ i ∉ A, x i < 0).card = separableCount n (finrank ℝ L) :=
  card_separations_of_mem L (f := fun i => LinearMap.proj i) (subspaceGeneralPosition_iff.1 h)

/-! ### Surfaces with prescribed points -/

theorem innerSL_eq_inner {d : ℕ} (v w : Pt d) : (innerSL ℝ v).toLinearMap w = ⟪w, v⟫ := by
  rw [ContinuousLinearMap.coe_coe, innerSL_apply_apply, real_inner_comm]

/-- **Theorem 3 of Cover (1965)**: let `φ : Y → ℝ^d`, let `y 1, …, y k` be points of `Y` with
linearly independent images, and let the orthogonal projections of the images of the points
`x 1, …, x n` to the orthogonal complement of the span of the vectors `φ (y j)` be in general
position: any `d - k` or fewer of them are linearly independent. Then `separableCount n (d - k)` of
the dichotomies of the points `x i` are separated by a surface `{z | ⟪w, φ z⟫ = 0}` that contains
the points `y j`. -/
theorem card_surfaceSeparations_of_mem {Y : Type*} {n d k : ℕ} (φ : Y → Pt d) {y : Fin k → Y}
    {x : Fin n → Y} (hy : LinearIndependent ℝ fun j => φ (y j))
    (hx : ∀ {m : ℕ} (e : Fin m ↪ Fin n), m ≤ d - k → LinearIndependent ℝ fun j =>
      (Submodule.span ℝ (Set.range fun j => φ (y j)))ᗮ.orthogonalProjectionOnto (φ (x (e j)))) :
    (univ.filter fun A : Finset (Fin n) => ∃ w : Pt d, (∀ j, ⟪w, φ (y j)⟫ = 0) ∧
      (∀ i ∈ A, 0 < ⟪w, φ (x i)⟫) ∧ ∀ i ∉ A, ⟪w, φ (x i)⟫ < 0).card =
        separableCount n (d - k) := by
  set U := Submodule.span ℝ (Set.range fun j => φ (y j)) with hU
  have hdim : finrank ℝ Uᗮ = d - k := by
    have h1 := U.finrank_add_finrank_orthogonal
    have h2 : finrank ℝ U = k := by
      rw [hU, finrank_span_eq_card hy, Fintype.card_fin]
    rw [finrank_euclideanSpace_fin] at h1
    omega
  have hmem : ∀ w, w ∈ Uᗮ ↔ ∀ j, ⟪w, φ (y j)⟫ = 0 := by
    intro w
    rw [Submodule.mem_orthogonal']
    constructor
    · exact fun h j => h _ (Submodule.subset_span ⟨j, rfl⟩)
    · intro h u hu
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨j, rfl⟩ := hu
        exact h j
      | zero => exact inner_zero_right _
      | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
      | smul c a _ ha => rw [inner_smul_right, ha, mul_zero]
  have hgen : GeneralPosition fun i => ((innerSL ℝ (φ (x i))).toLinearMap).comp Uᗮ.subtype := by
    intro m e hm
    rw [hdim] at hm
    rw [Fintype.linearIndependent_iff]
    intro c hc
    refine Fintype.linearIndependent_iff.1 (hx e hm) c ?_
    refine ext_inner_right ℝ fun v => ?_
    have h1 := LinearMap.congr_fun hc v
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      Submodule.subtype_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply, smul_eq_mul,
      LinearMap.zero_apply] at h1
    rw [sum_inner, inner_zero_left, ← h1]
    refine sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  rw [← hdim, ← card_separations_of_mem Uᗮ (f := fun i => (innerSL ℝ (φ (x i))).toLinearMap) @hgen]
  congr 1
  ext A
  rw [mem_filter, mem_filter]
  refine and_congr_right fun _ => exists_congr fun w => and_congr (hmem w).symm ?_
  simp only [innerSL_eq_inner]

/-! ### Functions with three values -/

section Signs

variable {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  {f : Fin n → Dual ℝ E}

/-- In general position a vector at which `finrank ℝ E` functionals vanish is zero. -/
theorem GeneralPosition.eq_zero (h : GeneralPosition f) {Z : Finset (Fin n)}
    (hZ : finrank ℝ E ≤ Z.card) {w : E} (hw : ∀ i ∈ Z, f i w = 0) : w = 0 := by
  obtain ⟨S, hSZ, hS⟩ := exists_subset_card_eq hZ
  have h1 := h.linearIndependent (κ := S) Subtype.val_injective (by simp [hS])
  have h2 := (linearIndependent_iff_finrank_add_card
    (W := ⨅ i : S, LinearMap.ker (f i)) fun v => by simp).1 h1
  rw [Fintype.card_coe, hS] at h2
  have h3 : (⨅ i : S, LinearMap.ker (f i)) = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
  have h4 : w ∈ ⨅ i : S, LinearMap.ker (f i) := by
    rw [Submodule.mem_iInf]
    exact fun i => hw i (hSZ i.2)
  rwa [h3, Submodule.mem_bot] at h4

/-- The number of the sign functions of nonzero vectors that vanish exactly on a set `Z` with fewer
than `d` elements. -/
theorem card_signs_of_zeros (h : GeneralPosition f) (hn : finrank ℝ E ≤ n) {Z : Finset (Fin n)}
    (hZ : Z.card < finrank ℝ E) :
    (univ.filter fun s : Fin n → SignType => (∃ w ≠ 0, ∀ i, s i = SignType.sign (f i w)) ∧
      univ.filter (fun i => s i = 0) = Z).card =
        separableCount (n - Z.card) (finrank ℝ E - Z.card) := by
  have hcard : Zᶜ.card = n - Z.card := by rw [card_compl, Fintype.card_fin]
  let e := Zᶜ.orderEmbOfFin hcard
  have he : ∀ j, e j ∉ Z := fun j => mem_compl.1 (Zᶜ.orderEmbOfFin_mem hcard j)
  have he' : ∀ i ∉ Z, ∃ j, e j = i := fun i hi => by
    have h1 : i ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact mem_coe.2 (mem_compl.2 hi)
    exact h1
  let W : Submodule ℝ E := ⨅ i : Z, LinearMap.ker (f i)
  have hW : ∀ v, v ∈ W ↔ ∀ i : Z, f i v = 0 := fun v => by simp [W]
  have hW' : ∀ v, v ∈ W ↔ ∀ i ∈ Z, f i v = 0 := fun v => by simp [W]
  have hdim : finrank ℝ W = finrank ℝ E - Z.card := by
    have h1 := (linearIndependent_iff_finrank_add_card hW).1
      (h.linearIndependent (κ := Z) Subtype.val_injective (by simpa using hZ.le))
    rw [Fintype.card_coe] at h1
    omega
  have hgen : GeneralPosition fun j => (f (e j)).comp W.subtype := by
    intro m e' hm
    refine linearIndependent_restrict (z := fun i : Z => f i) (g := fun j => f (e (e' j))) ?_ hW
    have h1 := h.linearIndependent (κ := Z ⊕ Fin m)
      (e := Sum.elim Subtype.val fun j => e (e' j)) ?_ ?_
    · convert h1 using 1
      ext i : 1
      cases i <;> rfl
    · refine Subtype.val_injective.sumElim (e.injective.comp e'.injective) fun i j hij => ?_
      exact he (e' j) (hij ▸ i.2)
    · rw [Nat.card_sum, Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_fin]
      omega
  rw [← hdim, ← card_separations_of_mem W (f := fun j => f (e j)) @hgen]
  refine card_nbij' (fun s => univ.filter fun j => s (e j) = 1)
    (fun A i => if i ∈ Z then 0 else if ∃ j ∈ A, e j = i then 1 else -1) ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨-, ⟨w, -, hw⟩, hs⟩ := mem_filter.1 hs
    have hz : ∀ i, s i = 0 ↔ i ∈ Z := fun i => by rw [← hs]; simp
    refine mem_filter.2 ⟨mem_univ _, w, (hW' w).2 fun i hi => ?_, fun j hj => ?_, fun j hj => ?_⟩
    · exact sign_eq_zero_iff.1 ((hw i).symm.trans ((hz i).2 hi))
    · exact sign_eq_one_iff.1 ((hw _).symm.trans (mem_filter.1 hj).2)
    · have h1 : s (e j) ≠ 1 := fun h' => hj (mem_filter.2 ⟨mem_univ _, h'⟩)
      have h2 : s (e j) ≠ 0 := fun h' => he j ((hz _).1 h')
      refine sign_eq_neg_one_iff.1 ((hw _).symm.trans ?_)
      generalize s (e j) = a at h1 h2
      revert a
      decide
  · intro A hA
    obtain ⟨-, w, hwW, h1, h2⟩ := mem_filter.1 hA
    have hval : ∀ i, (if i ∈ Z then (0 : SignType) else if ∃ j ∈ A, e j = i then 1 else -1) =
        SignType.sign (f i w) := by
      intro i
      split_ifs with hi hj
      · rw [(hW' w).1 hwW i hi, sign_zero]
      · obtain ⟨j, hj, rfl⟩ := hj
        exact (sign_pos (h1 j hj)).symm
      · obtain ⟨j, rfl⟩ := he' i hi
        exact (sign_neg (h2 j fun h' => hj ⟨j, h', rfl⟩)).symm
    refine mem_filter.2 ⟨mem_univ _, ⟨w, ?_, hval⟩, ?_⟩
    · rintro rfl
      have hpos : 0 < n - Z.card := by omega
      by_cases h3 : (⟨0, hpos⟩ : Fin (n - Z.card)) ∈ A
      · simpa using h1 _ h3
      · simpa using h2 _ h3
    · ext i
      simp only [mem_filter, mem_univ, true_and]
      split_ifs with hi hj <;> simp [hi]
  · intro s hs
    obtain ⟨-, -, hs⟩ := mem_filter.1 hs
    have hz : ∀ i, s i = 0 ↔ i ∈ Z := fun i => by rw [← hs]; simp
    funext i
    dsimp only
    split_ifs with hi hj
    · exact ((hz i).2 hi).symm
    · obtain ⟨j, hj, rfl⟩ := hj
      exact (mem_filter.1 hj).2.symm
    · obtain ⟨j, rfl⟩ := he' i hi
      have h1 : s (e j) ≠ 1 := fun h' => hj ⟨j, mem_filter.2 ⟨mem_univ _, h'⟩, rfl⟩
      have h2 : s (e j) ≠ 0 := fun h' => hi ((hz _).1 h')
      generalize s (e j) = a at h1 h2
      revert a
      decide
  · intro A hA
    ext j
    simp only [mem_filter, mem_univ, true_and, he j, ite_false]
    constructor
    · intro h1
      by_contra hj
      rw [ite_eq_right (by
        rintro ⟨j', hj', h2⟩
        exact hj (e.injective h2 ▸ hj'))] at h1
      exact absurd h1 (by decide)
    · exact fun hj => ite_eq_left ⟨j, hj, rfl⟩

/-- The number of sign functions of nonzero vectors for functionals in general position. -/
theorem card_signs (h : GeneralPosition f) (hn : finrank ℝ E ≤ n) :
    (univ.filter fun s : Fin n → SignType => ∃ w ≠ 0, ∀ i, s i = SignType.sign (f i w)).card =
      2 * ∑ k ∈ range (finrank ℝ E), ∑ m ∈ range (finrank ℝ E - k),
        n.choose k * (n - k - 1).choose m := by
  rw [card_eq_sum_card_fiberwise (f := fun s => univ.filter fun i => s i = 0)
    (t := (univ : Finset (Fin n)).powerset) fun s _ => mem_coe.2 (mem_powerset.2 (subset_univ _))]
  have h1 : ∀ Z ∈ (univ : Finset (Fin n)).powerset, ((univ.filter fun s : Fin n → SignType =>
      ∃ w ≠ 0, ∀ i, s i = SignType.sign (f i w)).filter fun s =>
        univ.filter (fun i => s i = 0) = Z).card = (fun k => if k < finrank ℝ E then
          separableCount (n - k) (finrank ℝ E - k) else 0) Z.card := by
    intro Z _
    dsimp only
    rw [filter_filter]
    split_ifs with hZ
    · exact card_signs_of_zeros h hn hZ
    · refine card_eq_zero.2 (filter_eq_empty_iff.2 ?_)
      rintro s - ⟨⟨w, hw0, hw⟩, hs⟩
      refine hw0 (h.eq_zero (not_lt.1 hZ) fun i hi => ?_)
      rw [← hs] at hi
      exact sign_eq_zero_iff.1 ((hw i).symm.trans (mem_filter.1 hi).2)
  rw [sum_congr rfl h1, sum_powerset_apply_card (fun k => if k < finrank ℝ E then
    separableCount (n - k) (finrank ℝ E - k) else 0), card_univ, Fintype.card_fin, mul_sum]
  symm
  refine sum_subset_zero_on_sdiff (range_subset_range.2 (by omega)) ?_ ?_
  · intro k hk
    rw [ite_eq_right (by simpa using (mem_sdiff.1 hk).2), smul_zero]
  · intro k hk
    have hk := mem_range.1 hk
    rw [ite_eq_left hk, separableCount_of_pos (by omega), smul_eq_mul, mul_left_comm, mul_sum,
      mul_sum, mul_sum]

/-- With the vector `0` there is one sign function more. -/
theorem card_signs_add_one (h : GeneralPosition f) (hn : finrank ℝ E ≤ n) :
    (univ.filter fun s : Fin n → SignType => ∃ w, ∀ i, s i = SignType.sign (f i w)).card =
      (univ.filter fun s : Fin n → SignType =>
        ∃ w ≠ 0, ∀ i, s i = SignType.sign (f i w)).card + 1 := by
  rw [← card_insert_of_notMem (a := (0 : Fin n → SignType))]
  · congr 1
    ext s
    simp only [mem_insert, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨w, hw⟩
      rcases eq_or_ne w 0 with rfl | hw0
      · exact Or.inl (funext fun i => by rw [hw, map_zero, sign_zero]; rfl)
      · exact Or.inr ⟨w, hw0, hw⟩
    · rintro (rfl | ⟨w, -, hw⟩)
      · exact ⟨0, fun i => by rw [map_zero, sign_zero]; rfl⟩
      · exact ⟨w, hw⟩
  · intro h1
    obtain ⟨-, w, hw0, hw⟩ := mem_filter.1 h1
    refine hw0 (h.eq_zero (Z := univ) (by simpa using hn) fun i _ => ?_)
    exact sign_eq_zero_iff.1 (hw i).symm

/-- At most `finrank ℝ E` functionals in general position have all sign functions. -/
theorem exists_signs (h : GeneralPosition f) (hn : n ≤ finrank ℝ E) (s : Fin n → SignType) :
    ∃ w, ∀ i, s i = SignType.sign (f i w) := by
  have h1 : LinearIndependent ℝ f := h.linearIndependent (e := id) Function.injective_id (by simpa)
  obtain ⟨Φ, hΦ⟩ := ((Basis.span h1).constr ℝ fun i => ((s i : SignType) : ℝ)).exists_extend
  obtain ⟨w, rfl⟩ := (Module.evalEquiv ℝ E).surjective Φ
  refine ⟨w, fun i => ?_⟩
  have h2 : f i w = (s i : ℝ) := by
    have h3 := LinearMap.congr_fun hΦ (Basis.span h1 i)
    rw [Basis.constr_basis] at h3
    rw [← h3, LinearMap.comp_apply, Submodule.subtype_apply, Basis.span_apply]
    rfl
  rw [h2]
  generalize s i = a
  cases a <;> simp

end Signs

/-- Vectors in linear general position define inner products in general position. -/
theorem LinearGeneralPosition.innerSL {n d : ℕ} {x : Fin n → Pt d} (h : LinearGeneralPosition x) :
    GeneralPosition fun i => (_root_.innerSL ℝ (x i)).toLinearMap := by
  intro m e hm
  rw [finrank_euclideanSpace_fin] at hm
  rw [Fintype.linearIndependent_iff]
  intro c hc
  refine Fintype.linearIndependent_iff.1 (h e hm) c (ext_inner_right ℝ fun v => ?_)
  have h1 := LinearMap.congr_fun hc v
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    innerSL_apply_apply, smul_eq_mul, LinearMap.zero_apply] at h1
  rw [sum_inner, inner_zero_left, ← h1]
  exact sum_congr rfl fun j _ => real_inner_smul_left _ _ _

/-- **Theorem 4 of Cover (1965)**: let `n ≥ d` vectors `x i` in `ℝ^d` be in general position. The
number of functions `x i ↦ sign ⟪w, x i⟫` with the values `1`, `0`, `-1`, for `w ≠ 0`, is
`2 ∑_{k < d} ∑_{m < d - k} C(n, k) C(n - k - 1, m)`. The conditions `n ≥ d` and `w ≠ 0` are part of
this statement; see `card_signFunctions_add_one` and `card_signFunctions_of_le` for the numbers
without them. -/
theorem card_signFunctions {n d : ℕ} {x : Fin n → Pt d} (h : LinearGeneralPosition x)
    (hn : d ≤ n) :
    (univ.filter fun s : Fin n → SignType =>
      ∃ w : Pt d, w ≠ 0 ∧ ∀ i, s i = SignType.sign ⟪w, x i⟫).card =
        2 * ∑ k ∈ range d, ∑ m ∈ range (d - k), n.choose k * (n - k - 1).choose m := by
  have hd : finrank ℝ (Pt d) = d := finrank_euclideanSpace_fin
  have h1 := card_signs (E := Pt d) (f := fun i => (innerSL ℝ (x i)).toLinearMap) @h.innerSL
    (hd.symm ▸ hn)
  rw [hd] at h1
  rw [← h1]
  congr 1
  ext s
  rw [mem_filter, mem_filter]
  simp only [innerSL_eq_inner]

/-- For all vectors `w`, zero included, the number of functions of `card_signFunctions` is larger
by one. -/
theorem card_signFunctions_add_one {n d : ℕ} {x : Fin n → Pt d} (h : LinearGeneralPosition x)
    (hn : d ≤ n) :
    (univ.filter fun s : Fin n → SignType =>
      ∃ w : Pt d, ∀ i, s i = SignType.sign ⟪w, x i⟫).card =
        2 * ∑ k ∈ range d, ∑ m ∈ range (d - k), n.choose k * (n - k - 1).choose m + 1 := by
  rw [← card_signFunctions h hn]
  have hd : finrank ℝ (Pt d) = d := finrank_euclideanSpace_fin
  have h1 := card_signs_add_one (E := Pt d) (f := fun i => (innerSL ℝ (x i)).toLinearMap)
    @h.innerSL (hd.symm ▸ hn)
  simp only [innerSL_eq_inner] at h1
  exact h1

/-- For `n ≤ d` vectors in general position in `ℝ^d` all `3 ^ n` functions occur (display (15) of
the paper). -/
theorem card_signFunctions_of_le {n d : ℕ} {x : Fin n → Pt d} (h : LinearGeneralPosition x)
    (hn : n ≤ d) :
    (univ.filter fun s : Fin n → SignType =>
      ∃ w : Pt d, ∀ i, s i = SignType.sign ⟪w, x i⟫).card = 3 ^ n := by
  have h1 : (univ.filter fun s : Fin n → SignType =>
      ∃ w : Pt d, ∀ i, s i = SignType.sign ⟪w, x i⟫) = univ := by
    refine filter_eq_self.2 fun s _ => ?_
    have hd : finrank ℝ (Pt d) = d := finrank_euclideanSpace_fin
    obtain ⟨w, hw⟩ := exists_signs (E := Pt d) (f := fun i => (innerSL ℝ (x i)).toLinearMap)
      @h.innerSL (hd.symm ▸ hn) s
    exact ⟨w, fun i => by rw [hw i, innerSL_eq_inner]⟩
  have h3 : Fintype.card SignType = 3 := by decide
  rw [h1, card_univ, Fintype.card_fun, Fintype.card_fin, h3]

/-! ### The average number of extreme vectors -/

/-- **The average number of extreme vectors** (T. M. Cover 1965, display (39)): for `n + 1` vectors
in general position in `ℝ^d`, `d ≥ 1`, the average of the number of extreme vectors over all
separable dichotomies is `2 (n + 1) C(n, d - 1) / C(n + 1, d)`, with
`C = TopComb.separableCount`. -/
theorem sum_card_extreme_div {n d : ℕ} (hd : 0 < d) {x : Fin (n + 1) → Pt d}
    (h : LinearGeneralPosition x) :
    (∑ A ∈ univ.filter (StrictLinearSeparation x),
      ((univ.filter fun i => StrictLinearSeparation x (symmDiff A {i})).card : ℝ)) /
        (univ.filter (StrictLinearSeparation x)).card = averageExtreme (n + 1) d := by
  rw [card_linearSeparations h, averageExtreme, Nat.add_sub_cancel, ← Nat.cast_sum,
    sum_card_extreme hd h]
  push_cast
  rfl

end Youden.Cover
