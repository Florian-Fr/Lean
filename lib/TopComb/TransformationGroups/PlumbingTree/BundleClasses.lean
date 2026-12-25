module

public import TopComb.TransformationGroups.PlumbingTree.PairClasses

/-!
# The cohomology of the tangent disk bundle of the sphere and its Thom class

Let `E = E(τ_n)` be the tangent disk bundle of `Sⁿ` and `S = ∂E` the bundle of the unit vectors,
`n = m + 1 ≥ 2`. The sphere is the union of two disks, the plumbing disk `|x| ≤ 1` at one of the
centres and its complement, and `E` is trivial over both of them. This gives the integral Čech
cohomology of `(E, S)` and of `E` (G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), Section V.8):

* `TopComb.TangentDisk.bijective_pull_node`: `Ȟⁿ(E, S) → Ȟⁿ(Dⁿ × (Dⁿ, S^{n-1})) = ℤ` is an
  isomorphism for the chart over each plumbing disk.
* `TopComb.TangentDisk.exists_isGen_unit`, `TopComb.TangentDisk.exists_isGen_unit_top`,
  `TopComb.TangentDisk.subsingleton_coh_unit`: `Ȟⁱ(E, S) = ℤ` for `i = n, 2n`, and `0` otherwise.
* `TopComb.TangentDisk.exists_isGen_bundle`, `TopComb.TangentDisk.subsingleton_coh_bundle`:
  `Ȟⁿ(E) = ℤ` and `Ȟⁱ(E) = 0` for `i ≠ 0, n`.
-/

@[expose] public section

noncomputable section

open Set Metric Topology

open scoped unitInterval

namespace TopComb

variable {m : ℕ}

/-! ### Unions of two trivial pieces -/

section TwoPieces

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {S : Set X}
  {a b : PlumbingDisk m × PlumbingDisk m → X} (ha : IsClosedEmbedding a) (hb : IsClosedEmbedding b)
  (hS : IsClosed S) (haS : a ⁻¹' S = squareSide m) (hbS : b ⁻¹' S = squareSide m)
  (hab : range a ∪ range b = univ) (hba : ∀ p, b p ∈ range a ↔ ‖p.1.1‖ = 1)

/-- The part `S^{n-1} × Dⁿ` of the boundary of `Dⁿ × Dⁿ`. -/
def squareFront (m : ℕ) : Set (PlumbingDisk m × PlumbingDisk m) := {p | ‖p.1.1‖ = 1}

include ha hb hS hbS hab hba in
theorem bijective_pull_two (i : ℕ) : ∃ h : squareBoundary m ⊆ b ⁻¹' (S ∪ range a),
    Function.Bijective (pull hb.continuous h i) := by
  have h : b ⁻¹' (S ∪ range a) = squareBoundary m := by
    ext p
    rw [preimage_union, hbS]
    exact or_comm.trans (or_congr (hba p) Iff.rfl)
  exact ⟨h.ge, bijective_pull_of_union hb (hS.union ha.isClosed_range) h i (by
    rw [union_assoc, hab, union_univ])⟩

include ha hb hS hbS hab hba in
theorem subsingleton_coh_two {i : ℕ} (hi : i ≠ m + 1 + (m + 1)) :
    Subsingleton (Coh X (S ∪ range a) i) := by
  obtain ⟨h, h'⟩ := bijective_pull_two ha hb hS hbS hab hba i
  have := subsingleton_coh_squareBoundary hi
  exact h'.1.subsingleton

include ha hb hS haS hbS hab hba

/-- **The restriction to one of the two pieces** is an isomorphism in degree `n ≥ 2`. -/
theorem bijective_pull_piece (hm : 1 ≤ m) :
    Function.Bijective (pull ha.continuous haS.ge (m + 1)) := by
  have h₁ := subsingleton_coh_two ha hb hS hbS hab hba (i := m + 1) (by omega)
  have h₂ := subsingleton_coh_two ha hb hS hbS hab hba (i := m + 1 + 1) (by omega)
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨z, rfl⟩ := (exact_pull ha hS rfl haS (m + 1) x).1 hx
    rw [Subsingleton.elim z 0, map_zero]
  · obtain ⟨δ, hδ, -⟩ := exists_connecting ha hS rfl haS (m + 1)
    exact (hδ y).1 (Subsingleton.elim _ _)

/-- **The top degree `2n`** of a union of two pieces. -/
theorem exists_isGen_two_top (hm : 1 ≤ m) : ∃ x : Coh X S (m + 1 + (m + 1)), IsGen x := by
  obtain ⟨h, h'⟩ := bijective_pull_two ha hb hS hbS hab hba (m + 1 + (m + 1))
  obtain ⟨x, hx⟩ := exists_isGen_square m
  have h₁ := subsingleton_coh_squareSide (m := m) (i := m + 1 + (m + 1)) (by omega)
  have h₂ := subsingleton_coh_squareSide (m := m) (i := m + 1 + m) (by omega)
  obtain ⟨δ, -, hδ⟩ := exists_connecting ha hS rfl haS (m + 1 + m)
  have h₀ : S ⊆ id ⁻¹' (S ∪ range a) := subset_union_left
  have h₃ : Function.Bijective (pull continuous_id h₀ (m + 1 + (m + 1))) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
    · obtain ⟨z, rfl⟩ := (hδ x).1 hx
      rw [Subsingleton.elim z 0, map_zero]
    · exact (exact_pull ha hS rfl haS _ y).1 (Subsingleton.elim _ _)
  obtain ⟨y, rfl⟩ := h'.2 x
  exact ⟨_, (hx.of_map h').map h₃⟩

theorem subsingleton_coh_two_unit {i : ℕ} (hi : i ≠ m + 1) (hi' : i ≠ m + 1 + (m + 1)) :
    Subsingleton (Coh X S i) := by
  have h₁ := subsingleton_coh_two ha hb hS hbS hab hba hi'
  have h₂ := subsingleton_coh_squareSide (m := m) hi
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨z, rfl⟩ := (exact_pull ha hS rfl haS i x).1 (Subsingleton.elim _ _)
  rw [Subsingleton.elim z 0, map_zero]

end TwoPieces

/-! ### Passage to absolute groups -/

/-- **A contractible closed subset** `A = a(Z)` of a path connected space `X` does not change the
cohomology in positive degrees: `Ȟⁱ(X, A) ≅ Ȟⁱ(X)`. -/
theorem bijective_pull_forget {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    [CompactSpace X] [T2Space X] [PathConnectedSpace X] [CompactSpace Z] [T2Space Z]
    [ContractibleSpace Z] {a : Z → X} (ha : IsClosedEmbedding a) {i : ℕ} (hi : i ≠ 0)
    (h : ∅ ⊆ id ⁻¹' range a) : Function.Bijective
      (pull (A := (∅ : Set X)) (B := range a) continuous_id h i) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  have hB : ∅ ∪ range a = range a := empty_union _
  have hD : a ⁻¹' ∅ = ∅ := rfl
  obtain ⟨δ, h₁, h₂⟩ := exists_connecting ha isClosed_empty hB hD l
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨z, rfl⟩ := (h₂ x).1 hx
    refine (h₁ z).2 ?_
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · exact (bijective_pull_zero_of_pathConnected ha.continuous _).2 z
    · have := subsingleton_coh_contractible (X := Z) hl.ne'
      exact ⟨0, Subsingleton.elim _ _⟩
  · intro y
    have := subsingleton_coh_contractible (X := Z) hi
    exact (exact_pull ha isClosed_empty hB hD _ y).1 (Subsingleton.elim _ _)

instance contractibleSpace_plumbingDisk : ContractibleSpace (PlumbingDisk m) :=
  (convex_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1).contractibleSpace
    ⟨0, mem_closedBall_self zero_le_one⟩

theorem swap_preimage_side : Prod.swap ⁻¹' squareSide m = squareFront m := rfl

/-- The exchange of the factors `(Dⁿ, S^{n-1}) × Dⁿ → Dⁿ × (Dⁿ, S^{n-1})`. -/
theorem bijective_pull_swap (i : ℕ) : Function.Bijective
    (pull continuous_swap (swap_preimage_side (m := m)).ge i) :=
  bijective_pull_homeomorph (Homeomorph.prodComm _ _) swap_preimage_side

theorem subsingleton_coh_squareFront {i : ℕ} (hi : i ≠ m + 1) :
    Subsingleton (Coh (PlumbingDisk m × PlumbingDisk m) (squareFront m) i) :=
  have := subsingleton_coh_squareSide hi
  (bijective_pull_swap i).2.subsingleton

/-! ### The two disks of the sphere -/

namespace TangentDisk

variable {k : ℕ} (j : Fin k)

/-- The chart over the plumbing disk `|x| ≤ 1` at the `j`-th centre. -/
def nodeDisk (p : PlumbingDisk m × PlumbingDisk m) : TangentDisk (m + 1) :=
  nodeChart k j (p.1.1, p.2)

/-- The `j`-th centre is `(cos (πj/k), sin (πj/k), 0)`. -/
theorem nodeChart_zero_base (y : PlumbingDisk m) : (nodeChart k j (0, y)).val.1 =
    (Real.cos (Real.pi * j / k), Real.sin (Real.pi * j / k) • sphereBasePoint m) := by
  have h₁ : stereoHeight (nodeScale k • (0 : EuclideanSpace ℝ (Fin (m + 1)))) = 1 := by
    simp [stereoHeight]
  have h₂ : (poleChart (nodeScale k • (0 : EuclideanSpace ℝ (Fin (m + 1))), y)).val.1 = (1, 0) :=
    Prod.ext h₁ (by
      change (2 / (1 + ‖nodeScale k • (0 : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2)) •
        nodeScale k • (0 : EuclideanSpace ℝ (Fin (m + 1))) = 0
      rw [smul_zero, smul_zero])
  rw [nodeChart, val_rotate]
  change circleRotate _
    (poleChart (nodeScale k • (0 : EuclideanSpace ℝ (Fin (m + 1))), y)).val.1 = _
  rw [h₂]
  simp [circleRotate, nodeAngle]

/-- **The chart over the complement of the open plumbing disk** at the `j`-th centre. -/
def outerDisk (p : PlumbingDisk m × PlumbingDisk m) : TangentDisk (m + 1) :=
  rotate (nodeAngle k j) (poleChart ((nodeScale k)⁻¹ • p.1.1, p.2)).reflect

theorem continuous_nodeDisk : Continuous (nodeDisk (m := m) j) :=
  (continuous_nodeChart j).comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

theorem isClosedEmbedding_nodeDisk : IsClosedEmbedding (nodeDisk (m := m) j) :=
  (continuous_nodeDisk j).isClosedEmbedding fun p q h => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (nodeChart_injective j h)
    exact Prod.ext (Subtype.ext h₁) h₂

theorem isUnit_nodeDisk_iff (p : PlumbingDisk m × PlumbingDisk m) :
    (nodeDisk j p).IsUnit ↔ ‖p.2.1‖ = 1 := isUnit_nodeChart_iff _ _

theorem continuous_rotate_const (θ : ℝ) : Continuous (rotate (m := m) θ) :=
  (rotateHomeomorph θ).continuous

theorem reflect_injective {n : ℕ} : Function.Injective (reflect (n := n)) :=
  Function.LeftInverse.injective reflect_reflect

theorem isClosedEmbedding_outerDisk : IsClosedEmbedding (outerDisk (m := m) j) := by
  have hs := nodeScale_pos (lt_of_le_of_lt (Nat.zero_le _) j.2)
  refine Continuous.isClosedEmbedding ?_ fun p q h => ?_
  · have h₀ : Continuous fun p : PlumbingDisk m × PlumbingDisk m => p.1.1 :=
      continuous_subtype_val.comp continuous_fst
    have h : Continuous fun p : PlumbingDisk m × PlumbingDisk m => (nodeScale k)⁻¹ • p.1.1 :=
      h₀.const_smul (nodeScale k)⁻¹
    exact (continuous_rotate_const _).comp (continuous_reflect.comp (continuous_poleChart.comp
      (h.prodMk continuous_snd)))
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj (poleChart_injective (reflect_injective
      ((rotateHomeomorph _).injective h)))
    exact Prod.ext (Subtype.ext (smul_right_injective _ (inv_ne_zero hs.ne') h₁)) h₂

theorem isUnit_outerDisk_iff (p : PlumbingDisk m × PlumbingDisk m) :
    (outerDisk j p).IsUnit ↔ ‖p.2.1‖ = 1 := by
  rw [outerDisk, isUnit_rotate_iff, isUnit_reflect_iff, isUnit_poleChart_iff]

/-- The stereographic coordinates from the two poles are inverse to each other in norm. -/
theorem norm_mul_norm_of_reflect {n : ℕ} {w w' : EuclideanSpace ℝ (Fin n)}
    {y y' : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1}
    (h : (poleChart (w, y)).reflect = poleChart (w', y')) : ‖w‖ * ‖w'‖ = 1 := by
  have h₁ := congrArg height h
  rw [height_reflect, height_poleChart, height_poleChart, stereoHeight, stereoHeight] at h₁
  have h₂ := one_add_norm_sq_pos w
  have h₃ := one_add_norm_sq_pos w'
  rw [← neg_div, div_eq_div_iff h₂.ne' h₃.ne'] at h₁
  have h₄ : (‖w‖ * ‖w'‖) ^ 2 = 1 := by nlinarith
  exact (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 h₄

/-- **The complement of the open plumbing disk** is the image of the outer chart. -/
theorem range_outerDisk : range (outerDisk (m := m) j) = (GraphPlumbing.openNode m j)ᶜ := by
  have hs := nodeScale_pos (lt_of_le_of_lt (Nat.zero_le _) j.2)
  have hn : (GraphPlumbing.openNode m j) =
      {q | ∃ x y, ‖x‖ < 1 ∧ rotate (nodeAngle k j) (poleChart (nodeScale k • x, y)) = q} := by
    ext q
    constructor
    · rintro ⟨⟨x, y⟩, hx, rfl⟩
      exact ⟨x, y, hx, by rw [nodeChart]⟩
    · rintro ⟨x, y, hx, rfl⟩
      exact ⟨(x, y), hx, by rw [nodeChart]⟩
  rw [hn]
  ext q
  constructor
  · rintro ⟨⟨x, y⟩, rfl⟩ ⟨x', y', hx', h⟩
    have h₁ := norm_mul_norm_of_reflect ((rotateHomeomorph (nodeAngle k j)).injective h).symm
    rw [norm_smul, norm_smul, norm_inv, mul_mul_mul_comm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hs.ne'), one_mul] at h₁
    have h₂ := x.norm_le
    nlinarith [norm_nonneg x.1, norm_nonneg x']
  · intro hq
    set q' := rotate (-nodeAngle k j) q with hq'
    have hqq : rotate (nodeAngle k j) q' = q := by
      rw [hq', ← rotate_add, add_neg_cancel, rotate_zero]
    -- the coordinate of the reflected point is small
    have h₁ : q'.reflect.height ≠ -1 := by
      rw [height_reflect]
      intro h
      have h₁ : q'.height = 1 := neg_injective h
      have h₂ : q'.height ≠ -1 := by rw [h₁]; norm_num
      refine hq ⟨0, ⟨q'.coord, mem_closedBall_zero_iff.2 (norm_coord_le h₂)⟩, by simp, ?_⟩
      have h₃ := poleChart_stereo_coord h₂
      have h₄ : q'.stereo = 0 := by
        have h := norm_stereo_sq h₂
        rw [h₁, sub_self, zero_div] at h
        exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)
      have h₅ : ∀ y, poleChart (nodeScale k • (0 : EuclideanSpace ℝ (Fin (m + 1))), y) =
          poleChart (q'.stereo, y) := fun y => by rw [smul_zero, h₄]
      rw [h₅, h₃, hqq]
    have h₂ := poleChart_stereo_coord h₁
    set w := q'.reflect.stereo with hw
    have h₃ : ‖nodeScale k • w‖ ≤ 1 := by
      by_contra! h₃
      rw [norm_smul, Real.norm_of_nonneg hs.le] at h₃
      have hw₀ : 0 < ‖w‖ := by
        by_contra! h
        nlinarith [norm_nonneg w]
      have h₄ : q'.height ≠ -1 := by
        intro h
        have h₅ := norm_stereo_sq h₁
        rw [height_reflect, h, neg_neg, sub_self, zero_div] at h₅
        exact hw₀.ne' (pow_eq_zero_iff two_ne_zero |>.1 h₅)
      have h₅ := poleChart_stereo_coord h₄
      have h₆ := norm_mul_norm_of_reflect (((congrArg reflect h₅).trans h₂.symm))
      refine hq ⟨(nodeScale k)⁻¹ • q'.stereo,
        ⟨q'.coord, mem_closedBall_zero_iff.2 (norm_coord_le h₄)⟩, ?_, ?_⟩
      · rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_lt_one₀ hs]
        have h₇ : ‖q'.stereo‖ * (nodeScale k * ‖w‖) = nodeScale k := by
          rw [mul_left_comm, h₆, mul_one]
        nlinarith [norm_nonneg q'.stereo, norm_nonneg w,
          (pos_of_mul_pos_left (h₆ ▸ one_pos) hw₀.le : 0 < ‖q'.stereo‖)]
      · rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul, h₅, hqq]
    refine ⟨(⟨nodeScale k • w, mem_closedBall_zero_iff.2 h₃⟩,
      ⟨q'.reflect.coord, mem_closedBall_zero_iff.2 (norm_coord_le h₁)⟩), ?_⟩
    change rotate (nodeAngle k j) (poleChart ((nodeScale k)⁻¹ • nodeScale k • w, _)).reflect = q
    rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul, h₂, reflect_reflect, hqq]

theorem nodeDisk_mem_range_outerDisk_iff (p : PlumbingDisk m × PlumbingDisk m) :
    nodeDisk j p ∈ range (outerDisk (m := m) j) ↔ ‖p.1.1‖ = 1 := by
  rw [range_outerDisk]
  constructor
  · intro h
    refine le_antisymm p.1.norm_le (not_lt.1 fun h' => h ⟨(p.1.1, p.2), h', rfl⟩)
  · rintro h ⟨q, hq, hq'⟩
    have h₁ : q.1 = p.1.1 := (Prod.mk.inj (nodeChart_injective j hq')).1
    have h₂ : ‖q.1‖ < 1 := hq
    rw [h₁, h] at h₂
    exact lt_irrefl _ h₂

theorem range_nodeDisk_union : range (nodeDisk (m := m) j) ∪ range (outerDisk j) = univ := by
  refine eq_univ_of_forall fun q => ?_
  by_cases hq : q ∈ GraphPlumbing.openNode m j
  · obtain ⟨p, hp, rfl⟩ := hq
    exact .inl ⟨(⟨p.1, mem_closedBall_zero_iff.2 (le_of_lt hp)⟩, p.2), rfl⟩
  · exact .inr (by rw [range_outerDisk]; exact hq)

theorem outerDisk_mem_range_nodeDisk_iff (p : PlumbingDisk m × PlumbingDisk m) :
    outerDisk j p ∈ range (nodeDisk (m := m) j) ↔ ‖p.1.1‖ = 1 := by
  have hs := nodeScale_pos (lt_of_le_of_lt (Nat.zero_le _) j.2)
  constructor
  · rintro ⟨q, hq⟩
    have h₀ : ‖q.1.1‖ = 1 := (nodeDisk_mem_range_outerDisk_iff j q).1 ⟨p, hq.symm⟩
    have hq' : rotate (nodeAngle k j) (poleChart (nodeScale k • q.1.1, q.2)) = outerDisk j p := by
      rw [← hq, nodeDisk, nodeChart]
    have h₁ := norm_mul_norm_of_reflect ((rotateHomeomorph (nodeAngle k j)).injective hq').symm
    rwa [norm_smul, norm_smul, norm_inv, mul_mul_mul_comm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hs.ne'), one_mul, h₀, mul_one] at h₁
  · intro hp
    set r := (poleChart ((nodeScale k)⁻¹ • p.1.1, p.2)).reflect with hr
    have hn : ‖(nodeScale k)⁻¹ • p.1.1‖ = (nodeScale k)⁻¹ := by
      rw [norm_smul, hp, mul_one, norm_inv, Real.norm_of_nonneg hs.le]
    have h₁ : r.height ≠ -1 := by
      rw [hr, height_reflect, height_poleChart, stereoHeight, hn, ne_eq, neg_inj,
        div_eq_one_iff_eq (by positivity)]
      intro h
      have : 0 < (nodeScale k)⁻¹ ^ 2 := by positivity
      linarith
    have h₂ := poleChart_stereo_coord h₁
    have h₃ := norm_mul_norm_of_reflect h₂.symm
    rw [hn] at h₃
    have h₄ : ‖r.stereo‖ = nodeScale k := by
      rw [inv_mul_eq_iff_eq_mul₀ hs.ne', mul_one] at h₃
      exact h₃
    refine ⟨(⟨(nodeScale k)⁻¹ • r.stereo, mem_closedBall_zero_iff.2 ?_⟩,
      ⟨r.coord, mem_closedBall_zero_iff.2 (norm_coord_le h₁)⟩), ?_⟩
    · rw [norm_smul, h₄, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_cancel₀ hs.ne']
    · rw [nodeDisk, nodeChart]
      change rotate (nodeAngle k j) (poleChart (nodeScale k • (nodeScale k)⁻¹ • r.stereo, _)) =
        rotate (nodeAngle k j) r
      rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul, h₂]

/-! ### The groups of `(E, S)` -/

variable (m) in
/-- The unit vectors `S = ∂E`. -/
def unitSet : Set (TangentDisk (m + 1)) := {q | q.IsUnit}

theorem isClosed_unitSet : IsClosed (unitSet m) := isClosed_isUnit

theorem nodeDisk_preimage_unitSet : nodeDisk j ⁻¹' unitSet m = squareSide m :=
  Set.ext (isUnit_nodeDisk_iff j)

theorem outerDisk_preimage_unitSet : outerDisk j ⁻¹' unitSet m = squareSide m :=
  Set.ext (isUnit_outerDisk_iff j)

/-- **`Ȟⁿ(E, S) ≅ Ȟⁿ(Dⁿ × (Dⁿ, S^{n-1}))`** by the chart over the `j`-th plumbing disk, `n ≥ 2`. -/
theorem bijective_pull_nodeDisk (hm : 1 ≤ m) : Function.Bijective
    (pull (continuous_nodeDisk (m := m) j) (nodeDisk_preimage_unitSet j).ge (m + 1)) :=
  bijective_pull_piece (isClosedEmbedding_nodeDisk j) (isClosedEmbedding_outerDisk j)
    isClosed_unitSet (nodeDisk_preimage_unitSet j) (outerDisk_preimage_unitSet j)
    (range_nodeDisk_union j) (outerDisk_mem_range_nodeDisk_iff j) hm

/-- **`Ȟⁿ(E, S) ≅ Ȟⁿ(Dⁿ × (Dⁿ, S^{n-1}))`** by the chart over the complement of the `j`-th
plumbing disk, `n ≥ 2`. -/
theorem bijective_pull_outerDisk (hm : 1 ≤ m) : Function.Bijective
    (pull (isClosedEmbedding_outerDisk (m := m) j).continuous
      (outerDisk_preimage_unitSet j).ge (m + 1)) :=
  bijective_pull_piece (isClosedEmbedding_outerDisk j) (isClosedEmbedding_nodeDisk j)
    isClosed_unitSet (outerDisk_preimage_unitSet j) (nodeDisk_preimage_unitSet j)
    (by rw [union_comm, range_nodeDisk_union]) (nodeDisk_mem_range_outerDisk_iff j) hm

/-- **`Ȟⁿ(E, S) = ℤ`**, `n ≥ 2`: its generators are the Thom classes. -/
theorem exists_isGen_unit (hm : 1 ≤ m) : ∃ U : Coh (TangentDisk (m + 1)) (unitSet m) (m + 1),
    IsGen U := by
  obtain ⟨x, hx⟩ := exists_isGen_disk m
  obtain ⟨y, rfl⟩ := (bijective_pull_sideIncl (diskCentre m) (m + 1)).2 x
  have hy := hx.of_map (bijective_pull_sideIncl (diskCentre m) (m + 1))
  obtain ⟨z, rfl⟩ := (bijective_pull_nodeDisk (0 : Fin 1) hm).2 y
  exact ⟨z, hy.of_map (bijective_pull_nodeDisk (0 : Fin 1) hm)⟩

/-- **`Ȟ²ⁿ(E, S) = ℤ`**, `n ≥ 2`. -/
theorem exists_isGen_unit_top (hm : 1 ≤ m) :
    ∃ x : Coh (TangentDisk (m + 1)) (unitSet m) (m + 1 + (m + 1)), IsGen x :=
  let j : Fin 1 := 0
  exists_isGen_two_top (isClosedEmbedding_nodeDisk j) (isClosedEmbedding_outerDisk j)
    isClosed_unitSet (nodeDisk_preimage_unitSet j) (outerDisk_preimage_unitSet j)
    (range_nodeDisk_union j) (outerDisk_mem_range_nodeDisk_iff j) hm

/-- **`Ȟⁱ(E, S) = 0`** for `i ≠ n, 2n`. -/
theorem subsingleton_coh_unit {i : ℕ} (hi : i ≠ m + 1) (hi' : i ≠ m + 1 + (m + 1)) :
    Subsingleton (Coh (TangentDisk (m + 1)) (unitSet m) i) :=
  let j : Fin 1 := 0
  subsingleton_coh_two_unit (isClosedEmbedding_nodeDisk j) (isClosedEmbedding_outerDisk j)
    isClosed_unitSet (nodeDisk_preimage_unitSet j) (outerDisk_preimage_unitSet j)
    (range_nodeDisk_union j) (outerDisk_mem_range_nodeDisk_iff j) hi hi'

/-! ### The groups of `E` -/

instance pathConnectedSpace_bundle : PathConnectedSpace (TangentDisk (m + 1)) := by
  let j : Fin 1 := 0
  rw [pathConnectedSpace_iff_univ, ← range_nodeDisk_union (m := m) j]
  refine (isPathConnected_range (continuous_nodeDisk j)).union
    (isPathConnected_range (isClosedEmbedding_outerDisk j).continuous) ?_
  obtain ⟨x, hx⟩ := NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin (m + 1)))).2
    (zero_le_one (α := ℝ))
  have hx' : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
  exact ⟨nodeDisk j (⟨x, mem_closedBall_zero_iff.2 hx'.le⟩, diskCentre m), mem_range_self _,
    (nodeDisk_mem_range_outerDisk_iff j _).2 hx'⟩

theorem nodeDisk_preimage_range : nodeDisk j ⁻¹' range (outerDisk j) = squareFront m :=
  Set.ext (nodeDisk_mem_range_outerDisk_iff j)

/-- **`Ȟⁱ(E, E|D') ≅ Ȟⁱ((Dⁿ, S^{n-1}) × Dⁿ)`**, where `D'` is the complement of the open plumbing
disk at the `j`-th centre. -/
theorem bijective_pull_nodeDisk_outer (i : ℕ) : Function.Bijective
    (pull (continuous_nodeDisk j) (nodeDisk_preimage_range (m := m) j).ge i) :=
  bijective_pull_of_union (isClosedEmbedding_nodeDisk j)
    (isClosedEmbedding_outerDisk j).isClosed_range (nodeDisk_preimage_range j) i
      (by rw [union_comm, range_nodeDisk_union])

/-- **`Ȟⁱ(E, E|D') ≅ Ȟⁱ(E)`** in positive degrees. -/
theorem bijective_pull_forget_outer {i : ℕ} (hi : i ≠ 0) : Function.Bijective
    (pull (A := ∅) (B := range (outerDisk (m := m) j)) continuous_id (empty_subset _) i) :=
  bijective_pull_forget (isClosedEmbedding_outerDisk j) hi (empty_subset _)

/-- **`Ȟⁱ(E) = 0`** for `i ≠ 0, n`. -/
theorem subsingleton_coh_bundle {i : ℕ} (hi : i ≠ 0) (hi' : i ≠ m + 1) :
    Subsingleton (Coh (TangentDisk (m + 1)) ∅ i) := by
  have := subsingleton_coh_squareFront hi'
  have := (bijective_pull_nodeDisk_outer (m := m) (0 : Fin 1) i).1.subsingleton
  exact (bijective_pull_forget_outer (m := m) (0 : Fin 1) hi).2.subsingleton

/-! ### The collapse onto a plumbing disk -/

/-- **The collapse** `Ȟⁱ(Dⁿ × (Dⁿ, S^{n-1})) → Ȟⁱ(E)` onto the plumbing disk at the `j`-th centre,
with the factors exchanged: the composition of `Ȟⁱ(Dⁿ × (Dⁿ, S^{n-1})) ≅ Ȟⁱ((Dⁿ, S^{n-1}) × Dⁿ) ≅
Ȟⁱ(E, E|D') → Ȟⁱ(E)`. -/
def collapse (i : ℕ) : Coh (PlumbingDisk m × PlumbingDisk m) (squareSide m) i →ₗ[ℤ]
    Coh (TangentDisk (m + 1)) ∅ i :=
  pull (A := ∅) (B := range (outerDisk (m := m) j)) continuous_id (empty_subset _) i ∘ₗ
    (LinearEquiv.ofBijective _ (bijective_pull_nodeDisk_outer (m := m) j i)).symm.toLinearMap ∘ₗ
      pull continuous_swap (swap_preimage_side (m := m)).ge i

/-- The collapse of `x` is the restriction of the class `a` of `(E, E|D')` over `x`. -/
theorem collapse_eq {i : ℕ} (x : Coh (PlumbingDisk m × PlumbingDisk m) (squareSide m) i)
    (a : Coh (TangentDisk (m + 1)) (range (outerDisk (m := m) j)) i)
    (h : pull (continuous_nodeDisk j) (nodeDisk_preimage_range (m := m) j).ge i a =
      pull continuous_swap (swap_preimage_side (m := m)).ge i x) :
    collapse j i x = pull continuous_id (empty_subset _) i a := by
  refine congrArg (pull continuous_id (empty_subset _) i) ?_
  change (LinearEquiv.ofBijective _ (bijective_pull_nodeDisk_outer (m := m) j i)).symm
    (pull continuous_swap (swap_preimage_side (m := m)).ge i x) = a
  rw [LinearEquiv.symm_apply_eq]
  exact h.symm

theorem bijective_collapse {i : ℕ} (hi : i ≠ 0) : Function.Bijective (collapse (m := m) j i) :=
  (bijective_pull_forget_outer j hi).comp
    ((LinearEquiv.ofBijective _ (bijective_pull_nodeDisk_outer j i)).symm.bijective.comp
      (bijective_pull_swap i))

/-- **`Ȟⁿ(E) = ℤ`**. -/
theorem exists_isGen_bundle (m : ℕ) : ∃ V : Coh (TangentDisk (m + 1)) ∅ (m + 1), IsGen V := by
  obtain ⟨x, hx⟩ := exists_isGen_disk m
  obtain ⟨y, rfl⟩ := (bijective_pull_sideIncl (diskCentre m) (m + 1)).2 x
  have hy := hx.of_map (bijective_pull_sideIncl (diskCentre m) (m + 1))
  exact ⟨_, hy.map (bijective_collapse (0 : Fin 1) (Nat.succ_ne_zero m))⟩

/-! ### Independence of the centre -/

theorem continuous_rotate_uncurry :
    Continuous fun p : ℝ × TangentDisk (m + 1) => rotate p.1 p.2 := continuous_rotate

/-- **The charts over all plumbing disks are homotopic**: the restriction of a class of `(E, S)` to
the plumbing disk does not depend on the centre. -/
theorem pull_nodeDisk_eq (j j' : Fin k) (i : ℕ) (U : Coh (TangentDisk (m + 1)) (unitSet m) i) :
    pull (continuous_nodeDisk j) (nodeDisk_preimage_unitSet j).ge i U =
      pull (continuous_nodeDisk j') (nodeDisk_preimage_unitSet j').ge i U := by
  let F (q : I × (PlumbingDisk m × PlumbingDisk m)) : TangentDisk (m + 1) :=
    rotate (nodeAngle k j + q.1.1 * (nodeAngle k j' - nodeAngle k j))
      (poleChart (nodeScale k • q.2.1.1, q.2.2))
  have hF : Continuous F := by
    have h₀ : Continuous fun q : I × (PlumbingDisk m × PlumbingDisk m) => q.2.1.1 :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
    have h₁ : Continuous fun q : I × (PlumbingDisk m × PlumbingDisk m) =>
        poleChart (nodeScale k • q.2.1.1, q.2.2) :=
      continuous_poleChart.comp ((h₀.const_smul (nodeScale k)).prodMk
        (continuous_snd.comp continuous_snd))
    have h₂ : Continuous fun q : I × (PlumbingDisk m × PlumbingDisk m) =>
        nodeAngle k j + q.1.1 * (nodeAngle k j' - nodeAngle k j) :=
      continuous_const.add ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
    exact continuous_rotate_uncurry.comp (h₂.prodMk h₁)
  refine pull_eq_of_homotopy (continuous_nodeDisk j) (continuous_nodeDisk j') hF (fun p => ?_)
    (fun p => ?_) (fun t p hp => ?_) _ _ U
  · change rotate (nodeAngle k j + 0 * _) _ = _
    rw [zero_mul, add_zero, nodeDisk, nodeChart]
  · change rotate (nodeAngle k j + 1 * _) _ = _
    rw [one_mul, add_sub_cancel, nodeDisk, nodeChart]
  · change (rotate _ _).IsUnit
    rw [isUnit_rotate_iff, isUnit_poleChart_iff]
    exact hp

/-- **The collapses onto all plumbing disks agree.** -/
theorem collapse_eq_collapse (j j' : Fin k) (i : ℕ)
    (x : Coh (PlumbingDisk m × PlumbingDisk m) (squareSide m) i) :
    collapse j i x = collapse j' i x := by
  obtain ⟨a, ha⟩ := (bijective_pull_nodeDisk_outer (m := m) j i).2
    (pull continuous_swap (swap_preimage_side (m := m)).ge i x)
  let θ := nodeAngle k j - nodeAngle k j'
  have hr : ∀ p, rotate θ (nodeDisk (m := m) j' p) = nodeDisk j p := fun p => by
    rw [nodeDisk, nodeDisk, nodeChart, nodeChart, ← rotate_add, sub_add_cancel]
  have ho : range (outerDisk (m := m) j') ⊆ rotate θ ⁻¹' range (outerDisk (m := m) j) := by
    rintro _ ⟨p, rfl⟩
    exact ⟨p, by
      rw [outerDisk, outerDisk, ← rotate_add, sub_add_cancel]⟩
  have h₁ := collapse_eq j x a ha
  have h₂ := collapse_eq j' x (pull (continuous_rotate_const θ) ho i a) (by
    rw [pull_pull (continuous_nodeDisk j') (continuous_rotate_const θ) (continuous_nodeDisk j) hr
      _ ho (nodeDisk_preimage_range j).ge]
    exact ha)
  rw [h₁, h₂, pull_pull continuous_id (continuous_rotate_const θ) (continuous_rotate_const θ)
    (fun _ => rfl) (empty_subset _) ho (empty_subset _)]
  refine pull_eq_of_homotopy continuous_id (continuous_rotate_const θ)
    (F := fun q : I × TangentDisk (m + 1) => rotate (q.1.1 * θ) q.2)
    (continuous_rotate_uncurry.comp (((continuous_subtype_val.comp continuous_fst).mul
      continuous_const).prodMk continuous_snd)) (fun p => ?_) (fun p => ?_)
      (fun _ _ (h : _ ∈ (∅ : Set _)) => h.elim) _ _ a
  · change rotate (0 * θ) p = p
    rw [zero_mul, rotate_zero]
  · change rotate (1 * θ) p = _
    rw [one_mul]

end TangentDisk

end TopComb
