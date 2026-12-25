module

public import TopComb.TransformationGroups.PlumbingTree.Basic

/-!
# The fixed point set of a reflection on a plumbing

Let `A ∈ O(n - 1)` be the reflection that changes the sign of the last coordinate. Its fixed point
set on `P^{2n}(T)` is `P^{2(n-1)}(T)`, and its fixed point set on `∂P^{2n}(T)` is
`∂P^{2(n-1)}(T)` (compare G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), p. 272, for the chain `A_k`). Here `n = m + 2`.

* `TopComb.lastReflection m`: the reflection in `O(m + 1)`.
* `TopComb.TangentDisk.extend`: the inclusion `E(τ_{n-1}) → E(τ_n)` of `ℝⁿ⁻¹ ⊆ ℝⁿ`; the charts of
  the plumbing disks are compatible with it (`TopComb.TangentDisk.nodeChart_extend`).
* `TopComb.GraphPlumbing.fixedPointsHomeomorph`: `P^{2(m+1)}(T) ≈ P^{2(m+2)}(T)^A`.
* `TopComb.GraphPlumbing.extend_mem_boundary_iff`: it carries the boundary to the fixed points in
  the boundary.
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix

open scoped RealInnerProductSpace

namespace TopComb

open TangentDisk (nodeChart ballSmul)

variable {m k : ℕ} {T : SimpleGraph (Fin k)}

/-! ### The inclusion of `ℝⁿ⁻¹` in `ℝⁿ` -/

/-- The inclusion `ℝⁿ → ℝⁿ⁺¹`, `x ↦ (x, 0)`. -/
def padSnoc {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc x.ofLp 0 : Fin (n + 1) → ℝ)

section SnocZero

variable {n : ℕ}

@[simp] theorem padSnoc_castSucc (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    padSnoc x i.castSucc = x i := by simp [padSnoc]

@[simp] theorem padSnoc_last (x : EuclideanSpace ℝ (Fin n)) : padSnoc x (Fin.last n) = 0 := by
  simp [padSnoc]

theorem padSnoc_injective : Function.Injective (padSnoc (n := n)) := fun x y h => by
  ext i
  rw [← padSnoc_castSucc x i, h, padSnoc_castSucc]

theorem inner_padSnoc (x y : EuclideanSpace ℝ (Fin n)) : ⟪padSnoc x, padSnoc y⟫ = ⟪x, y⟫ := by
  simp [PiLp.inner_apply, Fin.sum_univ_castSucc]

theorem norm_padSnoc (x : EuclideanSpace ℝ (Fin n)) : ‖padSnoc x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_padSnoc,
    real_inner_self_eq_norm_sq]

theorem padSnoc_add (x y : EuclideanSpace ℝ (Fin n)) :
    padSnoc (x + y) = padSnoc x + padSnoc y := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

theorem padSnoc_sub (x y : EuclideanSpace ℝ (Fin n)) :
    padSnoc (x - y) = padSnoc x - padSnoc y := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

theorem padSnoc_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    padSnoc (c • x) = c • padSnoc x := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

theorem padSnoc_sphereBasePoint : padSnoc (sphereBasePoint m) = sphereBasePoint (m + 1) := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [sphereBasePoint]
  · rw [padSnoc_castSucc]
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [Fin.castSucc_zero]
      simp [sphereBasePoint]
    · rw [Fin.castSucc_succ]
      simp [sphereBasePoint]

theorem padSnoc_zero (x : EuclideanSpace ℝ (Fin (m + 1))) : padSnoc x 0 = x 0 :=
  padSnoc_castSucc x 0

theorem continuous_padSnoc : Continuous (padSnoc (n := n)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simpa using continuous_const
  · simpa using PiLp.continuous_apply 2 _ i

theorem exists_padSnoc {x : EuclideanSpace ℝ (Fin (n + 1))} (h : x (Fin.last n) = 0) :
    ∃ y, padSnoc y = x := by
  refine ⟨WithLp.toLp 2 fun i => x i.castSucc, ?_⟩
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [padSnoc_last, h]
  · rw [padSnoc_castSucc]

end SnocZero

/-! ### The reflection -/

variable (m) in
/-- **The reflection in `O(m + 1)`** that changes the sign of the last coordinate. -/
def lastReflection : orthogonalGroup (Fin (m + 1)) ℝ :=
  ⟨Matrix.diagonal fun i => if i = Fin.last m then -1 else 1, by
    rw [mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    ext i
    split_ifs <;> norm_num⟩

theorem orthogonalSucc_lastReflection_smul_eq_iff (x : EuclideanSpace ℝ (Fin (m + 2))) :
    orthogonalSucc (m + 1) (lastReflection m) • x = x ↔ x (Fin.last (m + 1)) = 0 := by
  have h (i : Fin (m + 2)) : (orthogonalSucc (m + 1) (lastReflection m) • x) i =
      (if i = Fin.last (m + 1) then -1 else 1) * x i := by
    rw [ofLp_orthogonalGroup_smul, coe_orthogonalSucc]
    have h₁ : blockExtend (lastReflection m : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) =
        Matrix.diagonal fun i => if i = Fin.last (m + 1) then -1 else 1 := by
      ext i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simp [blockExtend]
      · simp [blockExtend, (Fin.succ_ne_zero j).symm]
      · simp [blockExtend]
      · simp [blockExtend, Matrix.diagonal_apply, lastReflection, ← Fin.succ_last]
    rw [h₁, Matrix.mulVec_diagonal]
  constructor
  · intro h'
    have h₁ := h (Fin.last (m + 1))
    rw [h', ite_eq_left rfl] at h₁
    linarith
  · intro h'
    ext i
    rw [h]
    split_ifs with hi
    · rw [hi, h', mul_zero]
    · rw [one_mul]

/-! ### The inclusion of the tangent disk bundles -/

namespace TangentDisk

/-- **The inclusion `E(τ_n) → E(τ_{n+1})`** induced by `ℝⁿ ⊆ ℝⁿ⁺¹`. -/
def extend {n : ℕ} (p : TangentDisk n) : TangentDisk (n + 1) :=
  mk ((p.val.1.1, padSnoc p.val.1.2), (p.val.2.1, padSnoc p.val.2.2)) (by
    refine ⟨?_, ?_, ?_⟩
    · change _ + ‖padSnoc _‖ ^ 2 = 1
      rw [norm_padSnoc]; exact p.val_mem.1
    · change _ + ‖padSnoc _‖ ^ 2 ≤ 1
      rw [norm_padSnoc]; exact p.val_mem.2.1
    · change _ + ⟪padSnoc _, padSnoc _⟫ = 0
      rw [inner_padSnoc]; exact p.val_mem.2.2)

variable {n : ℕ}

@[simp] theorem val_extend (p : TangentDisk n) : p.extend.val =
    ((p.val.1.1, padSnoc p.val.1.2), (p.val.2.1, padSnoc p.val.2.2)) := rfl

theorem extend_injective : Function.Injective (extend (n := n)) := fun p q h => by
  have h₁ := congrArg val h
  rw [val_extend, val_extend] at h₁
  simp only [Prod.mk.injEq] at h₁
  exact val_injective (Prod.ext (Prod.ext h₁.1.1 (padSnoc_injective h₁.1.2))
    (Prod.ext h₁.2.1 (padSnoc_injective h₁.2.2)))

theorem continuous_extend : Continuous (extend (n := n)) := by
  have h := continuous_val (n := n)
  exact continuous_mk ((h.fst.fst.prodMk (continuous_padSnoc.comp h.fst.snd)).prodMk
    (h.snd.fst.prodMk (continuous_padSnoc.comp h.snd.snd))) _

theorem isUnit_extend_iff {p : TangentDisk n} : p.extend.IsUnit ↔ p.IsUnit := by
  rw [IsUnit, IsUnit, val_extend, norm_padSnoc]

/-- The inclusion of the ball. -/
def ballExtend (y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨padSnoc y.1, by
    rw [mem_closedBall_zero_iff, norm_padSnoc]
    exact mem_closedBall_zero_iff.1 y.2⟩

theorem poleChart_extend (x : EuclideanSpace ℝ (Fin n))
    (y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    poleChart (padSnoc x, ballExtend y) = (poleChart (x, y)).extend := by
  have h (z : EuclideanSpace ℝ (Fin n)) (a : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
      sphereTransport a (padSnoc z) (padSnoc y) =
        ((sphereTransport a z y).1, padSnoc (sphereTransport a z y).2) := by
    rw [sphereTransport, sphereTransport, inner_padSnoc, padSnoc_sub, padSnoc_smul]
  refine val_injective ?_
  rw [val_extend]
  change ((stereoHeight (padSnoc x), (2 / (1 + ‖padSnoc x‖ ^ 2)) • padSnoc x),
    sphereTransport (stereoHeight (padSnoc x)) ((2 / (1 + ‖padSnoc x‖ ^ 2)) • padSnoc x)
      (padSnoc y.1)) = ((stereoHeight x, padSnoc ((2 / (1 + ‖x‖ ^ 2)) • x)),
        ((sphereTransport (stereoHeight x) ((2 / (1 + ‖x‖ ^ 2)) • x) y.1).1,
          padSnoc (sphereTransport (stereoHeight x) ((2 / (1 + ‖x‖ ^ 2)) • x) y.1).2))
  rw [stereoHeight, stereoHeight, norm_padSnoc, ← padSnoc_smul, h]

theorem circleRotate_extend (θ : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin (m + 1))) :
    circleRotate θ (p.1, padSnoc p.2) = ((circleRotate θ p).1, padSnoc (circleRotate θ p).2) := by
  rw [circleRotate, circleRotate, padSnoc_add, padSnoc_smul, padSnoc_sphereBasePoint]
  simp only [padSnoc_zero]

theorem rotate_extend (θ : ℝ) (p : TangentDisk (m + 1)) :
    rotate θ p.extend = (rotate θ p).extend :=
  val_injective (Prod.ext (circleRotate_extend θ p.val.1) (circleRotate_extend θ p.val.2))

/-- **The charts of the plumbing disks are compatible with the inclusion.** -/
theorem nodeChart_extend (j : Fin k) (x : EuclideanSpace ℝ (Fin (m + 1)))
    (y : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    nodeChart k j (padSnoc x, ballExtend y) = (nodeChart k j (x, y)).extend := by
  rw [nodeChart, nodeChart, ← rotate_extend, ← poleChart_extend, padSnoc_smul]

/-- **The fixed points of the reflection on `E(τ_n)`**. -/
theorem reflection_smul_eq_iff {p : TangentDisk (m + 2)} :
    orthogonalSucc (m + 1) (lastReflection m) • p = p ↔ p ∈ range extend := by
  constructor
  · intro h
    have h₁ := congrArg val h
    rw [val_smul] at h₁
    obtain ⟨x, hx⟩ := exists_padSnoc ((orthogonalSucc_lastReflection_smul_eq_iff _).1
      (congrArg (fun q => q.1.2) h₁))
    obtain ⟨y, hy⟩ := exists_padSnoc ((orthogonalSucc_lastReflection_smul_eq_iff _).1
      (congrArg (fun q => q.2.2) h₁))
    have hp := p.val_mem
    refine ⟨mk ((p.val.1.1, x), (p.val.2.1, y)) ⟨?_, ?_, ?_⟩, ?_⟩
    · change _ + ‖x‖ ^ 2 = 1
      rw [← norm_padSnoc, hx]; exact hp.1
    · change _ + ‖y‖ ^ 2 ≤ 1
      rw [← norm_padSnoc, hy]; exact hp.2.1
    · change _ + ⟪x, y⟫ = 0
      rw [← inner_padSnoc, hx, hy]; exact hp.2.2
    · exact val_injective (Prod.ext (Prod.ext rfl hx) (Prod.ext rfl hy))
  · rintro ⟨q, rfl⟩
    refine val_injective ?_
    rw [val_smul, val_extend]
    refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_) <;>
      exact (orthogonalSucc_lastReflection_smul_eq_iff _).2 (padSnoc_last _)

end TangentDisk

open TangentDisk (ballExtend)

/-- The identification along the edges restricts to the identification in one dimension less. -/
theorem graphGlue_extend_iff {p q : Fin k × TangentDisk (m + 1)} :
    GraphGlue T (p.1, p.2.extend) (q.1, q.2.extend) ↔ GraphGlue T p q := by
  constructor
  · rintro ⟨ha, x, y, hp, hq⟩
    change p.2.extend = nodeChart k q.1 (x.1, y) at hp
    change q.2.extend = nodeChart k p.1 (y.1, x) at hq
    have h := TangentDisk.nodeChart_smul q.1 (lastReflection m) (x.1, y)
    rw [← hp, TangentDisk.reflection_smul_eq_iff.2 ⟨_, rfl⟩, hp] at h
    have h₁ := Prod.mk.inj (TangentDisk.nodeChart_injective q.1 h)
    obtain ⟨x', hx⟩ := exists_padSnoc ((orthogonalSucc_lastReflection_smul_eq_iff _).1 h₁.1)
    obtain ⟨y', hy⟩ := exists_padSnoc ((orthogonalSucc_lastReflection_smul_eq_iff _).1
      (congrArg Subtype.val h₁.2))
    let x₁ : PlumbingDisk m := ⟨x', by
      rw [mem_closedBall_zero_iff, ← norm_padSnoc, hx]; exact x.norm_le⟩
    let y₁ : PlumbingDisk m := ⟨y', by
      rw [mem_closedBall_zero_iff, ← norm_padSnoc, hy]; exact y.norm_le⟩
    have hx' : ballExtend x₁ = x := Subtype.ext hx
    have hy' : ballExtend y₁ = y := Subtype.ext hy
    rw [← hx', ← hy'] at hp hq
    refine ⟨ha, x₁, y₁, TangentDisk.extend_injective ?_, TangentDisk.extend_injective ?_⟩
    · exact hp.trans (TangentDisk.nodeChart_extend q.1 x₁.1 y₁)
    · exact hq.trans (TangentDisk.nodeChart_extend p.1 y₁.1 x₁)
  · rintro ⟨ha, x, y, hp, hq⟩
    refine ⟨ha, ballExtend x, ballExtend y, ?_, ?_⟩
    · exact (congrArg _ hp).trans (TangentDisk.nodeChart_extend q.1 x.1 y).symm
    · exact (congrArg _ hq).trans (TangentDisk.nodeChart_extend p.1 y.1 x).symm

namespace GraphPlumbing

/-- **The inclusion `P^{2n}(T) → P^{2(n+1)}(T)`**, `n = m + 1`. -/
def extend : GraphPlumbing m T → GraphPlumbing (m + 1) T :=
  Quotient.map (fun p => (p.1, p.2.extend)) fun _ _ h =>
    h.imp (fun h => by rw [h]) graphGlue_extend_iff.2

theorem extend_piece (v : Fin k) (p : TangentDisk (m + 1)) :
    extend (piece (T := T) v p) = piece v p.extend := rfl

theorem continuous_extend : Continuous (extend (m := m) (T := T)) := by
  refine isQuotientMap_mk.continuous_iff.2 ?_
  exact continuous_mk.comp (continuous_fst.prodMk
    (TangentDisk.continuous_extend.comp continuous_snd))

theorem extend_injective : Function.Injective (extend (m := m) (T := T)) := by
  intro z z' h
  obtain ⟨⟨v, p⟩, rfl⟩ := surjective_mk z
  obtain ⟨⟨w, q⟩, rfl⟩ := surjective_mk z'
  refine mk_eq_iff.2 ((mk_eq_iff.1 h).imp (fun h' => ?_) graphGlue_extend_iff.1)
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h'
  exact Prod.ext h₁ (TangentDisk.extend_injective h₂)

/-- **The image is the fixed point set of the reflection.** -/
theorem range_extend : range (extend (m := m) (T := T)) =
    {z | lastReflection m • z = z} := by
  ext z
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨v, p, rfl⟩ := exists_piece z
    change lastReflection m • piece v p.extend = piece v p.extend
    rw [smul_piece, TangentDisk.reflection_smul_eq_iff.2 ⟨p, rfl⟩]
  · intro h
    obtain ⟨v, p, rfl⟩ := exists_piece z
    obtain ⟨q, rfl⟩ := TangentDisk.reflection_smul_eq_iff.1 (piece_injective v h)
    exact ⟨piece v q, rfl⟩

variable (m T) in
/-- **The fixed point set of a reflection** of `O(n - 1)` on `P^{2n}(T)` is `P^{2(n-1)}(T)`,
`n = m + 2`. -/
def fixedPointsHomeomorph : GraphPlumbing m T ≃ₜ
    {z : GraphPlumbing (m + 1) T | lastReflection m • z = z} :=
  (continuous_extend.isClosedEmbedding extend_injective).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr range_extend)

theorem fixedPointsHomeomorph_apply (z : GraphPlumbing m T) :
    (fixedPointsHomeomorph m T z : GraphPlumbing (m + 1) T) = extend z := rfl

/-- **The fixed point set on the boundary** is the boundary of the fixed point set. -/
theorem extend_mem_boundary_iff {z : GraphPlumbing m T} :
    extend z ∈ graphPlumbingBoundary (m + 1) T ↔ z ∈ graphPlumbingBoundary m T := by
  constructor
  · intro h v p hp
    exact TangentDisk.isUnit_extend_iff.1 (h v p.extend (by rw [← extend_piece, hp]))
  · intro h v p hp
    have h₁ : lastReflection m • piece (T := T) v p = piece v p := by
      rw [hp]
      exact range_extend.subset (mem_range_self z)
    obtain ⟨q, rfl⟩ := TangentDisk.reflection_smul_eq_iff.1 (piece_injective v h₁)
    exact TangentDisk.isUnit_extend_iff.2 (h v q (extend_injective hp))

end GraphPlumbing

end TopComb
