module

public import TopComb.Cech.ManifoldCells
public import TopComb.TransformationGroups.SmoothSpecial.OrbitManifold
public import TopComb.TransformationGroups.ContractibleManifolds.OrthogonalActions

/-!
# Manifolds with a given boundary, and the corner of a plumbing

Local tools for the manifold structure of plumbings (G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972), Section V.8).

* `TopComb.IsBordered X B k`: `X` is a topological manifold with boundary of dimension `k + 1` and
  its boundary is the set `B`. The condition is local (`TopComb.IsBordered.of_forall_exists`,
  `TopComb.IsBordered.of_isOpenEmbedding`) and holds for balls and for products with Euclidean
  spaces.
* `TopComb.isLocallyEuclideanAt_manifoldBoundary`: the boundary of a manifold with boundary of
  dimension `k + 1` is locally Euclidean of dimension `k`.
* `TopComb.isBordered_cornerSet`: the union `{|x| ≤ 1 or |y| ≤ 1}` of `Dⁿ × ℝⁿ` and `ℝⁿ × Dⁿ` in
  `ℝⁿ × ℝⁿ` is a topological manifold with the boundary `{min(|x|, |y|) = 1}`: near this set,
  `(x, y) ↦ (x/|y|, min(|x|/|y|, 1) y)` is a homeomorphism to `ℝⁿ × Dⁿ`. This straightens the corner
  `|x| = |y| = 1`.
-/

@[expose] public section

noncomputable section

open Set Metric Topology

namespace TopComb

/-! ### Manifolds with a given boundary -/

/-- **`X` is a manifold with the boundary `B`**, of dimension `k + 1`. -/
def IsBordered (X : Type*) [TopologicalSpace X] (B : Set X) (k : ℕ) : Prop :=
  IsManifoldWithBoundaryOfDim X k ∧ manifoldBoundary X k = B

namespace IsBordered

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {B : Set X} {k : ℕ}

theorem of_isOpenEmbedding (h : IsBordered X B k) {f : Y → X} (hf : IsOpenEmbedding f) :
    IsBordered Y (f ⁻¹' B) k := by
  refine ⟨h.1.of_isOpenEmbedding hf, Set.ext fun y => ?_⟩
  rw [mem_preimage, ← h.2]
  exact (mem_manifoldBoundary_iff_of_isOpenEmbedding hf y).symm

theorem congr {B' : Set X} (h : IsBordered X B k) (hB : B = B') : IsBordered X B' k := hB ▸ h

/-- **Being a manifold with the boundary `B` is a local condition.** -/
theorem of_forall_exists (h : ∀ x : X, ∃ (Y : Type) (_ : TopologicalSpace Y) (f : Y → X),
    IsOpenEmbedding f ∧ x ∈ range f ∧ IsBordered Y (f ⁻¹' B) k) : IsBordered X B k := by
  choose Y τ f hf hx hY using h
  refine ⟨isManifoldWithBoundaryOfDim_of_forall_isOpenEmbedding (fun x => (hY x).1) f hf
    fun x => ⟨x, hx x⟩, Set.ext fun x => ?_⟩
  obtain ⟨y, hy⟩ := hx x
  rw [← hy, mem_manifoldBoundary_iff_of_isOpenEmbedding (hf x), (hY x).2]
  rfl

/-- **The ball** `Dᵐ⁺¹` is a manifold with the boundary `Sᵐ`. -/
theorem closedBall (m : ℕ) : IsBordered (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    {y | ‖y.1‖ = 1} m := by
  refine ⟨isManifoldWithBoundaryOfDim_closedBall m, Set.ext fun b => ?_⟩
  rw [← ballModelHeight_eq_zero_iff, ← sq_eq_zero_iff, ballModelHeight_sq, sub_eq_zero, eq_comm]
  exact pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero

/-- **Euclidean space** has empty boundary. -/
theorem euclideanSpace (k : ℕ) : IsBordered (EuclideanSpace ℝ (Fin (k + 1))) ∅ k :=
  ⟨isManifoldWithBoundaryOfDim_euclideanSpace,
    eq_empty_of_forall_notMem notMem_manifoldBoundary_euclideanSpace⟩

/-- **Products with Euclidean space**: `∂(X × ℝᵇ) = ∂X × ℝᵇ`. -/
theorem prod_euclideanSpace (h : IsBordered X B k) (b : ℕ) :
    IsBordered (X × EuclideanSpace ℝ (Fin b)) (Prod.fst ⁻¹' B) (k + b) := by
  refine ⟨h.1.prod_euclideanSpace, Set.ext fun ⟨x, v⟩ => ?_⟩
  obtain ⟨c, hc⟩ := isManifoldWithBoundaryOfDim_iff_forall_exists_chart.1 h.1 x
  let c' := (c.prod (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin b)))).trans
    (euclideanHalfSpaceAppend k b).toOpenPartialHomeomorph
  rw [mem_manifoldBoundary_iff_of_chart h.1.prod_euclideanSpace c' (by simp [c', hc]),
    mem_preimage, ← h.2, mem_manifoldBoundary_iff_of_chart h.1 c hc]
  exact Eq.congr_left (euclideanAppend_apply_zero ((c x).1, v))

end IsBordered

/-- **The boundary of a manifold with boundary is a manifold**: it is locally Euclidean of dimension
`k` if `X` has dimension `k + 1`. -/
theorem isLocallyEuclideanAt_manifoldBoundary {X : Type*} [TopologicalSpace X] {k : ℕ}
    (h : IsManifoldWithBoundaryOfDim X k) (x : manifoldBoundary X k) :
    IsLocallyEuclideanAt x k := by
  obtain ⟨c, hc⟩ := isManifoldWithBoundaryOfDim_iff_forall_exists_chart.1 h x.1
  let ι : EuclideanSpace ℝ (Fin k) → EuclideanHalfSpace (k + 1) := fun y => halfSpacePoint (0, y)
  have hι : Continuous ι := continuous_halfSpacePoint.comp (continuous_const.prodMk continuous_id)
  have hι₀ (y) : (ι y).1 0 = 0 := by simp [ι, halfSpacePoint]
  have hι₁ {z : EuclideanHalfSpace (k + 1)} (hz : z.1 0 = 0) :
      ι (splitFirst k z.1).2 = z := by
    have h₁ : (0, (splitFirst k z.1).2) = splitFirst k z.1 :=
      Prod.ext ((splitFirst_apply_fst z.1).trans hz).symm rfl
    change halfSpacePoint (0, (splitFirst k z.1).2) = z
    rw [h₁]
    exact halfSpacePoint_splitFirst z
  have hι₂ (y) : (splitFirst k (ι y).1).2 = y :=
    congrArg Prod.snd (splitFirst_halfSpacePoint (p := (0, y)) le_rfl)
  let W : Set (EuclideanSpace ℝ (Fin k)) := ι ⁻¹' c.target
  have hW : IsOpen W := c.open_target.preimage hι
  let U : Set (manifoldBoundary X k) := Subtype.val ⁻¹' c.source
  have hU : IsOpen U := c.open_source.preimage continuous_subtype_val
  have h₀ {z : X} (hz : z ∈ c.source) : z ∈ manifoldBoundary X k ↔ (c z).1 0 = 0 :=
    mem_manifoldBoundary_iff_of_chart h c hz
  have h₁ (z : U) : (splitFirst k (c z.1.1).1).2 ∈ W := by
    change ι _ ∈ c.target
    rw [hι₁ ((h₀ z.2).1 z.1.2)]
    exact c.map_source z.2
  let e : W ≃ₜ U :=
    { toFun := fun y => ⟨⟨c.symm (ι y), (h₀ (c.map_target y.2)).2 (by
        rw [c.right_inv y.2]; exact hι₀ y)⟩, c.map_target y.2⟩
      invFun := fun z => ⟨(splitFirst k (c z.1.1).1).2, h₁ z⟩
      left_inv := fun y => Subtype.ext (by
        change (splitFirst k (c (c.symm (ι y))).1).2 = y
        rw [c.right_inv y.2, hι₂])
      right_inv := fun z => Subtype.ext (Subtype.ext (by
        change c.symm (ι (splitFirst k (c z.1.1).1).2) = z.1.1
        rw [hι₁ ((h₀ z.2).1 z.1.2), c.left_inv z.2]))
      continuous_toFun := ((c.continuousOn_symm.comp_continuous (hι.comp continuous_subtype_val)
        fun y => y.2).subtype_mk _).subtype_mk _
      continuous_invFun := ((splitFirst k).continuous.comp (continuous_subtype_val.comp
        (c.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
          fun z : U => z.2))).snd.subtype_mk h₁ }
  have hx := (IsLocallyEuclideanAt.of_map hW.isOpenEmbedding_subtypeVal
    (isLocallyEuclideanAt_euclideanSpace (e.symm ⟨x, hc⟩).1)).map
      (hU.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding)
  rwa [Function.comp_apply, e.apply_symm_apply] at hx

/-! ### The corner -/

variable {m : ℕ}

/-- **The corner of a plumbing**: the union of `Dⁿ × ℝⁿ` and `ℝⁿ × Dⁿ` in `ℝⁿ × ℝⁿ`. -/
def cornerSet (m : ℕ) : Set (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) :=
  {p | ‖p.1‖ ≤ 1 ∨ ‖p.2‖ ≤ 1}

theorem min_mul_max_inv {d : ℝ} (hd : 0 < d) : min d 1 * max d⁻¹ 1 = 1 := by
  rcases le_total d 1 with h | h
  · rw [min_eq_left h, max_eq_left ((one_le_inv₀ hd).2 h), mul_inv_cancel₀ hd.ne']
  · rw [min_eq_right h, max_eq_right (inv_le_one_of_one_le₀ h), one_mul]

theorem min_div_mul {s t : ℝ} (ht : 0 < t) : min (s / t) 1 * t = min s t := by
  rw [min_mul_of_nonneg _ _ ht.le, div_mul_cancel₀ _ ht.ne', one_mul]

/-- The part `x ≠ 0 ≠ y` of the corner. -/
def cornerPart (m : ℕ) : Set (cornerSet m) := {p | p.1.1 ≠ 0 ∧ p.1.2 ≠ 0}

/-- The part `x ≠ 0 ≠ y` of `Dⁿ × ℝⁿ`, with the coordinates `(y, x)`. -/
def straightPart (m : ℕ) : Set (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ×
    EuclideanSpace ℝ (Fin (m + 1))) := {q | q.1.1 ≠ 0 ∧ q.2 ≠ 0}

/-- The map `(x, y) ↦ (x/|y|, min(|x|/|y|, 1) y)` that straightens the corner. -/
def straighten (p : cornerPart m) : straightPart m :=
  ⟨(⟨min (‖p.1.1.1‖ / ‖p.1.1.2‖) 1 • p.1.1.2, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
        min_div_mul (norm_pos_iff.2 p.2.2)]
      exact min_le_iff.2 p.1.2⟩, ‖p.1.1.2‖⁻¹ • p.1.1.1),
    smul_ne_zero (lt_min (div_pos (norm_pos_iff.2 p.2.1) (norm_pos_iff.2 p.2.2))
      one_pos).ne' p.2.2, smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 p.2.2)) p.2.1⟩

/-- The inverse `(x, y) ↦ (|y| c x, c y)`, `c = max(1/|x|, 1)`, of `straighten`. -/
def unstraighten (q : straightPart m) : cornerPart m :=
  ⟨⟨((‖q.1.1.1‖ * max ‖q.1.2‖⁻¹ 1) • q.1.2, max ‖q.1.2‖⁻¹ 1 • q.1.1.1), by
      have hd := norm_pos_iff.2 q.2.2
      have hμ : ‖q.1.1.1‖ ≤ 1 := mem_closedBall_zero_iff.1 q.1.1.2
      change ‖_‖ ≤ 1 ∨ ‖_‖ ≤ 1
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
      rcases le_total ‖q.1.2‖ 1 with h | h
      · left
        rwa [max_eq_left ((one_le_inv₀ hd).2 h), mul_assoc, inv_mul_cancel₀ hd.ne', mul_one]
      · right
        rwa [max_eq_right (inv_le_one_of_one_le₀ h), one_mul]⟩, by
    have h : 0 < max ‖q.1.2‖⁻¹ 1 := lt_max_of_lt_right one_pos
    exact ⟨smul_ne_zero (mul_pos (norm_pos_iff.2 q.2.1) h).ne' q.2.2, smul_ne_zero h.ne' q.2.1⟩⟩

theorem unstraighten_straighten (p : cornerPart m) : unstraighten (straighten p) = p := by
  obtain ⟨⟨⟨x, y⟩, hp⟩, hx, hy⟩ := p
  change x ≠ 0 at hx
  change y ≠ 0 at hy
  have hs := norm_pos_iff.2 hx
  have ht := norm_pos_iff.2 hy
  have h₁ : ‖‖y‖⁻¹ • x‖ = ‖x‖ / ‖y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
  have h₂ := min_mul_max_inv (div_pos hs ht)
  have h₃ : ‖min (‖x‖ / ‖y‖) 1 • y‖ = min (‖x‖ / ‖y‖) 1 * ‖y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
  · change (‖min (‖x‖ / ‖y‖) 1 • y‖ * max ‖‖y‖⁻¹ • x‖⁻¹ 1) • ‖y‖⁻¹ • x = x
    rw [h₁, h₃, mul_right_comm, h₂, one_mul, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  · change max ‖‖y‖⁻¹ • x‖⁻¹ 1 • min (‖x‖ / ‖y‖) 1 • y = y
    rw [h₁, smul_smul, mul_comm, h₂, one_smul]

theorem straighten_unstraighten (q : straightPart m) : straighten (unstraighten q) = q := by
  obtain ⟨⟨⟨y, hyb⟩, x⟩, hy, hx⟩ := q
  change y ≠ 0 at hy
  change x ≠ 0 at hx
  have hd := norm_pos_iff.2 hx
  have hμ := norm_pos_iff.2 hy
  have hM : 0 < max ‖x‖⁻¹ 1 := lt_max_of_lt_right one_pos
  have h₁ : ‖max ‖x‖⁻¹ 1 • y‖ = ‖y‖ * max ‖x‖⁻¹ 1 := by
    rw [norm_smul, Real.norm_of_nonneg hM.le, mul_comm]
  have h₂ : ‖(‖y‖ * max ‖x‖⁻¹ 1) • x‖ = ‖y‖ * max ‖x‖⁻¹ 1 * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
  · change min (‖(‖y‖ * max ‖x‖⁻¹ 1) • x‖ / ‖max ‖x‖⁻¹ 1 • y‖) 1 • max ‖x‖⁻¹ 1 • y = y
    rw [h₁, h₂, mul_div_cancel_left₀ _ (by positivity), smul_smul, min_mul_max_inv hd, one_smul]
  · change ‖max ‖x‖⁻¹ 1 • y‖⁻¹ • (‖y‖ * max ‖x‖⁻¹ 1) • x = x
    rw [h₁, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-- **The straightening of the corner**: `(x, y) ↦ (x/|y|, min(|x|/|y|, 1) y)` is a homeomorphism of
the part `x ≠ 0 ≠ y` of the corner onto the part `x ≠ 0 ≠ y` of `ℝⁿ × Dⁿ`. -/
def cornerHomeomorph (m : ℕ) : cornerPart m ≃ₜ straightPart m where
  toFun := straighten
  invFun := unstraighten
  left_inv := unstraighten_straighten
  right_inv := straighten_unstraighten
  continuous_toFun := by
    have h₀ : Continuous fun p : cornerPart m => p.1.1 :=
      continuous_subtype_val.comp continuous_subtype_val
    have h₃ (p : cornerPart m) : ‖p.1.1.2‖ ≠ 0 := norm_ne_zero_iff.2 p.2.2
    exact ((((h₀.fst.norm.div h₀.snd.norm h₃).min continuous_const).smul h₀.snd).subtype_mk _
      |>.prodMk ((h₀.snd.norm.inv₀ h₃).smul h₀.fst)).subtype_mk _
  continuous_invFun := by
    have h₀ : Continuous fun q : straightPart m => q.1 := continuous_subtype_val
    have h₁ : Continuous fun q : straightPart m => q.1.1.1 := continuous_subtype_val.comp h₀.fst
    have h₃ : Continuous fun q : straightPart m => max ‖q.1.2‖⁻¹ 1 :=
      (h₀.snd.norm.inv₀ fun q => norm_ne_zero_iff.2 q.2.2).max continuous_const
    exact ((((h₁.norm.mul h₃).smul h₀.snd).prodMk (h₃.smul h₁)).subtype_mk _).subtype_mk _

theorem isOpen_cornerPart : IsOpen (cornerPart m) :=
  (isOpen_ne_fun (continuous_fst.comp continuous_subtype_val) continuous_const).inter
    (isOpen_ne_fun (continuous_snd.comp continuous_subtype_val) continuous_const)

theorem isOpen_straightPart : IsOpen (straightPart m) :=
  (isOpen_ne_fun (continuous_subtype_val.comp continuous_fst) continuous_const).inter
    (isOpen_ne_fun continuous_snd continuous_const)

/-- **The corner of a plumbing is a manifold with the boundary `{min(|x|, |y|) = 1}`.** -/
theorem isBordered_cornerSet (m : ℕ) :
    IsBordered (cornerSet m) {p | 1 ≤ ‖p.1.1‖ ∧ 1 ≤ ‖p.1.2‖} (m + (m + 1)) := by
  refine .of_forall_exists fun p => ?_
  by_cases hp : p.1.1 ≠ 0 ∧ p.1.2 ≠ 0
  · refine ⟨cornerPart m, inferInstance, Subtype.val, isOpen_cornerPart.isOpenEmbedding_subtypeVal,
      ⟨⟨p, hp⟩, rfl⟩, ?_⟩
    refine (((IsBordered.closedBall m).prod_euclideanSpace (m + 1)).of_isOpenEmbedding
      (isOpen_straightPart.isOpenEmbedding_subtypeVal.comp
        (cornerHomeomorph m).isOpenEmbedding)).congr ?_
    ext ⟨⟨⟨x, y⟩, hp⟩, hx, hy⟩
    change x ≠ 0 at hx
    change y ≠ 0 at hy
    change ‖min (‖x‖ / ‖y‖) 1 • y‖ = 1 ↔ 1 ≤ ‖x‖ ∧ 1 ≤ ‖y‖
    rw [norm_smul, Real.norm_of_nonneg (by positivity), min_div_mul (norm_pos_iff.2 hy),
      ← le_min_iff]
    exact ⟨fun h => h.ge, fun h => le_antisymm (min_le_iff.2 hp) h⟩
  · let O : Set (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) :=
      {p | ‖p.1‖ < 1 ∨ ‖p.2‖ < 1}
    have hO : IsOpen O := (isOpen_lt continuous_fst.norm continuous_const).union
      (isOpen_lt continuous_snd.norm continuous_const)
    have hOc : O ⊆ cornerSet m := fun p hp => hp.imp le_of_lt le_of_lt
    have hp' : p.1 ∈ O := by
      rw [not_and_or, not_not, not_not] at hp
      exact hp.imp (fun h => by rw [h, norm_zero]; exact one_pos)
        fun h => by rw [h, norm_zero]; exact one_pos
    refine ⟨O, inferInstance, inclusion hOc, ?_, ⟨⟨p.1, hp'⟩, rfl⟩, ?_⟩
    · refine ⟨.inclusion hOc, ?_⟩
      rw [range_inclusion]
      exact hO.preimage continuous_subtype_val
    · let e : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1)) ≃ₜ
          EuclideanSpace ℝ (Fin (m + (m + 1) + 1)) := euclideanAppend m (m + 1)
      refine ((IsBordered.euclideanSpace (m + (m + 1))).of_isOpenEmbedding
        (e.isOpenEmbedding.comp hO.isOpenEmbedding_subtypeVal)).congr ?_
      rw [preimage_empty]
      symm
      refine eq_empty_of_forall_notMem fun p hp' => ?_
      rcases p.2 with h | h
      · exact absurd h (not_lt.2 hp'.1)
      · exact absurd h (not_lt.2 hp'.2)

end TopComb
