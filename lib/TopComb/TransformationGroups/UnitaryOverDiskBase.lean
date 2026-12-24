module

public import TopComb.TransformationGroups.UnitaryOverDiskGroup
public import TopComb.TransformationGroups.FirstClassification
public import TopComb.TransformationGroups.FirstClassificationInjective
public import TopComb.TransformationGroups.SecondClassificationTheoremContractible

/-!
# The disk `D³` with the orbit structure of Example V.5.2

The orbit space of Bredon, *Introduction to Compact Transformation Groups*, Example V.5.2
(p. 251): the disk `D³ ⊆ ℝ³` with orbit type `U(n)/U(n - 1)` over the boundary sphere `S²` and
`U(n)/U(n - 2)` over the interior, `n = m + 2`.

* `TopComb.DiskThree`, `TopComb.SphereTwo`: the unit disk and the unit sphere of `ℝ³`.
* `TopComb.diskThreeCollar`: the collar `(b, s) ↦ (1 - s/4) b` of `S² = ∂D³`.
* `TopComb.diskOrbitType m`: the orbit structure `U(n - 1)` on `S²`, `U(n - 2)` inside.
-/

@[expose] public section

noncomputable section

open Set Metric Topology

namespace TopComb

/-- **The disk `D³`**, the closed unit ball of `ℝ³`. -/
abbrev DiskThree : Type :=
  closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- **The sphere `S²`**, the unit sphere of `ℝ³`. -/
abbrev SphereTwo : Type :=
  sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

theorem SphereTwo.norm_eq (b : SphereTwo) : ‖(b : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
  norm_eq_of_mem_sphere b

theorem one_lt_rank_euclideanSpace_three : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

instance : ConnectedSpace SphereTwo :=
  isConnected_iff_connectedSpace.1 (isConnected_sphere one_lt_rank_euclideanSpace_three 0
    zero_le_one)

instance : ContractibleSpace DiskThree :=
  (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).contractibleSpace ⟨0, by simp⟩

/-- The collar map `(b, s) ↦ (1 - s/4) b` of `S² × [0, 2]` into `D³`. -/
def diskThreeCollarFun : C(SphereTwo × Icc (0 : ℝ) 2, DiskThree) :=
  ⟨fun p => ⟨(1 - (p.2 : ℝ) / 4) • (p.1 : EuclideanSpace ℝ (Fin 3)), by
      rw [mem_closedBall_zero_iff, norm_smul, SphereTwo.norm_eq, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [p.2.2.2])]
      linarith [p.2.2.1]⟩, by fun_prop⟩

theorem norm_diskThreeCollarFun (p : SphereTwo × Icc (0 : ℝ) 2) :
    ‖((diskThreeCollarFun p : DiskThree) : EuclideanSpace ℝ (Fin 3))‖ = 1 - (p.2 : ℝ) / 4 := by
  change ‖(1 - (p.2 : ℝ) / 4) • (p.1 : EuclideanSpace ℝ (Fin 3))‖ = _
  rw [norm_smul, SphereTwo.norm_eq, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [p.2.2.2])]

theorem injective_diskThreeCollarFun : Function.Injective diskThreeCollarFun := by
  intro p q h
  have hn := congrArg (fun x : DiskThree => ‖(x : EuclideanSpace ℝ (Fin 3))‖) h
  simp only [norm_diskThreeCollarFun] at hn
  have h2 : (p.2 : ℝ) = q.2 := by linarith
  have hv := congrArg (fun x : DiskThree => (x : EuclideanSpace ℝ (Fin 3))) h
  change (1 - (p.2 : ℝ) / 4) • (p.1 : EuclideanSpace ℝ (Fin 3)) =
    (1 - (q.2 : ℝ) / 4) • (q.1 : EuclideanSpace ℝ (Fin 3)) at hv
  rw [h2] at hv
  have hne : (1 - (q.2 : ℝ) / 4) ≠ 0 := by linarith [q.2.2.2]
  exact Prod.ext (Subtype.ext (smul_right_injective _ hne hv)) (Subtype.ext h2)

theorem image_diskThreeCollarFun_lt :
    diskThreeCollarFun '' {p | (p.2 : ℝ) < 2} =
      {x : DiskThree | 1 / 2 < ‖(x : EuclideanSpace ℝ (Fin 3))‖} := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    simp only [mem_ofPred_eq, norm_diskThreeCollarFun] at hp ⊢
    linarith
  · intro hx
    simp only [mem_ofPred_eq] at hx
    have hx1 : ‖(x : EuclideanSpace ℝ (Fin 3))‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
    have hx0 : ‖(x : EuclideanSpace ℝ (Fin 3))‖ ≠ 0 := by linarith
    refine ⟨(⟨‖(x : EuclideanSpace ℝ (Fin 3))‖⁻¹ • (x : EuclideanSpace ℝ (Fin 3)), by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0]⟩,
      ⟨4 * (1 - ‖(x : EuclideanSpace ℝ (Fin 3))‖), by constructor <;> linarith⟩), ?_, ?_⟩
    · change 4 * (1 - ‖(x : EuclideanSpace ℝ (Fin 3))‖) < 2
      linarith
    · refine Subtype.ext ?_
      change (1 - 4 * (1 - ‖(x : EuclideanSpace ℝ (Fin 3))‖) / 4) •
        (‖(x : EuclideanSpace ℝ (Fin 3))‖⁻¹ • (x : EuclideanSpace ℝ (Fin 3))) = x
      rw [smul_smul, show 1 - 4 * (1 - ‖(x : EuclideanSpace ℝ (Fin 3))‖) / 4 =
        ‖(x : EuclideanSpace ℝ (Fin 3))‖ by ring, mul_inv_cancel₀ hx0, one_smul]

/-- **The collar `(b, s) ↦ (1 - s/4) b` of `S² = ∂D³`.** -/
def diskThreeCollar : BoundaryCollar SphereTwo DiskThree where
  toFun := diskThreeCollarFun
  isClosedEmbedding :=
    diskThreeCollarFun.continuous.isClosedEmbedding injective_diskThreeCollarFun
  isOpen_image_lt := by
    rw [image_diskThreeCollarFun_lt]
    exact isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)

theorem norm_diskThreeCollar_onI (b : SphereTwo) (t : unitInterval) :
    ‖((diskThreeCollar.onI (b, t) : DiskThree) : EuclideanSpace ℝ (Fin 3))‖ = 1 - (t : ℝ) / 4 :=
  norm_diskThreeCollarFun _

theorem diskThreeCollar_bottom (b : SphereTwo) :
    ((diskThreeCollar.bottom b : DiskThree) : EuclideanSpace ℝ (Fin 3)) = b := by
  change (1 - ((0 : unitInterval) : ℝ) / 4) • (b : EuclideanSpace ℝ (Fin 3)) = b
  simp

theorem mem_range_bottom_iff (x : DiskThree) :
    x ∈ range diskThreeCollar.bottom ↔ ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  constructor
  · rintro ⟨b, rfl⟩
    rw [diskThreeCollar_bottom, SphereTwo.norm_eq]
  · intro hx
    exact ⟨⟨x, mem_sphere_zero_iff_norm.2 hx⟩, Subtype.ext (diskThreeCollar_bottom _)⟩

theorem norm_lt_one_of_mem_regular {x : DiskThree} (hx : x ∈ diskThreeCollar.regular) :
    ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1 := by
  refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.2) fun h => hx ?_
  obtain ⟨b, rfl⟩ := (mem_range_bottom_iff x).2 h
  exact ⟨(b, 0), by simp, rfl⟩

instance : ContractibleSpace diskThreeCollar.regular :=
  diskThreeCollar.contractibleSpace_regular

theorem hereditarilyParacompact_diskThree : HereditarilyParacompact DiskThree :=
  HereditarilyParacompact.of_metrizableSpace

theorem hereditarilyParacompact_diskThree_regular :
    HereditarilyParacompact diskThreeCollar.regular :=
  HereditarilyParacompact.of_metrizableSpace

/-! ### The orbit structure -/

variable (m : ℕ)

open Classical in
/-- **The orbit structure of Example V.5.2**: orbit type `U(n)/U(n - 1)` over `S²` and
`U(n)/U(n - 2)` over the interior of `D³`, `n = m + 2`. -/
def diskOrbitType (x : DiskThree) : OrbitType (Matrix.unitaryGroup (Fin 2 ⊕ Fin m) ℂ) :=
  if ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 then OrbitType.mk (unitaryStabOne m)
  else OrbitType.mk (unitaryStabTwo m)

theorem diskOrbitType_bottom (b : SphereTwo) :
    diskOrbitType m (diskThreeCollar.bottom b) = OrbitType.mk (unitaryStabOne m) := by
  rw [diskOrbitType, ite_eq_left ((mem_range_bottom_iff _).1 ⟨b, rfl⟩)]

theorem diskOrbitType_onI_zero (b : SphereTwo) :
    diskOrbitType m (diskThreeCollar.onI (b, 0)) = OrbitType.mk (unitaryStabOne m) :=
  diskOrbitType_bottom m b

theorem diskOrbitType_of_notMem {x : DiskThree} (hx : x ∉ range diskThreeCollar.bottom) :
    diskOrbitType m x = OrbitType.mk (unitaryStabTwo m) := by
  rw [diskOrbitType, ite_eq_right fun h => hx ((mem_range_bottom_iff x).2 h)]

theorem diskOrbitType_regular (x : diskThreeCollar.regular) :
    diskOrbitType m x = OrbitType.mk (unitaryStabTwo m) := by
  rw [diskOrbitType, ite_eq_right (norm_lt_one_of_mem_regular x.2).ne]

end TopComb
