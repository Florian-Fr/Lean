module

public import TopComb.GroupTheory.RotationGroup.AxisPosition
public import TopComb.GroupTheory.RotationGroup.ClosedSubgroups
public import TopComb.GroupTheory.RotationGroup.Normalizers
public import TopComb.TransformationGroups.HomogeneousRetract
public import TopComb.TransformationGroups.LieRank
public import TauCeti.Topology.Algebra.OrthogonalGroup
import TopComb.LieGroups.BoundedWeylGroups.FiniteSubgroups
import TopComb.TransformationGroups.PrincipalOrbit
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Closed subgroups of the rotation group

The rotation group `SO(3)` is a compact connected Lie group. Its infinite closed subgroups are, up
to conjugation, the group `SO(2)` of the rotations about the last coordinate axis, the group `O(2)`
of the rotations which preserve this axis, and `SO(3)`. This is used in Chapter IV of G. E. Bredon,
*Introduction to Compact Transformation Groups* (Academic Press, 1972), for instance in Exercise
IV.8 (p. 222).

* `isTorus_axisRotations`: the rotations about the last coordinate axis form a torus;
* `axisRotations_le_of_infinite`: a closed subgroup with infinitely many rotations about the axis
  contains all of them;
* `eq_axisRotations_or_eq_axisSymmetries_or_eq_top`: the closed subgroups which contain `SO(2)`;
* `exists_conj_le_of_infinite`: an infinite closed subgroup contains a conjugate of `SO(2)`.
-/

@[expose] public section

noncomputable section

open Matrix MulAction Real Set Topology
open scoped Pointwise ContDiff Manifold

namespace TopComb.RotationGroup

/-! ### The topology of the rotation group -/

lemma continuous_mulVec (v : Fin 3 → ℝ) : Continuous fun A : SO3 => A.1 *ᵥ v :=
  continuous_subtype_val.matrix_mulVec continuous_const

/-- The rotations about the last coordinate axis form a torus. -/
theorem isTorus_axisRotations : TauCeti.Lie.IsTorus axisRotations where
  isCompact := isClosed_axisRotations.isCompact
  isConnected := by
    have h : (axisRotations : Set SO3) = range rotation := by
      ext A
      rw [SetLike.mem_coe, mem_axisRotations_iff, mem_range]
      exact exists_congr fun θ => eq_comm
    rw [h]
    exact isConnected_range continuous_rotation
  isMulCommutative := ⟨⟨fun A B => by
    obtain ⟨θ, hθ⟩ := mem_axisRotations_iff.1 A.2
    obtain ⟨η, hη⟩ := mem_axisRotations_iff.1 B.2
    refine Subtype.ext ?_
    rw [Subgroup.coe_mul, Subgroup.coe_mul, hθ, hη, ← rotation_add, ← rotation_add, add_comm]⟩⟩

/-! ### Subgroups with infinitely many rotations about the axis -/

/-- A closed subgroup with infinitely many rotations about the last coordinate axis contains all
of them. -/
theorem axisRotations_le_of_infinite {K : Subgroup SO3} (hK : IsClosed (K : Set SO3))
    (hinf : ((K ⊓ axisRotations : Subgroup SO3) : Set SO3).Infinite) : axisRotations ≤ K := by
  let P : AddSubgroup ℝ :=
    { carrier := {θ | rotation θ ∈ K}
      add_mem' := fun {a b} ha hb => by
        change rotation (a + b) ∈ K
        rw [rotation_add]
        exact mul_mem ha hb
      zero_mem' := by
        change rotation 0 ∈ K
        rw [rotation_zero]
        exact one_mem _
      neg_mem' := fun {a} ha => by
        change rotation (-a) ∈ K
        rw [rotation_neg]
        exact inv_mem ha }
  have hP : IsClosed (P : Set ℝ) := hK.preimage continuous_rotation
  have h2π : (2 * π) ∈ P := by
    change rotation (2 * π) ∈ K
    rw [show rotation (2 * π) = 1 by
      rw [← rotation_zero, rotation_eq_iff]
      exact ⟨1, by simp⟩]
    exact one_mem _
  rcases AddSubgroup.dense_or_isCyclic P with h | h
  · intro A hA
    obtain ⟨θ, rfl⟩ := mem_axisRotations_iff.1 hA
    have : (θ : ℝ) ∈ closure (P : Set ℝ) := h θ
    rwa [hP.closure_eq] at this
  · refine absurd ?_ hinf
    obtain ⟨a, ha⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq P).1 h
    have hmem : ∀ θ : ℝ, θ ∈ P ↔ ∃ k : ℤ, (k : ℝ) * a = θ := fun θ => by
      rw [← ha, AddSubgroup.mem_zmultiples_iff]
      exact exists_congr fun k => by rw [zsmul_eq_mul]
    obtain ⟨m, hm⟩ := (hmem _).1 h2π
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [Int.cast_zero, zero_mul] at hm
      exact (mul_pos two_pos pi_pos).ne hm
    refine ((finite_Ico (0 : ℤ) |m|).image fun k : ℤ => rotation (k * a)).subset ?_
    rintro A ⟨hAK, hA⟩
    obtain ⟨θ, rfl⟩ := mem_axisRotations_iff.1 hA
    obtain ⟨k, rfl⟩ := (hmem θ).1 hAK
    refine ⟨k % m, ⟨Int.emod_nonneg _ hm0, Int.emod_lt_abs _ hm0⟩, ?_⟩
    rw [rotation_eq_iff]
    refine ⟨-(k / m), ?_⟩
    have h1 : ((k % m : ℤ) : ℝ) = k - m * (k / m : ℤ) := by
      rw [Int.emod_def]
      push_cast
      ring
    rw [h1, ← hm]
    push_cast
    ring

/-! ### Subgroups which contain the rotations about the axis -/

lemma cos_eq_cos_mul_cos_add_sin_mul_sin (θ η : ℝ) :
    cos η = cos (θ + η) * cos θ + sin (θ + η) * sin θ := by
  rw [← cos_sub, add_sub_cancel_left]

/-- The heights of the points of the orbit of `e₃`. -/
lemma exists_height {K : Subgroup SO3} (hK : axisRotations ≤ K) {A B : SO3} (hA : A ∈ K)
    (hB : B ∈ K) {φ φ' ψ : ℝ} (hφ : (A.1 *ᵥ e₃) 2 = cos φ) (hφ' : (B.1 *ᵥ e₃) 2 = cos φ')
    (h0 : 0 ≤ sin φ) (h0' : 0 ≤ sin φ') (h1 : cos (φ + φ') ≤ cos ψ) (h2 : cos ψ ≤ cos (φ - φ')) :
    ∃ C ∈ K, (C.1 *ᵥ e₃) 2 = cos ψ := by
  obtain ⟨s, θ, hs, hsv⟩ := exists_cyl (A.1 *ᵥ e₃)
  obtain ⟨s', θ', hs', hsv'⟩ := exists_cyl (B.1 *ᵥ e₃)
  rw [hφ] at hsv
  rw [hφ'] at hsv'
  have hsq : s = sin φ := by
    have h : (A.1 *ᵥ e₃) ⬝ᵥ (A.1 *ᵥ e₃) = 1 := by rw [dotProduct_mulVec_mulVec, e₃_dotProduct_self]
    rw [hsv, cyl_dotProduct_self] at h
    refine (sq_eq_sq₀ hs h0).1 ?_
    linarith [sin_sq_add_cos_sq φ]
  have hsq' : s' = sin φ' := by
    have h : (B.1 *ᵥ e₃) ⬝ᵥ (B.1 *ᵥ e₃) = 1 := by rw [dotProduct_mulVec_mulVec, e₃_dotProduct_self]
    rw [hsv', cyl_dotProduct_self] at h
    refine (sq_eq_sq₀ hs' h0').1 ?_
    linarith [sin_sq_add_cos_sq φ']
  subst hsq hsq'
  rw [cos_add] at h1
  rw [cos_sub] at h2
  -- choose the angle between the two points
  obtain ⟨η, hη⟩ : ∃ η : ℝ, sin φ * sin φ' * cos η + cos φ * cos φ' = cos ψ := by
    rcases eq_or_ne (sin φ * sin φ') 0 with h | h
    · refine ⟨0, ?_⟩
      rw [h] at h1 h2 ⊢
      linarith
    · have hp : 0 < sin φ * sin φ' := lt_of_le_of_ne (mul_nonneg h0 h0') (Ne.symm h)
      refine ⟨arccos ((cos ψ - cos φ * cos φ') / (sin φ * sin φ')), ?_⟩
      rw [cos_arccos, mul_div_cancel₀ _ h, sub_add_cancel]
      · rw [le_div_iff₀ hp]
        linarith
      · rw [div_le_iff₀ hp]
        linarith
  refine ⟨A⁻¹ * (rotation (θ - θ' + η) * B),
    mul_mem (inv_mem hA) (mul_mem (hK (rotation_mulVec_e₃ _)) hB), ?_⟩
  rw [← dotProduct_e₃ (Matrix.mulVec _ _), mul_mulVec, ← dotProduct_mulVec_mulVec A,
    ← mul_mulVec, mul_inv_cancel, one_mulVec, mul_mulVec, hsv', rotation_mulVec_cyl, hsv, ← hη,
    show θ - θ' + η + θ' = θ + η by ring, cos_eq_cos_mul_cos_add_sin_mul_sin θ η]
  simp only [cyl, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one, cons_val_two,
    tail_cons, head_cons]
  ring

/-- **The closed subgroups which contain the rotations about an axis.** A subgroup of `SO(3)` which
contains `SO(2)` is `SO(2)`, `O(2)` or `SO(3)`. -/
theorem eq_axisRotations_or_eq_axisSymmetries_or_eq_top {K : Subgroup SO3}
    (hK : axisRotations ≤ K) : K = axisRotations ∨ K = axisSymmetries ∨ K = ⊤ := by
  by_cases hKO : K ≤ axisSymmetries
  · by_cases hKN : K ≤ axisRotations
    · exact Or.inl (le_antisymm hKN hK)
    right
    left
    refine le_antisymm hKO fun B hB => ?_
    obtain ⟨A, hA, hAN⟩ := IsConcreteLE.not_le_iff_exists.1 hKN
    have h1 : A.1 *ᵥ e₃ = -e₃ := (mem_axisSymmetries.1 (hKO hA)).resolve_left hAN
    rcases mem_axisSymmetries.1 hB with h | h
    · exact hK h
    · have h2 : A * B ∈ axisRotations := by
        rw [mem_axisRotations, mul_mulVec, h, mulVec_neg, h1, neg_neg]
      have := mul_mem (inv_mem hA) (hK h2)
      rwa [inv_mul_cancel_left] at this
  right
  right
  obtain ⟨A, hA, hAO⟩ := IsConcreteLE.not_le_iff_exists.1 hKO
  -- the angle `φ` between `e₃` and `A e₃`
  set c := (A.1 *ᵥ e₃) 2 with hc
  have hunit : (A.1 *ᵥ e₃) ⬝ᵥ (A.1 *ᵥ e₃) = 1 := by
    rw [dotProduct_mulVec_mulVec, e₃_dotProduct_self]
  have hlt : c ^ 2 < 1 := by
    by_contra! hcon
    obtain ⟨s, θ, hs, hsv⟩ := exists_cyl (A.1 *ᵥ e₃)
    rw [hsv, cyl_dotProduct_self, ← hc] at hunit
    have hs0 : s = 0 := by nlinarith [sq_nonneg s]
    have hc1 : c ^ 2 = 1 := by rw [hs0] at hunit; linarith
    refine hAO (mem_axisSymmetries.2 ?_)
    rw [hsv, ← hc, hs0]
    refine (sq_eq_one_iff.1 hc1).imp (fun h => ?_) fun h => ?_ <;> rw [h] <;> ext i <;>
      fin_cases i <;> simp [cyl, e₃]
  set φ := arccos c
  have hcφ : cos φ = c := cos_arccos (by nlinarith) (by nlinarith)
  have hφ0 : 0 < φ := arccos_pos.2 (by nlinarith)
  have hφπ : φ < π := lt_of_le_of_ne (arccos_le_pi c) fun h => by
    rw [← hcφ, h, cos_pi] at hlt
    norm_num at hlt
  -- all small angles occur
  obtain ⟨ε, hε, hsmall⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ ψ, 0 ≤ ψ → ψ ≤ ε →
      ∃ C ∈ K, (C.1 *ᵥ e₃) 2 = cos ψ := by
    refine ⟨min (2 * φ) (2 * π - 2 * φ), lt_min (by linarith) (by linarith), fun ψ h0 h1 => ?_⟩
    have h2 := (le_min_iff.1 h1).1
    have h3 := (le_min_iff.1 h1).2
    refine exists_height hK hA hA hcφ.symm hcφ.symm (sin_nonneg_of_nonneg_of_le_pi hφ0.le hφπ.le)
      (sin_nonneg_of_nonneg_of_le_pi hφ0.le hφπ.le) ?_ ?_
    · rcases le_total (φ + φ) π with h | h
      · exact cos_le_cos_of_nonneg_of_le_pi h0 h (by linarith)
      · rw [← cos_two_pi_sub]
        exact cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) (by linarith)
    · rw [sub_self, cos_zero]
      exact cos_le_one ψ
  -- hence all angles occur
  have hall : ∀ ψ, 0 ≤ ψ → ψ ≤ π → ∃ C ∈ K, (C.1 *ᵥ e₃) 2 = cos ψ := by
    intro ψ h0 hπ
    obtain ⟨n, hn⟩ := exists_nat_gt (ψ / ε)
    have hn0 : (0 : ℝ) < n := (div_nonneg h0 hε.le).trans_lt hn
    have hδ : ψ / n ≤ ε := by
      rw [div_le_iff₀ hn0]
      rw [div_lt_iff₀ hε] at hn
      linarith
    have hδ0 : 0 ≤ ψ / n := by positivity
    have hstep : ∀ k : ℕ, k ≤ n → ∃ C ∈ K, (C.1 *ᵥ e₃) 2 = cos (k * (ψ / n)) := by
      intro k
      induction k with
      | zero => exact fun _ => ⟨1, one_mem _, by rw [one_mulVec]; simp [e₃]⟩
      | succ k ih =>
        intro hk
        obtain ⟨C, hC, hCk⟩ := ih (Nat.le_of_succ_le hk)
        obtain ⟨D, hD, hDk⟩ := hsmall _ hδ0 hδ
        have h1 : ((k + 1 : ℕ) : ℝ) * (ψ / n) ≤ ψ := by
          calc ((k + 1 : ℕ) : ℝ) * (ψ / n) ≤ n * (ψ / n) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hδ0
            _ = ψ := mul_div_cancel₀ _ hn0.ne'
        have h2 : ((k + 1 : ℕ) : ℝ) * (ψ / n) = k * (ψ / n) + ψ / n := by push_cast; ring
        have h3 : 0 ≤ (k : ℝ) * (ψ / n) := by positivity
        refine exists_height hK hC hD hCk hDk
          (sin_nonneg_of_nonneg_of_le_pi h3 (by linarith))
          (sin_nonneg_of_nonneg_of_le_pi hδ0 (by linarith)) (by rw [h2]) ?_
        rw [← cos_abs (k * (ψ / n) - ψ / n)]
        refine cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
        rw [h2, abs_le]
        constructor <;> linarith
    obtain ⟨C, hC, h⟩ := hstep n le_rfl
    exact ⟨C, hC, by rw [h, mul_div_cancel₀ _ hn0.ne']⟩
  refine eq_top_iff.2 fun B _ => ?_
  have hBu : (B.1 *ᵥ e₃) ⬝ᵥ (B.1 *ᵥ e₃) = 1 := by
    rw [dotProduct_mulVec_mulVec, e₃_dotProduct_self]
  obtain ⟨s, θ, hs, hsv⟩ := exists_cyl (B.1 *ᵥ e₃)
  rw [hsv, cyl_dotProduct_self] at hBu
  obtain ⟨C, hC, hCc⟩ := hall (arccos ((B.1 *ᵥ e₃) 2)) (arccos_nonneg _) (arccos_le_pi _)
  rw [cos_arccos (by nlinarith) (by nlinarith)] at hCc
  have hCu : (C.1 *ᵥ e₃) ⬝ᵥ (C.1 *ᵥ e₃) = 1 := by
    rw [dotProduct_mulVec_mulVec, e₃_dotProduct_self]
  obtain ⟨s', θ', hs', hsv'⟩ := exists_cyl (C.1 *ᵥ e₃)
  rw [hsv', cyl_dotProduct_self, hCc] at hCu
  have hss : s' = s := (sq_eq_sq₀ hs' hs).1 (by linarith)
  have h1 : (rotation (θ - θ') * C)⁻¹ * B ∈ axisRotations := by
    rw [mem_axisRotations, mul_mulVec, inv_mulVec_eq_iff, mul_mulVec, hsv, hsv', hCc,
      rotation_mulVec_cyl, hss, sub_add_cancel]
  have h2 := mul_mem (mul_mem (hK (rotation_mulVec_e₃ (θ - θ'))) hC) (hK h1)
  rwa [mul_inv_cancel_left] at h2

/-- **Infinite closed subgroups of the rotation group.** An infinite closed subgroup of `SO(3)`
contains the rotations about some axis. -/
theorem exists_conj_le_of_infinite {K : Subgroup SO3} (hK : IsClosed (K : Set SO3))
    (hinf : (K : Set SO3).Infinite) :
    ∃ g : SO3, axisRotations.map (MulAut.conj g).toMonoidHom ≤ K := by
  have hKL := isFiniteDimRealLieGroup_subgroup_of_isClosed isFiniteDimRealLieGroup_SO3 K hK
  have := hKL.isTopologicalGroup
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  have : Infinite K := hinf.to_subtype
  have := locallyConnectedSpace_of_isFiniteDimRealLieGroup hKL
  -- a nontrivial torus of `K`
  obtain ⟨a, ha, ha1⟩ : ∃ a ∈ Subgroup.connectedComponentOfOne K, a ≠ 1 := by
    by_contra! h
    have h1 : ({1} : Set K) = connectedComponent 1 :=
      Subset.antisymm (singleton_subset_iff.2 mem_connectedComponent) h
    have : DiscreteTopology K :=
      discreteTopology_of_isOpen_singleton_one (h1 ▸ isOpen_connectedComponent)
    have : Finite K := finite_of_compact_of_discrete
    exact not_finite K
  obtain ⟨T, hT, haT⟩ : ∃ T : Subgroup K, TauCeti.Lie.IsMaximalTorus T ∧ a ∈ T := by
    obtain ⟨-, d, cs, hd⟩ := hKL
    have : LieGroup (𝓡 d) ∞ K := hd
    exact exists_isMaximalTorus_mem_of_mem_connectedComponentOfOne (𝓡 d) ha
  have hTinf : (T : Set K).Infinite :=
    hT.isTorus.isConnected.isPreconnected.infinite_of_nontrivial
      ⟨a, haT, 1, one_mem _, ha1⟩
  have hTc := hT.isTorus.isMulCommutative
  -- after a conjugation, `a` is a rotation about the last axis
  obtain ⟨v, hv1, hav⟩ := exists_unit_fixed (a : SO3)
  obtain ⟨g, hg⟩ := exists_mulVec_eq_e₃ hv1
  have hga : g * a * g⁻¹ ∈ axisRotations := by
    rw [mem_axisRotations, ← hg]
    exact conj_mulVec hav
  have hga1 : g * a * g⁻¹ ≠ 1 := fun h => ha1 (Subtype.ext (conj_eq_one_iff.1 h))
  have hTO : ∀ t ∈ T, g * (t : SO3) * g⁻¹ ∈ axisSymmetries := fun t ht => by
    refine mem_axisSymmetries_of_conj hga hga1 ?_
    have hcomm : (t : SO3) * a = a * t := congrArg (fun z : T => ((z : K) : SO3))
      (hTc.is_comm.comm ⟨t, ht⟩ ⟨a, haT⟩)
    convert hga using 1
    calc g * (t : SO3) * g⁻¹ * (g * a * g⁻¹) * (g * t * g⁻¹)⁻¹
        = g * (t * a) * (t : SO3)⁻¹ * g⁻¹ := by group
      _ = g * a * g⁻¹ := by rw [hcomm]; group
  have hcont : Continuous fun t : K => ((g * (t : SO3) * g⁻¹).1 *ᵥ e₃) 2 :=
    (continuous_apply 2).comp ((continuous_mulVec e₃).comp
      ((continuous_const.mul continuous_subtype_val).mul continuous_const))
  have hTN : ∀ t ∈ T, g * (t : SO3) * g⁻¹ ∈ axisRotations := by
    have hsub : (T : Set K) ⊆ {t | 0 < ((g * (t : SO3) * g⁻¹).1 *ᵥ e₃) 2} := by
      refine hT.isTorus.isConnected.isPreconnected.subset_left_of_subset_union
        (isOpen_lt continuous_const hcont) (isOpen_lt hcont continuous_const)
        (disjoint_left.2 fun t h1 h2 => lt_asymm h1 h2) (fun t ht => ?_) ⟨1, one_mem _, ?_⟩
      · rcases mem_axisSymmetries.1 (hTO t ht) with h | h
        · left
          change 0 < _
          rw [h]
          simp [e₃]
        · right
          change _ < (0 : ℝ)
          rw [h]
          simp [e₃]
      · change 0 < ((g * ((1 : K) : SO3) * g⁻¹).1 *ᵥ e₃) 2
        rw [Subgroup.coe_one, mul_one, mul_inv_cancel, one_mulVec]
        simp [e₃]
    intro t ht
    refine (mem_axisSymmetries.1 (hTO t ht)).resolve_right fun h => ?_
    have h1 : 0 < ((g * (t : SO3) * g⁻¹).1 *ᵥ e₃) 2 := hsub ht
    rw [h] at h1
    norm_num [e₃] at h1
  set K' := K.map (MulAut.conj g).toMonoidHom with hK'
  have hK'c : IsClosed (K' : Set SO3) := by
    rw [hK', Subgroup.coe_map]
    exact ((Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)).isClosedMap _ hK
  have hle : axisRotations ≤ K' := by
    refine axisRotations_le_of_infinite hK'c ?_
    refine (hTinf.image (f := fun t : K => g * (t : SO3) * g⁻¹) ?_).mono ?_
    · intro s _ t _ h
      exact Subtype.ext (mul_left_cancel (mul_right_cancel h))
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨⟨t, t.2, rfl⟩, hTN t ht⟩
  refine ⟨g⁻¹, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  obtain ⟨B, hB, hBA⟩ := hle hA
  change g⁻¹ * A * g⁻¹⁻¹ ∈ K
  rw [← hBA]
  change g⁻¹ * (g * B * g⁻¹) * g⁻¹⁻¹ ∈ K
  convert show B ∈ K from hB using 1
  group

end TopComb.RotationGroup
