module

public import TopComb.Manifold.Surface.A3Circle
public import TopComb.Manifold.Surface.A2Complex
public import TauCeti.AlgebraicTopology.Disk

/-!
# The handles as closed discs

Half A3 of the normal form of closed surfaces (track SF of Theorem 1.7(b) of arXiv:2107.09816).
The handles `𝔻 k × 𝔻 (2 - k)` of TauCeti's handle attachment are compared with the closed unit
disc `Disk` of `ℂ`: `diskTwo : Disk ≃ₜ 𝔻 2` (a linear isometry `ℂ ≃ ℝ²`), the one-point disk
`𝔻 0`, the circle `∂𝔻 2` (`sphTwo`), and the boundary circle of `Disk` as the union of the `m`
edges `edgeDisk m l τ` (`exists_edgeDisk`).
-/

@[expose] public section

open Set Topology Function Real

noncomputable section

universe u

namespace TopComb.Surface

/-- The coordinate vector of a point of the Euclidean disk `𝔻 n`. -/
def dvec {n : ℕ} (w : TopCat.disk.{u} n) : EuclideanSpace ℝ (Fin n) :=
  ((w : ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
    EuclideanSpace ℝ (Fin n))

theorem continuous_dvec {n : ℕ} : Continuous (dvec.{u} (n := n)) :=
  continuous_subtype_val.comp continuous_uliftDown

theorem norm_dvec_le {n : ℕ} (w : TopCat.disk.{u} n) : ‖dvec w‖ ≤ 1 :=
  mem_closedBall_zero_iff.1
    (w : ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).down.2

theorem dvec_injective {n : ℕ} : Injective (dvec.{u} (n := n)) := fun a b h => by
  exact ULift.ext (Subtype.ext h)

/-- The point of `𝔻 n` with given coordinates. -/
def dmk {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ ≤ 1) : TopCat.disk.{u} n :=
  (ULift.up ⟨v, mem_closedBall_zero_iff.2 hv⟩ :
    ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))

@[simp]
theorem dvec_dmk {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ ≤ 1) :
    dvec (dmk.{u} v hv) = v := rfl

theorem mem_range_incl_iff {n : ℕ} (w : TopCat.disk.{u} n) :
    w ∈ range (TopCat.diskBoundaryInclusion.{u} n) ↔ ‖dvec w‖ = 1 :=
  TauCeti.mem_range_diskBoundaryInclusion_iff w

theorem dvec_incl {n : ℕ} (b : TopCat.diskBoundary.{u} n) :
    dvec (TopCat.diskBoundaryInclusion n b) =
      ((b : ULift.{u} (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
        EuclideanSpace ℝ (Fin n)) :=
  TauCeti.TopCat.coe_diskBoundaryInclusion_apply_down n b

theorem incl_injective (n : ℕ) : Injective (TopCat.diskBoundaryInclusion.{u} n) :=
  (TopCat.mono_iff_injective _).mp inferInstance

/-! ### `𝔻 0` and `𝔻 2` -/

instance unique_disk_zero : Unique (TopCat.disk.{u} 0) where
  default := TauCeti.diskCenter 0
  uniq _ := dvec_injective (Subsingleton.elim _ _)

instance unique_disk_two_sub_two : Unique (TopCat.disk.{u} (2 - 2)) :=
  inferInstanceAs (Unique (TopCat.disk.{u} 0))

instance unique_disk_one_sub_one : Unique (TopCat.disk.{u} (1 - 1)) :=
  inferInstanceAs (Unique (TopCat.disk.{u} 0))

theorem not_mem_range_incl_zero (w : TopCat.disk.{u} 0) :
    w ∉ range (TopCat.diskBoundaryInclusion.{u} 0) := fun ⟨b, _⟩ => isEmptyElim b

/-- The disk `𝔻 2` as the closed unit disc of `ℂ`. -/
def diskTwo : Disk ≃ₜ TopCat.disk.{u} 2 :=
  Complex.orthonormalBasisOneI.repr.closedBallHomeomorphDisk

theorem dvec_diskTwo (z : Disk) :
    dvec (diskTwo.{u} z) = Complex.orthonormalBasisOneI.repr (z : ℂ) := by
  unfold diskTwo dvec
  exact LinearIsometryEquiv.coe_closedBallHomeomorphDisk_apply_down _ z

theorem norm_dvec_diskTwo (z : Disk) : ‖dvec (diskTwo.{u} z)‖ = ‖(z : ℂ)‖ := by
  rw [dvec_diskTwo]; exact Complex.orthonormalBasisOneI.repr.norm_map _

theorem mem_range_incl_diskTwo (z : Disk) :
    diskTwo.{u} z ∈ range (TopCat.diskBoundaryInclusion.{u} 2) ↔ ‖(z : ℂ)‖ = 1 := by
  rw [mem_range_incl_iff, norm_dvec_diskTwo]

/-- A point of the unit circle as a point of the disc. -/
def S1.toDisk (u : S1) : Disk := ⟨u, Metric.sphere_subset_closedBall u.2⟩

theorem continuous_S1_toDisk : Continuous S1.toDisk :=
  continuous_subtype_val.subtype_mk _

/-- The point of `∂𝔻 2` of a point of the unit circle. -/
def sphTwo (w : S1) : TopCat.diskBoundary.{u} 2 :=
  (ULift.up ⟨dvec (diskTwo.{u} w.toDisk), by
    rw [mem_sphere_zero_iff_norm, norm_dvec_diskTwo]; exact norm_coe_S1 w⟩ :
    ULift.{u} (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))

theorem incl_sphTwo (w : S1) :
    TopCat.diskBoundaryInclusion 2 (sphTwo.{u} w) = diskTwo.{u} w.toDisk :=
  dvec_injective ((dvec_incl _).trans rfl)

theorem continuous_sphTwo : Continuous sphTwo.{u} := by
  refine continuous_uliftUp.comp (Continuous.subtype_mk ?_ _)
  exact continuous_dvec.comp (diskTwo.continuous.comp continuous_S1_toDisk)

/-! ### The boundary circle of `Disk` as a union of edges -/

theorem coe_edgeDisk (m l : ℕ) (τ : ℝ) : (edgeDisk m l τ : ℂ) = circ ((l + τ) / m) := by
  simp [edgeDisk, polar, edgeTurn]

theorem norm_edgeDisk (m l : ℕ) (τ : ℝ) : ‖(edgeDisk m l τ : ℂ)‖ = 1 := by
  rw [coe_edgeDisk, norm_circ]

theorem edgeDisk_one (m l : ℕ) : edgeDisk m l 1 = edgeDisk m (l + 1) 0 := by
  apply Subtype.ext; rw [coe_edgeDisk, coe_edgeDisk]; push_cast; ring_nf

theorem edgeDisk_last {m : ℕ} (hm : 0 < m) : edgeDisk m (m - 1) 1 = edgeDisk m 0 0 := by
  apply Subtype.ext
  rw [coe_edgeDisk, coe_edgeDisk, Nat.cast_sub (by omega)]
  have : ((m : ℝ) - (1 : ℕ) + 1) / m = 0 / m + ((1 : ℤ) : ℝ) := by
    have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp; push_cast; ring
  rw [this, circ_add_int]; simp

theorem exists_edgeDisk {m : ℕ} (hm : 0 < m) {z : Disk} (hz : ‖(z : ℂ)‖ = 1) :
    ∃ l < m, ∃ τ ∈ Icc (0 : ℝ) 1, z = edgeDisk m l τ := by
  obtain ⟨r, hr, t, ht, rfl⟩ := exists_polarD z
  have hr1 : r = 1 := by
    rw [coe_polarD, norm_polar hr.1] at hz; exact hz
  subst hr1
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set u := (m : ℝ) * t with hu
  have hu0 : 0 ≤ u := mul_nonneg hm'.le ht.1
  have hum : u ≤ m := by rw [hu]; nth_rw 2 [← mul_one (m : ℝ)]; exact mul_le_mul_of_nonneg_left ht.2 hm'.le
  rcases hum.lt_or_eq with hum | hum
  · have hfl : ⌊u⌋₊ < m := by rw [Nat.floor_lt hu0]; exact hum
    refine ⟨⌊u⌋₊, hfl, u - ⌊u⌋₊, ⟨by linarith [Nat.floor_le hu0],
      by linarith [Nat.lt_floor_add_one u]⟩, Subtype.ext ?_⟩
    rw [coe_edgeDisk, coe_polarD, polar, Complex.ofReal_one, one_mul]
    congr 1
    rw [add_sub_cancel, hu]; field_simp
  · refine ⟨m - 1, by omega, 1, ⟨zero_le_one, le_rfl⟩, Subtype.ext ?_⟩
    rw [coe_edgeDisk, coe_polarD, polar, Complex.ofReal_one, one_mul, Nat.cast_sub (by omega)]
    congr 1
    have ht1 : t = 1 := by
      have : (m : ℝ) * t = m * 1 := by rw [← hu, hum, mul_one]
      exact mul_left_cancel₀ hm'.ne' this
    rw [ht1]; push_cast; field_simp; ring

/-- The edge points as angles. -/
theorem edgeDisk_eq_edgeDisk_iff {m l l' : ℕ} {τ τ' : ℝ} :
    edgeDisk m l τ = edgeDisk m l' τ' ↔ circS ((l + τ) / m) = circS ((l' + τ') / m) := by
  rw [Subtype.ext_iff, Subtype.ext_iff, coe_edgeDisk, coe_edgeDisk]; rfl

theorem S1.toDisk_injective : Injective S1.toDisk := fun a b h => by
  apply Subtype.ext
  have := congrArg (fun z : Disk => (z : ℂ)) h
  exact this

theorem sphTwo_injective : Injective sphTwo.{u} := fun a b h => by
  have := congrArg (TopCat.diskBoundaryInclusion 2) h
  rw [incl_sphTwo, incl_sphTwo] at this
  exact S1.toDisk_injective (diskTwo.injective this)

theorem exists_sphTwo (b : TopCat.diskBoundary.{u} 2) : ∃ w, sphTwo.{u} w = b := by
  set z := diskTwo.{u}.symm (TopCat.diskBoundaryInclusion 2 b) with hz
  have hz1 : ‖(z : ℂ)‖ = 1 := by
    rw [← mem_range_incl_diskTwo.{u}, hz, Homeomorph.apply_symm_apply]; exact ⟨b, rfl⟩
  refine ⟨⟨z, mem_sphere_zero_iff_norm.2 hz1⟩, incl_injective 2 ?_⟩
  rw [incl_sphTwo]
  change diskTwo z = _
  rw [hz, Homeomorph.apply_symm_apply]

end TopComb.Surface
