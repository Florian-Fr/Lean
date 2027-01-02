import SphericalRips.RipsYdCWQuot
import SphericalRips.RipsAttHomPair

/-!
# Finite CW type of the associated disk and sphere bundles

Let `H` be a finite subgroup of `G = SO(n + 1)`, acting linearly on a real vector space `F` of
dimension `r + 1` through `ρ`, and let `μ` be a disk gauge on `F` preserved by `ρ`. This file shows
that the associated bundles

`D = G ×_H P`, `P = {μ ≤ 1}`, and `S = G ×_H ∂P`, `∂P = {μ = 1}`

(`SphericalRips.AttHom.AttDisk`, `SphericalRips.AttHom.attSphere`) have the homotopy type of finite
CW complexes.

* The zero section `[g] ↦ [g⁻¹, 0]` of `D` over `H \ G` is a homotopy equivalence, with homotopy
  inverse the projection `[g, v] ↦ [g⁻¹]`: the radial contraction `[g, v] ↦ [g, t v]` of the
  fibres deforms `D` onto the zero section (`SphericalRips.YdCW.attDiskHomotopyEquiv`). Since
  `H \ G` has finite CW type, so does `D` (`SphericalRips.YdCW.finiteCWType_attDisk`).
* A linear isomorphism `T : F ≃ ℝ^{r+1}` and the radial projections `v ↦ v / μ(v)` and
  `x ↦ x / ‖x‖` identify `∂P` with the unit sphere `S^r`, and `S` with the orbit space of the
  free action `h • (g, z) = (h g, T ρ_h T⁻¹ z / ‖T ρ_h T⁻¹ z‖)` of `H` on `G × S^r`
  (`SphericalRips.YdCW.attSphereHomeomorph`). That orbit space is a compact manifold, so `S` has
  finite CW type (`SphericalRips.YdCW.finiteCWType_attSphere`).

In the manuscript `D_* = SO(d) ×_{G⁺} P_*` and `S_* = SO(d) ×_{G⁺} ∂P_*` are the pentagonal disk
bundle and its boundary circle bundle (Lemma `lem:attach`).
-/

noncomputable section

open Set Topology TauCeti MulAction SphericalRips.AttHom SphericalRips.Attach

namespace SphericalRips.YdCW

variable {n : ℕ} (H : Subgroup (SOg (n + 1))) {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {μ : F → ℝ} (ρ : H →* (F ≃L[ℝ] F)) (hρ : ∀ h v, μ (ρ h v) = μ v)

/-! ### Points of the disk -/

section DiskPoints

variable (hμ : IsDiskGauge μ)
include hμ

/-- The centre `0` of the disk `P`. -/
def diskZero : Disk μ := ⟨0, by change μ 0 ≤ 1; rw [hμ.map_zero]; exact zero_le_one⟩

/-- The radial contraction `v ↦ t v` of the disk `P`, for `t ∈ [0, 1]`. -/
def diskScale (p : unitInterval × Disk μ) : Disk μ :=
  ⟨(p.1 : ℝ) • (p.2 : F), by
    change μ ((p.1 : ℝ) • (p.2 : F)) ≤ 1
    rw [hμ.smul p.1.2.1]
    exact (mul_le_of_le_one_left (hμ.nonneg _) p.1.2.2).trans p.2.2⟩

theorem continuous_diskScale : Continuous (diskScale hμ) :=
  Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)) _

theorem diskScale_linMap (A : F ≃L[ℝ] F) (hA : ∀ v, μ (A v) = μ v) (t : unitInterval)
    (v : Disk μ) : diskScale hμ (t, linMap A hA v) = linMap A hA (diskScale hμ (t, v)) :=
  Subtype.ext (A.map_smul _ _).symm

theorem linMap_diskZero (A : F ≃L[ℝ] F) (hA : ∀ v, μ (A v) = μ v) :
    linMap A hA (diskZero hμ) = diskZero hμ :=
  Subtype.ext A.map_zero

end DiskPoints

/-! ### The disk bundle deforms onto its zero section -/

section ZeroSection

variable (hμ : IsDiskGauge μ)

/-- A rotation, as a point of `RotTot H`. -/
def rotMk (g : SOg (n + 1)) : RotTot H := g

/-- A point of `RotTot H`, as a rotation. -/
def rotVal (g : RotTot H) : SOg (n + 1) := g

theorem smul_rotMk (h : H) (g : SOg (n + 1)) : h • rotMk H g = rotMk H ((h : SOg (n + 1)) * g) :=
  rfl

/-- The projection `D → H \ G`, `[g, v] ↦ [g⁻¹]`. -/
def attProj : C(AttDisk H ρ hρ, orbitRel.Quotient H (RotTot H)) where
  toFun := Quotient.lift (fun x : AttTot H ρ hρ ↦
      (Quotient.mk _ (rotMk H ((x : SOg (n + 1) × Disk μ).1)⁻¹) :
        orbitRel.Quotient H (RotTot H))) fun x y hxy ↦ by
    obtain ⟨h, rfl⟩ := mem_orbit_iff.1 ((orbitRel_apply).1 hxy)
    refine Quotient.sound ((orbitRel_apply).2 (mem_orbit_iff.2 ⟨h, ?_⟩))
    change (h : SOg (n + 1)) * ((y : SOg (n + 1) × Disk μ).1)⁻¹ =
      ((y : SOg (n + 1) × Disk μ).1 * ((h : SOg (n + 1)))⁻¹)⁻¹
    rw [mul_inv_rev, inv_inv]
  continuous_toFun := by
    refine continuous_quot_lift _ ?_
    change Continuous fun x : SOg (n + 1) × Disk μ ↦
      (Quotient.mk _ (rotMk H x.1⁻¹) : orbitRel.Quotient H (RotTot H))
    have hc : Continuous fun x : SOg (n + 1) × Disk μ ↦ x.1⁻¹ := continuous_inv.comp continuous_fst
    exact continuous_quotient_mk'.comp (show Continuous fun x : SOg (n + 1) × Disk μ ↦
      rotMk H x.1⁻¹ from hc)

/-- The zero section `H \ G → D`, `[g] ↦ [g⁻¹, 0]`. -/
def attZero : C(orbitRel.Quotient H (RotTot H), AttDisk H ρ hρ) where
  toFun := Quotient.lift (fun g : RotTot H ↦
      attMk H ρ hρ (((rotVal H g)⁻¹, diskZero hμ) : SOg (n + 1) × Disk μ))
    fun g g' hgg' ↦ by
    obtain ⟨h, rfl⟩ := mem_orbit_iff.1 ((orbitRel_apply).1 hgg')
    refine Eq.trans ?_ (attMk_smul H ρ hρ h
      (show AttTot H ρ hρ from ((rotVal H g')⁻¹, diskZero hμ)))
    congr 1
    change ((((h : SOg (n + 1)) * rotVal H g')⁻¹, diskZero hμ) :
      SOg (n + 1) × Disk μ) =
      (((rotVal H g')⁻¹ * ((h : SOg (n + 1)))⁻¹,
        linMap (ρ h) (hρ h) (diskZero hμ)) : SOg (n + 1) × Disk μ)
    rw [linMap_diskZero hμ, mul_inv_rev]
  continuous_toFun := by
    refine continuous_quot_lift _ ?_
    change Continuous fun g : SOg (n + 1) ↦ attMk H ρ hρ ((g⁻¹, diskZero hμ) :
      SOg (n + 1) × Disk μ)
    exact continuous_quotient_mk'.comp (continuous_inv.prodMk continuous_const)

/-- The radial contraction of the fibres of `D`. -/
def attContract : C(unitInterval × AttDisk H ρ hρ, AttDisk H ρ hρ) where
  toFun p := Quotient.map (fun x : AttTot H ρ hρ ↦
      (((x : SOg (n + 1) × Disk μ).1, diskScale hμ (p.1, (x : SOg (n + 1) × Disk μ).2)) :
        SOg (n + 1) × Disk μ))
    (fun x y hxy ↦ by
      obtain ⟨h, rfl⟩ := mem_orbit_iff.1 ((orbitRel_apply).1 hxy)
      refine (orbitRel_apply).2 (mem_orbit_iff.2 ⟨h, ?_⟩)
      change ((((y : SOg (n + 1) × Disk μ).1 * ((h : SOg (n + 1)))⁻¹,
        linMap (ρ h) (hρ h) (diskScale hμ (p.1, (y : SOg (n + 1) × Disk μ).2))) :
          SOg (n + 1) × Disk μ)) = ((((y : SOg (n + 1) × Disk μ).1 * ((h : SOg (n + 1)))⁻¹,
        diskScale hμ (p.1, linMap (ρ h) (hρ h) (y : SOg (n + 1) × Disk μ).2)) :
          SOg (n + 1) × Disk μ))
      rw [diskScale_linMap]) p.2
  continuous_toFun := by
    refine isQuotientMap_quotient_mk'.continuous_lift_prod_right ?_
    refine continuous_quotient_mk'.comp ?_
    change Continuous fun p : unitInterval × (SOg (n + 1) × Disk μ) ↦
      (p.2.1, diskScale hμ (p.1, p.2.2))
    exact (continuous_fst.comp continuous_snd).prodMk ((continuous_diskScale hμ).comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))

/-- **The disk bundle is homotopy equivalent to `H \ G`**, by its projection, with homotopy inverse
the zero section. -/
def attDiskHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (AttDisk H ρ hρ) (orbitRel.Quotient H (RotTot H)) where
  toFun := attProj H ρ hρ
  invFun := attZero H ρ hρ hμ
  left_inv := ⟨{
    toContinuousMap := attContract H ρ hρ hμ
    map_zero_left := fun y ↦ by
      induction y using Quotient.inductionOn with
      | h x =>
        change attMk H ρ hρ _ = attMk H ρ hρ _
        congr 1
        refine Prod.ext (inv_inv _).symm (Subtype.ext ?_)
        change ((0 : unitInterval) : ℝ) • ((x : SOg (n + 1) × Disk μ).2 : F) = 0
        simp
    map_one_left := fun y ↦ by
      induction y using Quotient.inductionOn with
      | h x =>
        change attMk H ρ hρ _ = attMk H ρ hρ _
        congr 1
        refine Prod.ext rfl (Subtype.ext ?_)
        change ((1 : unitInterval) : ℝ) • ((x : SOg (n + 1) × Disk μ).2 : F) = _
        simp }⟩
  right_inv := by
    have : (attProj H ρ hρ).comp (attZero H ρ hρ hμ) = ContinuousMap.id _ := by
      ext y
      induction y using Quotient.inductionOn with
      | h g =>
        change Quotient.mk _ (rotMk H ((rotVal H g)⁻¹)⁻¹) = Quotient.mk _ g
        rw [inv_inv]
        rfl
    rw [this]

/-- **The disk bundle has finite CW type.** -/
theorem finiteCWType_attDisk (hμ : IsDiskGauge μ) [Finite H] :
    FiniteCWType (AttDisk H ρ hρ) := by
  have := finiteCWType_rotTot_quotient H
  exact (attDiskHomotopyEquiv H ρ hρ hμ).finiteCWType

end ZeroSection

/-! ### The sphere bundle as an orbit space of `G × S^r` -/

section Sphere

variable {r : ℕ} (T : F ≃L[ℝ] EuclideanSpace ℝ (Fin (r + 1)))

/-- The representation `h ↦ T ρ_h T⁻¹` of `H` on `ℝ^{r+1}`. -/
def conjRep :
    H →* (EuclideanSpace ℝ (Fin (r + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (r + 1))) where
  toFun h := (T.symm.trans (ρ h)).trans T
  map_one' := ContinuousLinearEquiv.ext <| funext fun v ↦ by
    change T (ρ 1 (T.symm v)) = v
    rw [map_one]
    exact T.apply_symm_apply v
  map_mul' a b := ContinuousLinearEquiv.ext <| funext fun v ↦ by
    change T (ρ (a * b) (T.symm v)) = T (ρ a (T.symm (T (ρ b (T.symm v)))))
    rw [map_mul, T.symm_apply_apply]
    rfl

theorem conjRep_apply (h : H) (z : EuclideanSpace ℝ (Fin (r + 1))) :
    conjRep H ρ T h z = T (ρ h (T.symm z)) := rfl

variable {ρ} (hμ : IsDiskGauge μ)

/-- The radial projection `v ↦ v / μ(v)` onto `∂P`. -/
def radP (v : F) : F := (μ v)⁻¹ • v

include hμ in
theorem radP_smul {v : F} {c : ℝ} (hc : 0 < c) : radP (μ := μ) (c • v) = radP (μ := μ) v := by
  unfold radP
  rw [hμ.smul hc.le, smul_smul, mul_inv, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

include hρ in
theorem radP_linMap (h : H) (v : F) : radP (μ := μ) (ρ h v) = ρ h (radP (μ := μ) v) := by
  unfold radP
  rw [hρ, map_smul]

theorem radP_of_eq_one {v : F} (hv : μ v = 1) : radP (μ := μ) v = v := by
  unfold radP
  rw [hv, inv_one, one_smul]

/-- The map `G × S^r → D`, `(g, z) ↦ [g⁻¹, T⁻¹ z / μ(T⁻¹ z)]`. -/
def sphToDisk (p : SphTot r H (conjRep H ρ T)) : AttDisk H ρ hρ :=
  attMk H ρ hρ ((((p : SOg (n + 1) × Sph r).1)⁻¹,
    ⟨radP (μ := μ) (T.symm (p : SOg (n + 1) × Sph r).2), by
      change μ _ ≤ 1
      refine (hμ.radial_eq_one ?_).le
      rw [ne_eq, T.symm.map_eq_zero_iff]
      exact ne_zero_of_mem_sph (p : SOg (n + 1) × Sph r).2.2⟩) : SOg (n + 1) × Disk μ)

theorem continuous_sphToDisk : Continuous (sphToDisk H hρ T hμ) := by
  refine continuous_quotient_mk'.comp ?_
  change Continuous fun p : SOg (n + 1) × Sph r ↦ ((p.1⁻¹, _) : SOg (n + 1) × Disk μ)
  refine (continuous_inv.comp continuous_fst).prodMk (Continuous.subtype_mk ?_ _)
  have hT : Continuous fun p : SOg (n + 1) × Sph r ↦
      T.symm (p.2 : EuclideanSpace ℝ (Fin (r + 1))) :=
    T.symm.continuous.comp (continuous_subtype_val.comp continuous_snd)
  refine ((hμ.continuous.comp hT).inv₀ fun p ↦ ?_).smul hT
  refine (hμ.pos ?_).ne'
  rw [ne_eq, T.symm.map_eq_zero_iff]
  exact ne_zero_of_mem_sph p.2.2

theorem sphToDisk_smul (h : H) (p : SphTot r H (conjRep H ρ T)) :
    sphToDisk H hρ T hμ (h • p) = sphToDisk H hρ T hμ p := by
  unfold sphToDisk
  refine Eq.trans ?_ (attMk_smul H ρ hρ h _)
  congr 1
  refine Prod.ext (α := SOg (n + 1)) (β := Disk μ) ?_ (Subtype.ext ?_)
  · change (((h : SOg (n + 1)) * (p : SOg (n + 1) × Sph r).1))⁻¹ =
      ((p : SOg (n + 1) × Sph r).1)⁻¹ * ((h : SOg (n + 1)))⁻¹
    rw [mul_inv_rev]
  · change radP (μ := μ) (T.symm (‖conjRep H ρ T h (p : SOg (n + 1) × Sph r).2‖⁻¹ •
      conjRep H ρ T h (p : SOg (n + 1) × Sph r).2)) =
      ρ h (radP (μ := μ) (T.symm (p : SOg (n + 1) × Sph r).2))
    have h0 : conjRep H ρ T h (p : SOg (n + 1) × Sph r).2 ≠ 0 := by
      rw [ne_eq, ContinuousLinearEquiv.map_eq_zero_iff]
      exact ne_zero_of_mem_sph (p : SOg (n + 1) × Sph r).2.2
    rw [map_smul, radP_smul hμ (inv_pos.2 (norm_pos_iff.2 h0)), conjRep_apply,
      ContinuousLinearEquiv.symm_apply_apply, radP_linMap H hρ]

/-- The map `H \ (G × S^r) → S`. -/
def sphQuotToSphere : C(orbitRel.Quotient H (SphTot r H (conjRep H ρ T)), attSphere H ρ hρ) where
  toFun q := ⟨Quotient.lift (sphToDisk H hρ T hμ) (fun p p' hpp' ↦ by
      obtain ⟨h, rfl⟩ := mem_orbit_iff.1 ((orbitRel_apply).1 hpp')
      exact sphToDisk_smul H hρ T hμ h p') q, by
    induction q using Quotient.inductionOn with
    | h p =>
      change μ (radP (μ := μ) (T.symm (p : SOg (n + 1) × Sph r).2)) = 1
      refine hμ.radial_eq_one ?_
      rw [ne_eq, T.symm.map_eq_zero_iff]
      exact ne_zero_of_mem_sph (p : SOg (n + 1) × Sph r).2.2⟩
  continuous_toFun :=
    ((continuous_sphToDisk H hρ T hμ).quotient_lift _).subtype_mk _

/-- The radial projection `x ↦ x / ‖x‖`, as a map to the sphere. -/
def nrmSph (x : EuclideanSpace ℝ (Fin (r + 1))) (hx : x ≠ 0) : Sph r :=
  ⟨‖x‖⁻¹ • x, by simp [norm_smul, hx]⟩

include hμ in
theorem nrm_T_radP (z : Sph r) :
    ‖T (radP (μ := μ) (T.symm z))‖⁻¹ • T (radP (μ := μ) (T.symm z)) =
      (z : EuclideanSpace ℝ (Fin (r + 1))) := by
  have hz : (z : EuclideanSpace ℝ (Fin (r + 1))) ≠ 0 := ne_zero_of_mem_sph z.2
  have hc : 0 < (μ (T.symm z))⁻¹ := by
    refine inv_pos.2 (hμ.pos ?_)
    rw [ne_eq, T.symm.map_eq_zero_iff]
    exact hz
  unfold radP
  rw [map_smul, ContinuousLinearEquiv.apply_symm_apply, inv_norm_smul_pos hc]
  have : ‖(z : EuclideanSpace ℝ (Fin (r + 1)))‖ = 1 := by simp
  rw [this, inv_one, one_smul]

theorem sphQuotToSphere_injective [Finite H] :
    Function.Injective (sphQuotToSphere H hρ T hμ) := by
  intro q q' hqq'
  induction q using Quotient.inductionOn with
  | h p =>
  induction q' using Quotient.inductionOn with
  | h p' =>
  have h1 : attMk H ρ hρ _ = attMk H ρ hρ _ := congrArg Subtype.val hqq'
  obtain ⟨h, hh⟩ := mem_orbit_iff.1 ((orbitRel_apply).1 (Quotient.exact h1))
  refine Quotient.sound ((orbitRel_apply).2 (mem_orbit_iff.2 ⟨h, ?_⟩))
  have hfst := congrArg (fun x : SOg (n + 1) × Disk μ ↦ x.1) hh
  have hsnd := congrArg (fun x : SOg (n + 1) × Disk μ ↦ (x.2 : F)) hh
  change ((p' : SOg (n + 1) × Sph r).1)⁻¹ * ((h : SOg (n + 1)))⁻¹ =
    ((p : SOg (n + 1) × Sph r).1)⁻¹ at hfst
  change ρ h (radP (μ := μ) (T.symm (p' : SOg (n + 1) × Sph r).2)) =
    radP (μ := μ) (T.symm (p : SOg (n + 1) × Sph r).2) at hsnd
  change ((((h : SOg (n + 1)) * (p' : SOg (n + 1) × Sph r).1,
    sphMap (conjRep H ρ T h) (p' : SOg (n + 1) × Sph r).2)) : SOg (n + 1) × Sph r) =
      (p : SOg (n + 1) × Sph r)
  refine Prod.ext ?_ (Subtype.ext ?_)
  · rw [← mul_inv_rev] at hfst
    exact inv_injective hfst
  · rw [coe_sphMap, ← nrm_T_radP T hμ (p : SOg (n + 1) × Sph r).2, ← hsnd]
    set z := (p' : SOg (n + 1) × Sph r).2
    have hz : (z : EuclideanSpace ℝ (Fin (r + 1))) ≠ 0 := ne_zero_of_mem_sph z.2
    have hc : 0 < (μ (T.symm z))⁻¹ := by
      refine inv_pos.2 (hμ.pos ?_)
      rw [ne_eq, T.symm.map_eq_zero_iff]
      exact hz
    have : T (ρ h (radP (μ := μ) (T.symm z))) =
        (μ (T.symm z))⁻¹ • conjRep H ρ T h z := by
      unfold radP
      rw [map_smul, map_smul, conjRep_apply]
    rw [this, inv_norm_smul_pos hc]

theorem sphQuotToSphere_surjective :
    Function.Surjective (sphQuotToSphere H hρ T hμ) := by
  rintro ⟨y, hy⟩
  induction y using Quotient.inductionOn with
  | h x =>
  have hv : μ ((x : SOg (n + 1) × Disk μ).2 : F) = 1 := hy
  have hv0 : ((x : SOg (n + 1) × Disk μ).2 : F) ≠ 0 := hμ.ne_zero_of_eq_one hv
  have hT0 : T ((x : SOg (n + 1) × Disk μ).2 : F) ≠ 0 := by
    rwa [ne_eq, T.map_eq_zero_iff]
  refine ⟨Quotient.mk _ (show SphTot r H (conjRep H ρ T) from
    (((x : SOg (n + 1) × Disk μ).1)⁻¹, nrmSph _ hT0)), Subtype.ext ?_⟩
  change attMk H ρ hρ _ = attMk H ρ hρ _
  congr 1
  refine Prod.ext (inv_inv _) (Subtype.ext ?_)
  change radP (μ := μ) (T.symm (‖T ((x : SOg (n + 1) × Disk μ).2 : F)‖⁻¹ •
    T ((x : SOg (n + 1) × Disk μ).2 : F))) = _
  rw [map_smul, ContinuousLinearEquiv.symm_apply_apply,
    radP_smul hμ (inv_pos.2 (norm_pos_iff.2 hT0)), radP_of_eq_one hv]

include hμ in
theorem t2Space_attDisk [FiniteDimensional ℝ F] [Finite H] : T2Space (AttDisk H ρ hρ) := by
  have : LocallyCompactSpace (Disk μ) := (isClosed_diskSet hμ).locallyCompactSpace
  have : LocallyCompactSpace (AttTot H ρ hρ) :=
    inferInstanceAs (LocallyCompactSpace (SOg (n + 1) × Disk μ))
  exact t2Space_of_properlyDiscontinuousSMul_of_t2Space

/-- **The sphere bundle `S = G ×_H ∂P` is homeomorphic to `H \ (G × S^r)`.** -/
def attSphereHomeomorph [FiniteDimensional ℝ F] [Finite H] :
    orbitRel.Quotient H (SphTot r H (conjRep H ρ T)) ≃ₜ attSphere H ρ hρ := by
  have := t2Space_attDisk H hρ hμ
  exact (sphQuotToSphere H hρ T hμ).continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨sphQuotToSphere_injective H hρ T hμ,
      sphQuotToSphere_surjective H hρ T hμ⟩)

omit T in
include hμ in
/-- **The sphere bundle has finite CW type.** -/
theorem finiteCWType_attSphere [FiniteDimensional ℝ F] [Finite H]
    (hF : Module.finrank ℝ F = r + 1) : FiniteCWType (attSphere H ρ hρ) := by
  let T : F ≃L[ℝ] EuclideanSpace ℝ (Fin (r + 1)) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [hF, finrank_euclideanSpace_fin])
  have := finiteCWType_sphTot_quotient H (conjRep H ρ T)
  exact (attSphereHomeomorph H hρ T hμ).symm.finiteCWType

end Sphere

end SphericalRips.YdCW
