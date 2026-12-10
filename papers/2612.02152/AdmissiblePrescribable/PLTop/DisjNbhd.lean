module

public import AdmissiblePrescribable.PLTop.SurgeryInputs
public import AdmissiblePrescribable.RegNbhd.Input
public import AdmissiblePrescribable.PLTop.PolyBasic

@[expose] public section

/-!
# Regular neighbourhoods of the disk (Thm 6.1)

The regular neighbourhood of a step is `U = {h ≤ 0}` for a PL function `h` from C3(b)
(`RegNbhdConeInput`, proved: `regNbhdConeInput`). It pulls back along each map `F` on a cube that
meets the disk in a point or an arc to a sub-ball `{u ∈ I | h (F u) ≤ 0}` (`IsSubBall`), and `F`
is proper from it into `U`. `exists_regNbhd` chooses `U` inside a given thin neighbourhood of the
disk, for two maps `F`, `G` and a finite family of further maps (the probes).
-/

noncomputable section

open Set Filter Topology Module

namespace AdmissiblePrescribable

variable {d : ℕ}

/-- `{u ∈ I^m | h (F u) ≤ 0}` is a PL `m`-ball in the interior of the cube, with interior
`{u ∈ I^m | h (F u) < 0}`. -/
def IsSubBall {m : ℕ} (h : (Fin d → ℝ) → ℝ) (F : (Fin m → ℝ) → Fin d → ℝ) : Prop :=
  IsPLBall m {u | u ∈ unitCube m ∧ h (F u) ≤ 0} ∧
    {u | u ∈ unitCube m ∧ h (F u) ≤ 0} ⊆ interior (unitCube m) ∧
    interior {u | u ∈ unitCube m ∧ h (F u) ≤ 0} = {u | u ∈ unitCube m ∧ h (F u) < 0}

/-- The frontier of a sublevel set `{h ≤ 0}` with interior `{h < 0}`, for continuous `h`, is
`{h = 0}`. -/
theorem frontier_sublevel {h : (Fin d → ℝ) → ℝ} (hh : Continuous h)
    (hint : interior {z | h z ≤ 0} = {z | h z < 0}) :
    frontier {z | h z ≤ 0} = {z | h z = 0} := by
  rw [(isClosed_le hh continuous_const).frontier_eq, hint]
  ext z
  simp only [Set.mem_sdiff, mem_ofPred_eq, not_lt]
  exact ⟨fun hz => le_antisymm hz.1 hz.2, fun hz => ⟨hz.le, hz.ge⟩⟩

/-- The sub-ball's frontier is where `h ∘ F` vanishes. -/
theorem IsSubBall.frontier_eq {m : ℕ} {h : (Fin d → ℝ) → ℝ} {F : (Fin m → ℝ) → Fin d → ℝ}
    (hb : IsSubBall h F) (hh : Continuous h) (hF : ContinuousOn F (unitCube m)) :
    frontier {u | u ∈ unitCube m ∧ h (F u) ≤ 0} = {u | u ∈ unitCube m ∧ h (F u) = 0} := by
  have hc : IsClosed {u | u ∈ unitCube m ∧ h (F u) ≤ 0} :=
    (hh.comp_continuousOn hF).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  rw [hc.frontier_eq, hb.2.2]
  ext u
  simp only [Set.mem_sdiff, mem_ofPred_eq, not_and, not_lt]
  exact ⟨fun hu => ⟨hu.1.1, le_antisymm hu.1.2 (hu.2 hu.1.1)⟩,
    fun hu => ⟨⟨hu.1, hu.2.le⟩, fun _ => hu.2.ge⟩⟩

/-- `F` is proper from its sub-ball into `{h ≤ 0}`. -/
theorem IsSubBall.isProperInto {m : ℕ} {h : (Fin d → ℝ) → ℝ} {F : (Fin m → ℝ) → Fin d → ℝ}
    (hb : IsSubBall h F) (hh : Continuous h) (hF : ContinuousOn F (unitCube m))
    (hint : interior {z | h z ≤ 0} = {z | h z < 0}) :
    IsProperInto F {u | u ∈ unitCube m ∧ h (F u) ≤ 0} {z | h z ≤ 0} := by
  refine ⟨fun u hu => hu.2, fun u hu => ?_⟩
  rw [frontier_sublevel hh hint, hb.frontier_eq hh hF]
  exact ⟨fun hu' => ⟨hu.1, hu'⟩, fun hu' => hu'.2⟩

/-- A PL map on the cube, injective there and taking the interior of the cube onto the interior
of the image, takes the frontier of the cube onto the frontier of the image. -/
private theorem image_frontier_unitCube {m : ℕ} {φ : (Fin m → ℝ) → Fin m → ℝ}
    (hφ : TauCeti.IsPiecewiseAffineOn φ (unitCube m)) (hφinj : InjOn φ (unitCube m))
    (hφint : φ '' interior (unitCube m) = interior (φ '' unitCube m)) :
    φ '' frontier (unitCube m) = frontier (φ '' unitCube m) := by
  rw [(isCompact_unitCube m).isClosed.frontier_eq,
    ((isCompact_unitCube m).image_of_continuousOn hφ.continuousOn).isClosed.frontier_eq,
    ← hφint, hφinj.image_sdiff_subset interior_subset]

/-- A PL ball `b ⊆ I^m` with interior `{h ∘ F < 0}`: composing `F` with its parametrization gives
a map proper from the cube into `{h ≤ 0}`. -/
theorem IsSubBall.isProperInto_comp {m : ℕ} {h : (Fin d → ℝ) → ℝ}
    {F : (Fin m → ℝ) → Fin d → ℝ} (hb : IsSubBall h F) (hh : Continuous h)
    (hF : ContinuousOn F (unitCube m)) (hint : interior {z | h z ≤ 0} = {z | h z < 0})
    {φ : (Fin m → ℝ) → Fin m → ℝ} (hφ : TauCeti.IsPiecewiseAffineOn φ (unitCube m))
    (hφinj : InjOn φ (unitCube m))
    (hφim : φ '' unitCube m = {u | u ∈ unitCube m ∧ h (F u) ≤ 0})
    (hφint : φ '' interior (unitCube m) = interior {u | u ∈ unitCube m ∧ h (F u) ≤ 0}) :
    IsProperInto (fun w => F (φ w)) (unitCube m) {z | h z ≤ 0} := by
  have hfr := image_frontier_unitCube hφ hφinj (hφim ▸ hφint)
  rw [hφim, hb.frontier_eq hh hF] at hfr
  have hφI : MapsTo φ (unitCube m) {u | u ∈ unitCube m ∧ h (F u) ≤ 0} :=
    fun w hw => hφim.subset (mem_image_of_mem φ hw)
  refine ⟨fun w hw => (hφI hw).2, fun w hw => ?_⟩
  rw [frontier_sublevel hh hint,
    ← hφinj.mem_image_iff (isCompact_unitCube m).isClosed.frontier_subset hw, hfr]
  exact ⟨fun hw' => ⟨(hφI hw).1, hw'⟩, fun hw' => hw'.2⟩

/-- **The regular neighbourhood of a step** (C3(b)): inside any thin neighbourhood of the disk,
for the maps `F`, `G` and the probes `pr j`, each meeting the disk in a point or an arc in the
interior of its cube. -/
theorem exists_regNbhd {disk : Set (Fin d → ℝ)}
    (hdisk : IsConeDisk disk) {p q : ℕ} {F : (Fin p → ℝ) → Fin d → ℝ}
    {G : (Fin q → ℝ) → Fin d → ℝ} (hF : TauCeti.IsPiecewiseAffineOn F (unitCube p))
    (hG : TauCeti.IsPiecewiseAffineOn G (unitCube q))
    (hFa : ∃ j ≤ 1, IsPLBallIn j (F ⁻¹' disk ∩ unitCube p))
    (hGa : ∃ j ≤ 1, IsPLBallIn j (G ⁻¹' disk ∩ unitCube q))
    (hFi : F ⁻¹' disk ∩ unitCube p ⊆ interior (unitCube p))
    (hGi : G ⁻¹' disk ∩ unitCube q ⊆ interior (unitCube q))
    {ι : Type} [Finite ι] {m : ι → ℕ} {pr : ∀ j, (Fin (m j) → ℝ) → Fin d → ℝ}
    (hpr : ∀ j, TauCeti.IsPiecewiseAffineOn (pr j) (unitCube (m j)))
    (hpra : ∀ j, ∃ k ≤ 1, IsPLBallIn k (pr j ⁻¹' disk ∩ unitCube (m j)))
    (hpri : ∀ j, pr j ⁻¹' disk ∩ unitCube (m j) ⊆ interior (unitCube (m j)))
    {P : Set (Fin d → ℝ) → Prop} (hP : ∀ᶠ U in (𝓝ˢ disk).smallSets, P U) :
    ∃ h : (Fin d → ℝ) → ℝ, TauCeti.IsPiecewiseAffineOn h univ ∧
      IsPLBall d {z | h z ≤ 0} ∧ interior {z | h z ≤ 0} = {z | h z < 0} ∧
      disk ⊆ {z | h z < 0} ∧ P {z | h z ≤ 0} ∧ IsSubBall h F ∧ IsSubBall h G ∧
      ∀ j, IsSubBall h (pr j) := by
  obtain ⟨O', hO', hPO'⟩ := eventually_smallSets.1 hP
  obtain ⟨O, hO, hdO, hOO'⟩ := mem_nhdsSet_iff_exists.1 hO'
  -- the family `F`, `G`, `pr j`, indexed by `none`, `some none` and `some (some j)`
  obtain ⟨h, hPL, hball, hsub, hdisk', hint, hsb⟩ := regNbhdConeInput d disk O hdisk hO hdO
    (Option (Option ι))
    (fun i => match i with | none => p | some none => q | some (some j) => m j)
    (fun i => match i with | none => F | some none => G | some (some j) => pr j)
    (by rintro (_ | _ | j); exacts [hF, hG, hpr j])
    (by rintro (_ | _ | j); exacts [hFa, hGa, hpra j])
    (by rintro (_ | _ | j); exacts [hFi, hGi, hpri j])
  exact ⟨h, hPL, hball, hint, hdisk', hPO' _ (hsub.trans hOO'), hsb none, hsb (some none),
    fun j => hsb (some (some j))⟩

end AdmissiblePrescribable
