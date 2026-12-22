module

public import TauCeti.Topology.Homotopy.MappingPath.Basic
public import TauCeti.Topology.Homotopy.Extension.MappingCylinder
public import TauCeti.Topology.Homotopy.Extension.DeformationRetract

/-!
# Contracting a mapping path space over its target

For a homotopy equivalence, the bottom face of the mapping cylinder is a strong deformation
retract. A point of the mapping path space determines a path in the cylinder, first travelling
up a vertical segment and then following the given path in the target. Slide its starting
point along this path, retracting the new start to the bottom face and projecting the rest.

Only the ordinary mapping cylinder enters the proof. In the equivariant application it is the
mapping **path** space which carries the group action. This avoids local compactness assumptions
on the acting group.
-/

@[expose] public section

noncomputable section

open Set ContinuousMap TauCeti unitInterval
open TauCeti.MappingCylinder

namespace TopComb.Dold

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private theorem cylinderRetract (f : X ≃ₕ Y) :
    ∃ R : C(I × MappingCylinder f.toFun, MappingCylinder f.toFun),
      (∀ m, R (0, m) = m) ∧
      (∀ m, R (1, m) ∈ range (incl f.toFun)) ∧
      (∀ t x, R (t, incl f.toFun x) = incl f.toFun x) := by
  let A := range (incl f.toFun)
  let e := (inclHomeomorph f.toFun).symm.toHomotopyEquiv
  let k := (e.trans f).trans (homotopyEquiv f.toFun).symm
  have h : (ContinuousMap.subtypeVal A).Homotopic k.toFun := by
    have h' := (incl_homotopic_mkBase_comp (f := f.toFun)).comp (Homotopic.refl e.toFun)
    have he : (incl f.toFun).comp e.toFun = ContinuousMap.subtypeVal A := by
      apply ContinuousMap.ext
      intro a
      have ha := congrArg Subtype.val ((inclHomeomorph f.toFun).apply_symm_apply a)
      rw [inclHomeomorph_apply_coe] at ha
      exact ha
    rw [he] at h'
    have hk : k.toFun = ((mkBase f.toFun).comp f.toFun).comp e.toFun := by
      apply ContinuousMap.ext
      intro a
      exact homotopyEquiv_symm_apply _
    rw [hk]
    exact h'
  obtain ⟨r, _, ⟨R⟩⟩ := hasHomotopyExtensionProperty_range_incl.exists_strong_deformation_retraction
    k.invFun (((Homotopic.refl k.invFun).comp h).trans k.left_inv)
    ((h.comp (Homotopic.refl k.invFun)).trans k.right_inv)
  exact ⟨R.toHomotopy.toContinuousMap, R.map_zero_left, fun m => by
    rw [show R.toHomotopy.toContinuousMap (1, m) = (r m).val from R.map_one_left m]
    exact (r m).property, fun t x => R.eq_fst t ⟨x, rfl⟩⟩

private def delay (a u : I) : I :=
  projIcc 0 1 zero_le_one ((1 + (a : ℝ)) * (u : ℝ) - (a : ℝ))

private theorem continuous_delay : Continuous fun p : I × I => delay p.1 p.2 :=
  continuous_projIcc.comp (by fun_prop : Continuous fun p : I × I =>
    (1 + (p.1 : ℝ)) * (p.2 : ℝ) - (p.1 : ℝ))

private theorem delay_start (a : I) : delay a 0 = 0 := by
  unfold delay
  apply projIcc_of_le_left
  simp [a.2.1]

private theorem delay_end (a : I) : delay a 1 = 1 := by
  unfold delay
  apply projIcc_of_right_le
  simp

private theorem delay_zero (u : I) : delay 0 u = u := by
  unfold delay
  simp only [show ((0 : I) : ℝ) = 0 from rfl, add_zero, one_mul, sub_zero]
  exact projIcc_of_mem _ u.property

/-- First go up the cylinder, then along the path in its base. -/
private theorem cylinderPath (f : C(X, Y)) :
    ∃ W : C(I × MappingPathSpace f, MappingCylinder f),
      (∀ p, W (0, p) = incl f p.val.1) ∧
      (∀ p, W (1, p) = mkBase f (p.val.2 1)) ∧
      ∀ u p, proj f (W (u, p)) = p.val.2 (delay 1 u) := by
  let L : Homotopy ((incl f).comp (MappingPathSpace.proj f))
      ((mkBase f).comp (f.comp (MappingPathSpace.proj f))) := {
    toFun z := mkCyl f (z.1, z.2.val.1)
    continuous_toFun := by fun_prop
    map_zero_left _ := by simp
    map_one_left _ := by simp }
  let H : Homotopy ((mkBase f).comp (f.comp (MappingPathSpace.proj f)))
      ((mkBase f).comp (MappingPathSpace.endpoint f)) := {
    toFun z := mkBase f (z.2.val.2 z.1)
    continuous_toFun := by fun_prop
    map_zero_left p := by simp [p.property]
    map_one_left _ := by simp }
  refine ⟨(L.trans H).toContinuousMap, fun p => ?_, fun p => ?_, ?_⟩
  · simp
  · simp
  intro u p
  change proj f ((L.trans H) (u, p)) = _
  rw [Homotopy.trans_apply]
  simp only [delay, show ((1 : I) : ℝ) = 1 from rfl]
  split_ifs with hu
  · rw [projIcc_of_le_left _ (by linarith)]
    exact (proj_mkCyl (f := f) _).trans p.property.symm
  · have hm : (1 + 1 : ℝ) * u - 1 ∈ I := ⟨by linarith, by linarith [u.2.2]⟩
    rw [projIcc_of_mem _ hm]
    refine (proj_mkBase (f := f) _).trans ?_
    apply congrArg p.val.2
    apply Subtype.ext
    change (2 : ℝ) * u - 1 = (1 + 1 : ℝ) * u - 1
    ring

/-- The projection from the mapping path space of a homotopy equivalence admits a
continuous section and a contraction along the fibres of the endpoint map. -/
theorem mappingPathContraction (f : X ≃ₕ Y) :
    (∃ s : C(Y, MappingPathSpace f.toFun), ∀ y, (s y).val.2 1 = y) ∧
    ∃ H : C(I × MappingPathSpace f.toFun, MappingPathSpace f.toFun),
      (∀ p, H (0, p) = p) ∧
      (∀ p q, p.val.2 1 = q.val.2 1 → H (1, p) = H (1, q)) ∧
      (∀ a p, (H (a, p)).val.2 1 = p.val.2 1) := by
  obtain ⟨R, hR0, hR1, hfix⟩ := cylinderRetract f
  obtain ⟨W, hW0, hW1, hproj⟩ := cylinderPath f.toFun
  let P := MappingPathSpace f.toFun
  let r : C(MappingCylinder f.toFun, X) :=
    ⟨fun m => (inclHomeomorph f.toFun).symm ⟨R (1, m), hR1 m⟩, by fun_prop⟩
  have hr (m : MappingCylinder f.toFun) : incl f.toFun (r m) = R (1, m) := by
    have h := congrArg Subtype.val
      ((inclHomeomorph f.toFun).apply_symm_apply ⟨R (1, m), hR1 m⟩)
    rw [inclHomeomorph_apply_coe] at h
    exact h
  have hrx (x : X) : r (incl f.toFun x) = x :=
    isClosedEmbedding_incl.injective ((hr _).trans (hfix 1 x))
  have hrf (m : MappingCylinder f.toFun) : proj f.toFun (R (1, m)) = f.toFun (r m) := by
    rw [← hr, incl_apply, proj_mkCyl]
  let s : C(Y, P) := ⟨fun y =>
    ⟨(r (mkBase f.toFun y),
      ⟨fun u => proj f.toFun (R (σ u, mkBase f.toFun y)), by fun_prop⟩),
      by simp [hrf]⟩, by
    refine (Continuous.prodMk (by fun_prop) ?_).subtype_mk _
    apply ContinuousMap.continuous_of_continuous_uncurry
    simp only [ContinuousMap.coe_mk]
    fun_prop⟩
  have hs (y : Y) : (s y).val.2 1 = y := by
    change proj f.toFun (R (σ 1, mkBase f.toFun y)) = y
    rw [symm_one, hR0, proj_mkBase]
  have hdelay (a : I) : Continuous (delay a) :=
    continuous_delay.comp (continuous_const.prodMk continuous_id)
  let d : C(P, P) := ⟨fun p =>
    ⟨(p.val.1, ⟨fun u => p.val.2 (delay 1 u), p.val.2.continuous.comp (hdelay _)⟩),
      by simp [delay_start, p.property]⟩, by
    refine (continuous_subtype_val.fst.prodMk ?_).subtype_mk _
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_fst.subtype_val.snd.eval ((hdelay _).comp continuous_snd)⟩
  let b : C(P, P) := ⟨fun p =>
    ⟨(p.val.1, ⟨fun u => proj f.toFun (R (σ u, W (u, p))), by fun_prop⟩),
      by simp [hW0, -incl_apply, hfix]; simp⟩, by
    refine (continuous_subtype_val.fst.prodMk ?_).subtype_mk _
    apply ContinuousMap.continuous_of_continuous_uncurry
    simp only [ContinuousMap.coe_mk]
    fun_prop⟩
  let over := fun g : C(P, P) => ∀ p, (g p).val.2 1 = p.val.2 1
  -- Give the path its initial constant half.
  let H₀ : HomotopyWith (ContinuousMap.id P) d over := {
    toFun z := ⟨(z.2.val.1, ⟨fun u => z.2.val.2 (delay z.1 u),
      z.2.val.2.continuous.comp (hdelay _)⟩), by simp [delay_start, z.2.property]⟩
    continuous_toFun := by
      refine (continuous_snd.subtype_val.fst.prodMk ?_).subtype_mk _
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact continuous_fst.snd.subtype_val.snd.eval
        (continuous_delay.comp (continuous_fst.fst.prodMk continuous_snd))
    map_zero_left p := by
      refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun u => ?_))
      exact congrArg p.val.2 (delay_zero u)
    map_one_left _ := rfl
    prop' a p := congrArg p.val.2 (delay_end a) }
  -- Apply the deformation in the cylinder, leaving both endpoints unchanged.
  let : ContinuousMul I := ⟨(continuous_fst.subtype_val.mul continuous_snd.subtype_val).subtype_mk _⟩
  let H₁ : HomotopyWith d b over := {
    toFun z := ⟨(z.2.val.1, ⟨fun u => proj f.toFun (R (z.1 * σ u, W (u, z.2))),
      by fun_prop⟩), by simp [hW0, -incl_apply, hfix]; simp⟩
    continuous_toFun := by
      refine (continuous_snd.subtype_val.fst.prodMk ?_).subtype_mk _
      apply ContinuousMap.continuous_of_continuous_uncurry
      simp only [ContinuousMap.coe_mk]
      fun_prop
    map_zero_left p := by
      refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun u => ?_))
      change proj f.toFun (R (0 * σ u, W (u, p))) = p.val.2 (delay 1 u)
      rw [zero_mul, hR0, hproj]
    map_one_left p := by
      refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun u => ?_))
      change proj f.toFun (R (1 * σ u, W (u, p))) = proj f.toFun (R (σ u, W (u, p)))
      rw [one_mul]
    prop' a p := by
      change proj f.toFun (R (a * σ 1, W (1, p))) = _
      rw [symm_one, mul_zero, hR0, hW1, proj_mkBase] }
  -- Slide the start all the way to the endpoint. Only that endpoint matters afterwards.
  let H₂ : HomotopyWith b (s.comp (MappingPathSpace.endpoint f.toFun)) over := {
    toFun z := ⟨(r (W z), ⟨fun u => proj f.toFun (R (σ u, W (max z.1 u, z.2))),
      by fun_prop⟩), by simp [hrf]⟩
    continuous_toFun := by
      refine (Continuous.prodMk (by fun_prop) ?_).subtype_mk _
      apply ContinuousMap.continuous_of_continuous_uncurry
      simp only [ContinuousMap.coe_mk]
      fun_prop
    map_zero_left p := by
      refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun u => ?_))
      · exact (congrArg r (hW0 p)).trans (hrx _)
      · change proj f.toFun (R (σ u, W (max 0 u, p))) = proj f.toFun (R (σ u, W (u, p)))
        rw [max_eq_right (show 0 ≤ u from u.2.1)]
    map_one_left p := by
      rw [ContinuousMap.comp_apply, MappingPathSpace.endpoint_apply]
      refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun u => ?_))
      · exact congrArg r (hW1 p)
      · change proj f.toFun (R (σ u, W (max 1 u, p))) =
          proj f.toFun (R (σ u, mkBase f.toFun (p.val.2 1)))
        rw [max_eq_left (show u ≤ 1 from u.2.2), hW1]
    prop' a p := by
      change proj f.toFun (R (σ 1, W (max a 1, p))) = _
      rw [symm_one, max_eq_right (show a ≤ 1 from a.2.2), hR0, hW1, proj_mkBase] }
  let H := (H₀.trans H₁).trans H₂
  refine ⟨⟨s, hs⟩, H.toHomotopy.toContinuousMap, H.map_zero_left, ?_, H.prop'⟩
  intro p q h
  exact (H.map_one_left p).trans ((congrArg s (by simpa using h :
    MappingPathSpace.endpoint f.toFun p = MappingPathSpace.endpoint f.toFun q)).trans
      (H.map_one_left q).symm)

end TopComb.Dold
