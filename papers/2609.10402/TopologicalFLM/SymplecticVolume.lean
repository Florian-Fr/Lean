module

public import TopologicalFLM.Symplectic
public import TopologicalFLM.Aspherical
public import TauCeti.Geometry.Symplectic.Manifold.Volume
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing

/-! The symplectic orientation makes the normalized top wedge power positive.
Stokes' theorem then detects the top power in ordinary de Rham cohomology. -/

public section
noncomputable section
namespace TopologicalFLM.Geometry

open TauCeti
open scoped ContDiff Manifold

variable {m : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [Nonempty X] [ChartedSpace (Eu m) X] [IsManifold 𝓘(ℝ, Eu m) ∞ X]
  {σ : SmoothTwoForm 𝓘(ℝ, Eu m) X}

theorem symplectic_model_finrank (m : ℕ) : Module.finrank ℝ (Eu m) = 2 * m := by simp [Eu]

omit [T2Space X] in
/-- The symplectic volume of a nonempty closed manifold is positive in positive dimension. -/
theorem symplectic_volume_pos (hm : 0 < m) (h : σ.IsNondegenerate) :
    0 < integralTopForm (h.volumeOrientation (symplectic_model_finrank m)) (σ.volumeForm m).1 := by
  have : NeZero (2 * m) := ⟨by omega⟩
  let o := h.volumeOrientation (symplectic_model_finrank m)
  apply integralTopForm_pos o ((σ.volumeForm m).isSmoothForm.of_le (by simp)) ((isClosed_tsupport _).isCompact)
  · intro x b hb
    exact ((h.orientation_eq_orientationAt_volumeOrientation_iff (symplectic_model_finrank m) b).1 hb).le
  · let x := Classical.arbitrary X
    let b : Module.Basis (Fin (2*m)) ℝ (TangentSpace 𝓘(ℝ, Eu m) x) := PiLp.basisFun 2 ℝ (Fin (2*m))
    let c := b.adjustToOrientation (o.orientationAt x)
    have hc : c.orientation = o.orientationAt x := b.orientation_adjustToOrientation _
    exact ⟨x, c, hc, (h.orientation_eq_orientationAt_volumeOrientation_iff (symplectic_model_finrank m) c).1 hc⟩

omit [T2Space X] [Nonempty X] in
private theorem exact_compact_eq (n : ℕ) :
    exactCompactlySupportedForms 𝓘(ℝ, Eu m) X n = exactForms 𝓘(ℝ, Eu m) X n := by
  cases n with
  | zero => rw [exactCompactlySupportedForms_zero, exactForms_zero]
  | succ n => rw [exactCompactlySupportedForms_succ, compactlySupportedForms_eq_top,
      Submodule.map_top, exactForms_succ]

/-- The top exterior power of a nondegenerate two-form on a closed manifold is not exact. -/
theorem symplectic_top_wedge_not_exact (hm : 0 < m) (h : σ.IsNondegenerate) :
    SmoothForm.wedgePow σ m ∉ exactForms 𝓘(ℝ, Eu m) X (2*m) := by
  intro he
  have hv : σ.volumeForm m ∈ exactCompactlySupportedForms 𝓘(ℝ, Eu m) X (2*m) := by
    have hform : σ.volumeForm m = ((m.factorial : ℝ)⁻¹) • SmoothForm.wedgePow σ m := by
      apply Subtype.ext
      funext x
      rw [SmoothTwoForm.volumeForm_apply, Submodule.coe_smul, Pi.smul_apply, SmoothForm.wedgePow_apply]
    rw [exact_compact_eq, hform]
    exact (exactForms _ _ _).smul_mem _ he
  exact (symplectic_volume_pos hm h).ne' (integralTopForm_eq_zero_of_mem_exactCompactlySupportedForms _ hv)

/-- The class represented by the top wedge power is nonzero in real de Rham cohomology. -/
theorem symplectic_top_deRham_ne_zero (hm : 0 < m) (h : σ.IsNondegenerate) :
    deRhamCohomology.mk 𝓘(ℝ, Eu m) (2*m)
      ⟨SmoothForm.wedgePow σ m, mem_closedForms_of_finrank_le _ (symplectic_model_finrank m).le _⟩ ≠ 0 :=
  fun hz => symplectic_top_wedge_not_exact hm h ((deRhamCohomology.mk_eq_zero_iff _ _ _).1 hz)

/-- A degree-preserving de Rham comparison that respects products and detects the top degree. -/
structure DeRhamCupComparison (m : ℕ) (X : Type) [TopologicalSpace X]
    [ChartedSpace (Eu m) X] [IsManifold 𝓘(ℝ, Eu m) ∞ X] where
  map (k : ℕ) : deRhamCohomology 𝓘(ℝ, Eu m) X k →+ Class X ℝ k
  wedge {k l : ℕ} (a : deRhamCohomology 𝓘(ℝ, Eu m) X k) (b : deRhamCohomology 𝓘(ℝ, Eu m) X l) :
    map (k+l) (deRhamCohomology.wedge _ X k l a b) =
      Postnikov.cup (Postnikov.multiplication ℝ) rfl (map k a) (map l b)
  top_injective : Function.Injective (map (2*m))

omit [T2Space X] [CompactSpace X] [Nonempty X] in
private theorem twoForm_wedgePow_one (s : SmoothTwoForm 𝓘(ℝ, Eu m) X) : SmoothForm.wedgePow s 1 = s := by
  have hzero : (SmoothForm.wedgePow s 0).1 = RoughForm.ofFunction 𝓘(ℝ, Eu m) (fun _ => (1 : ℝ)) := by
    funext x
    ext v
    rw [SmoothForm.wedgePow_apply, ContinuousAlternatingMap.wedgePow_zero_apply, RoughForm.ofFunction_apply]
  apply Subtype.ext
  funext x
  ext v
  rw [SmoothForm.wedgePow_succ, SmoothForm.coe_wedge, hzero, RoughForm.ofFunction_wedge_apply, one_mul]
  rfl

private def closedTwoForm (h : σ.IsClosed) : closedForms 𝓘(ℝ, Eu m) X 2 :=
  ⟨σ, (mem_closedForms _ _).2 ((SmoothForm.isClosed_def _).1 h)⟩

private def positiveWedge (s : closedForms 𝓘(ℝ, Eu m) X 2) :
    (l : ℕ) → closedForms 𝓘(ℝ, Eu m) X (2*(l+1))
  | 0 => s
  | l+1 => ⟨SmoothForm.wedge (positiveWedge s l).val s.val,
      SmoothForm.wedge_mem_closedForms (positiveWedge s l).property s.property⟩

omit [T2Space X] [CompactSpace X] [Nonempty X] in
private theorem positiveWedge_val (s : closedForms 𝓘(ℝ, Eu m) X 2) (l : ℕ) :
    (positiveWedge s l).val = SmoothForm.wedgePow s.val (l+1) := by
  induction l with
  | zero => exact (twoForm_wedgePow_one s.val).symm
  | succ l ih => rw [SmoothForm.wedgePow_succ, ← ih]; rfl

omit [T2Space X] [CompactSpace X] [Nonempty X] in
private theorem comparison_positiveWedge (D : DeRhamCupComparison m X)
    (s : closedForms 𝓘(ℝ, Eu m) X 2) (l : ℕ) :
    D.map _ (deRhamCohomology.mk _ _ (positiveWedge s l)) =
      posPower (D.map 2 (deRhamCohomology.mk _ 2 s)) l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [posPower, ← ih, ← D.wedge, deRhamCohomology.wedge_mk]
    rfl

/-- The symplectic class supplies the singular cup power as soon as a multiplicative
de Rham comparison detects top degree. -/
theorem symplectic_singular_powers (D : DeRhamCupComparison m X) (h : σ.IsSymplectic) :
    HasPower X ℝ 2 m := by
  rintro l rfl
  let s := closedTwoForm h.isClosed
  refine ⟨D.map 2 (deRhamCohomology.mk _ 2 s), fun hz => ?_⟩
  rw [← comparison_positiveWedge D s l] at hz
  have hd := D.top_injective (hz.trans (D.map _).map_zero.symm)
  have he := (deRhamCohomology.mk_eq_zero_iff _ _ _).1 hd
  rw [positiveWedge_val] at he
  exact symplectic_top_wedge_not_exact (Nat.succ_pos _) h.isNondegenerate he

/-- The vertex bound for a closed symplectic manifold, with the comparison to singular
cohomology as its only cohomological hypothesis. -/
theorem symplectic_vertices_of_deRham_comparison {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (D : DeRhamCupComparison m X) (h : σ.IsSymplectic) (e : ContinuousMap.HomotopyEquiv K.Realization X) :
    Postnikov.Estimates 2 (2*m) (Fintype.card V) :=
  cohomologically_symplectic K m e (symplectic_singular_powers D h)

/-- In real dimension two the mod-two top class suffices for the symplectic vertex bound
on every nonempty closed surface. -/
theorem closed_surface_vertices {S V : Type} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [Nonempty S] [ChartedSpace (Eu 1) S] [Fintype V] (K : AbstractSimplicialComplex V)
    (e : ContinuousMap.HomotopyEquiv K.Realization S) : Postnikov.Estimates 2 2 (Fintype.card V) := by
  let M := Postnikov.hom S 2
  obtain ⟨x,hx⟩ : ∃ x : Postnikov.H S M 2, x ≠ 0 := by
    exact (congrArg (fun d => ∃ x : Postnikov.H S (Postnikov.hom S d) d, x ≠ 0)
      (show Module.finrank ℝ (Eu 1) = 2 from symplectic_model_finrank 1)).mp (Postnikov.top_class S (Eu 1))
  have hp := Postnikov.pull_ne e hx
  have hn := Postnikov.nodes K (by decide : 0 < 2) hp
  obtain ⟨Z,j,_,_,hj⟩ := Postnikov.cohomology_surj K (r := 2) hn
  obtain ⟨y,hy⟩ := hj (ZMod 2) _ M 2 le_rfl (Postnikov.pull e.toFun M 2 x)
  apply Postnikov.estimates hn (le_of_not_gt (fun hd => ?_))
  have : Subsingleton (Postnikov.H Z.set M 2) := ModuleCat.subsingleton_of_isZero
    (TauCeti.isZero_singularCohomology_of_isEmpty_cell_gt Z.set _ M Z.dim hd)
  exact hp (hy.symm.trans ((congrArg (Postnikov.pull j M 2) (Subsingleton.elim y 0)).trans (map_zero _)))

end TopologicalFLM.Geometry
