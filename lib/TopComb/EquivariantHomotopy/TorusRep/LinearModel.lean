module

public import TopComb.EquivariantHomotopy.TorusRep.JoinMaps
public import TopComb.EquivariantHomotopy.HomotopyRep.HomotopyTypes
public import Mathlib.Analysis.Complex.Isometry

/-!
# The sphere of a sum of characters as a linear sphere

The boundary of the polydisc of characters `χ₁, …, χ_m` is `T`-homeomorphic to the unit sphere of
the orthogonal representation `ℂ_{χ₁} ⊕ ⋯ ⊕ ℂ_{χ_m}`. The fixed set of `L` is a sphere of dimension
`2 |{i | L ≤ ker χ_i}| - 1`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Module
open scoped unitInterval

namespace TopComb.TorusRep

universe u

variable {T : Type u} [CommGroup T] [TopologicalSpace T] {m : ℕ}

/-- The Euclidean space of the sum of `m` complex lines. -/
abbrev CharSpace (m : ℕ) : Type u := PiLp 2 fun _ : ULift.{u} (Fin m) => ℂ

/-- The orthogonal representation `ℂ_{χ₁} ⊕ ⋯ ⊕ ℂ_{χ_m}`. -/
def charRep (χ : Fin m → T →ₜ* Circle) : T →* (CharSpace.{u} m ≃ₗᵢ[ℝ] CharSpace.{u} m) where
  toFun g := LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    (rotation (χ i.down g) : ℂ ≃ₗᵢ[ℝ] ℂ)
  map_one' := by
    refine LinearIsometryEquiv.ext fun v => PiLp.ext fun i => ?_
    change (χ i.down 1 : ℂ) * v i = v i
    rw [map_one, Circle.coe_one, one_mul]
  map_mul' g g' := by
    refine LinearIsometryEquiv.ext fun v => PiLp.ext fun i => ?_
    change (χ i.down (g * g') : ℂ) * v i = χ i.down g * (χ i.down g' * v i)
    rw [map_mul, Circle.coe_mul, mul_assoc]

theorem charRep_apply (χ : Fin m → T →ₜ* Circle) (g : T) (v : CharSpace.{u} m) (i) :
    charRep χ g v i = (χ i.down g : ℂ) * v i := rfl

instance continuous_charRep (χ : Fin m → T →ₜ* Circle) :
    Fact (Continuous fun p : T × CharSpace.{u} m => charRep χ p.1 p.2) := ⟨by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  change Continuous fun p : T × CharSpace.{u} m => (χ i.down p.1 : ℂ) * p.2 i
  exact (continuous_subtype_val.comp ((χ i.down).continuous.comp continuous_fst)).mul
    ((PiLp.continuous_apply 2 _ i).comp continuous_snd)⟩

/-- The dimensions of the fixed sets of the sphere of a sum of characters. -/
theorem hasDimensions_repSphere (χ : Fin m → T →ₜ* Circle) :
    HomotopyRep.HasDimensions (RepSphere (charRep χ)) fun L => 2 * count χ L := by
  classical
  let _ : MulAction T (CharSpace.{u} m) :=
    { smul := fun g v => charRep χ g v
      one_smul := fun v => by change charRep χ 1 v = v; rw [map_one]; rfl
      mul_smul := fun g g' v => by
        change charRep χ (g * g') v = charRep χ g (charRep χ g' v); rw [map_mul]; rfl }
  have h : IsLinearIsometricAction T (CharSpace.{u} m) :=
    ⟨fun g r v => (charRep χ g).map_smul r v, fun g v => (charRep χ g).norm_map v⟩
  have ha (g : T) (u v : CharSpace.{u} m) : g • (u + v) = g • u + g • v :=
    (charRep χ g).map_add u v
  intro L _
  have hd : LinearSphere.dim h ha L = 2 * count χ L := by
    let S := {i : ULift.{u} (Fin m) // L ≤ (χ i.down).toMonoidHom.ker}
    have hv (v : CharSpace.{u} m) : (∀ g ∈ L, g • v = v) ↔
        ∀ i : ULift.{u} (Fin m), ¬ L ≤ (χ i.down).toMonoidHom.ker → v i = 0 := by
      constructor
      · intro hv i hi
        obtain ⟨g, hg, hgi⟩ := IsConcreteLE.not_le_iff_exists.mp hi
        have h1 : (χ i.down g : ℂ) * v i = v i :=
          congrArg (fun v : CharSpace.{u} m => v i) (hv g hg)
        by_contra h0
        exact hgi (Circle.ext (mul_right_cancel₀ h0 (h1.trans (one_mul _).symm)))
      · intro hv g hg
        refine PiLp.ext fun i => ?_
        change (χ i.down g : ℂ) * v i = v i
        by_cases hi : L ≤ (χ i.down).toMonoidHom.ker
        · rw [show χ i.down g = 1 from hi hg, Circle.coe_one, one_mul]
        · rw [hv i hi, mul_zero]
    let E : (fixedSubspace h ha L) ≃ₗ[ℝ] (S → ℂ) :=
      { toFun := fun v i => v.1 i.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun w => ⟨WithLp.toLp 2 fun i =>
            if hi : L ≤ (χ i.down).toMonoidHom.ker then w ⟨i, hi⟩ else 0,
          (mem_fixedSubspace h ha L).mpr ((hv _).mpr fun i hi => dite_eq_right hi)⟩
        left_inv := fun v => Subtype.ext (PiLp.ext fun i => by
          change (if hi : L ≤ (χ i.down).toMonoidHom.ker then v.1 i else 0) = v.1 i
          split_ifs with hi
          · rfl
          · exact ((hv v.1).mp ((mem_fixedSubspace h ha L).mp v.2) i hi).symm)
        right_inv := fun w => funext fun i => dite_eq_left i.2 }
    rw [LinearSphere.dim, E.finrank_eq, Module.finrank_pi_fintype]
    have h1 : Fintype.card S = count χ L := by
      rw [count, ← Finset.card_filter, Fintype.card_subtype]
      refine Finset.card_bij (fun i _ => i.down) (fun i hi => ?_) (fun i _ j _ hij =>
        ULift.down_injective hij) fun i hi => ⟨⟨i⟩, ?_, rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    rw [Finset.sum_const, Complex.finrank_real_complex, Finset.card_univ, h1, smul_eq_mul, mul_comm]
  have h1 := (LinearSphere.spheres h ha L).1
  rw [hd] at h1
  exact h1

/-- The sphere of the maximum norm is `T`-homeomorphic to the unit sphere of the orthogonal
representation. -/
theorem exists_homeomorph_repSphere (χ : Fin m → T →ₜ* Circle) :
    ∃ e : PolySphere χ ≃ₜ RepSphere (charRep χ), ∀ (g : T) w, e (g • w) = g • e w := by
  let v (w : PolySphere χ) : CharSpace.{u} m := WithLp.toLp 2 fun i => vec w.1 i.down
  have hv (w : PolySphere χ) : 0 < ‖v w‖ := by
    refine norm_pos_iff.mpr fun h => ?_
    obtain ⟨i, hi⟩ := w.2
    have h1 : vec w.1 i = 0 := congrArg (fun v : CharSpace.{u} m => v ⟨i⟩) h
    have h2 : ‖vec w.1 i‖ = 1 := hi
    rw [h1, norm_zero] at h2
    exact zero_ne_one h2
  have hvc : Continuous v := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (continuous_apply i.down).comp (continuous_vec.comp continuous_subtype_val))
  let f : PolySphere χ → RepSphere (charRep χ) := fun w => ⟨‖v w‖⁻¹ • v w, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hv w).ne']⟩
  have hf : Continuous f :=
    ((hvc.norm.inv₀ fun w => (hv w).ne').smul hvc).subtype_mk _
  have hi : Function.Injective f := fun w w' h => by
    have h0 : ‖v w‖⁻¹ • v w = ‖v w'‖⁻¹ • v w' := congrArg Subtype.val h
    let c : ℝ := ‖v w‖ * ‖v w'‖⁻¹
    have hc : 0 < c := mul_pos (hv w) (inv_pos.mpr (hv w'))
    have h1 : v w = c • v w' := by
      rw [mul_smul, ← h0, smul_inv_smul₀ (hv w).ne']
    have h2 : vec w.1 = c • vec w'.1 := funext fun i =>
      congrArg (fun v : CharSpace.{u} m => v ⟨i⟩) h1
    have h3 (w : PolySphere χ) : ‖vec w.1‖ = 1 := congrArg Subtype.val (mag_sphere w)
    have h4 := h3 w
    rw [h2, norm_smul, h3, mul_one, Real.norm_of_nonneg hc.le] at h4
    rw [h4, one_smul] at h2
    exact Subtype.ext (vec_injective h2)
  have hs : Function.Surjective f := fun x => by
    let y : Fin m → ℂ := fun i => x.1 ⟨i⟩
    have hy : 0 < ‖y‖ := by
      refine norm_pos_iff.mpr fun h => ?_
      have h1 : x.1 = 0 := PiLp.ext fun i => congrFun h i.down
      have h2 := mem_sphere_zero_iff_norm.mp x.2
      rw [h1, norm_zero] at h2
      exact zero_ne_one h2
    let w : Poly χ := fun i => ⟨‖y‖⁻¹ • y i, by
      rw [norm_smul, norm_inv, norm_norm]
      exact inv_mul_le_one_of_le₀ (norm_le_pi_norm y i) (norm_nonneg _)⟩
    have hw : vec w = ‖y‖⁻¹ • y := rfl
    let w' : PolySphere χ := ⟨w, mag_eq_one_iff.mp (Subtype.ext (by
      change ‖vec w‖ = 1
      rw [hw, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy.ne']))⟩
    have h1 : v w' = ‖y‖⁻¹ • x.1 := rfl
    refine ⟨w', Subtype.ext ?_⟩
    change ‖v w'‖⁻¹ • v w' = x.1
    rw [h1, norm_smul, norm_inv, norm_norm, mem_sphere_zero_iff_norm.mp x.2, mul_one, inv_inv,
      smul_inv_smul₀ hy.ne']
  have : T2Space (RepSphere (charRep χ)) :=
    inferInstanceAs (T2Space (Metric.sphere (0 : CharSpace.{u} m) 1))
  let e : PolySphere χ ≃ₜ RepSphere (charRep χ) :=
    hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hi, hs⟩)
  refine ⟨e, fun g w => Subtype.ext ?_⟩
  have h1 : v (g • w) = charRep χ g (v w) := rfl
  change ‖v (g • w)‖⁻¹ • v (g • w) = charRep χ g (‖v w‖⁻¹ • v w)
  rw [h1, LinearIsometryEquiv.norm_map, map_smul]

/-- The dimensions of the fixed sets of the sphere of the maximum norm. -/
theorem hasDimensions_polySphere (χ : Fin m → T →ₜ* Circle) :
    HomotopyRep.HasDimensions (PolySphere χ) fun L => 2 * count χ L := by
  obtain ⟨e, he⟩ := exists_homeomorph_repSphere χ
  exact (GHomotopyEquivalent.of_homeomorph e he).hasDimensions (hasDimensions_repSphere χ)

end TopComb.TorusRep
