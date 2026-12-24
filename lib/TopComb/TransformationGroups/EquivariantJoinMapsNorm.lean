module

public import TopComb.TransformationGroups.EquivariantJoinMapsBumps

@[expose] public section

/-!
# Extension over a free orbit of even dimensional cells

Let the finite group `G` act freely on the unit sphere `S(n)` of `ℂⁿ`, `n ≥ 1`, through an injective
homomorphism `u : G → S¹`, and let `x` and `y` be fixed points of an action of `G` on `M`.

`TopComb.JoinedOverSphere.joinedOverDisk_of_norm`: let `x` and `y` be joined over `S(n)`. If each
element of `π_{2n}(M, x)` which is invariant under `G` has the form `∏_{g ∈ G} g a`, then `x` and
`y` are joined over the disk `D(n)`. For a cyclic group `G` the condition is
`H^{2n}(G; π_{2n}(M)) = 0`.

The obstruction to an extension over `D(n) × I` is an invariant element of `π_{2n}(M, x)`; it is
represented by the bottom map of an extension which is not required to be constant at the time `0`.
This is a step in the proof of G. E. Bredon, *Introduction to Compact Transformation Groups*,
Theorem VI.10.2 (p. 355), for `G = ℤ_p`.
-/

noncomputable section

open Metric Set Topology unitInterval

namespace TopComb

variable {G M : Type} [Group G] [TopologicalSpace M] [MulAction G M] [ContinuousConstSMul G M]
  {x y : M} {n : ℕ}

theorem coe_smul_disk (c : UnitC) (v : CDisk n) :
    ((c • v : CDisk n) : EuclideanSpace ℂ (Fin n)) = (c : ℂ) • (v : EuclideanSpace ℂ (Fin n)) := rfl

/-- **Extension over a free orbit of even dimensional cells** (G. E. Bredon, *Introduction to
Compact Transformation Groups*, Theorem VI.10.2 (p. 355), one step of the proof for `G = ℤ_p`). -/
theorem JoinedOverSphere.joinedOverDisk_of_norm [Fintype G] {u : G →* UnitC}
    (hu : Function.Injective u) (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y)
    (h : JoinedOverSphere u (fun g z => g • z) (n + 1) x y)
    (hM : ∀ o : HomotopyGroup (Fin (2 * (n + 1))) M x, (∀ g, smulHom _ hx g o = o) →
      ∃ a, o = ∏ g, smulHom _ hx g a) :
    JoinedOverDisk u (fun g z => g • z) (n + 1) x y := by
  obtain ⟨F, hF, h0, h1⟩ := h
  set κ := complexCoord (n + 1)
  obtain ⟨Φ, hΦ, hΦ1⟩ := exists_ball_extension F h1
  have hΦ0 : ∀ z : CDisk (n + 1), ‖(z : EuclideanSpace ℂ (Fin (n + 1)))‖ = 1 → Φ (z, 0) = x :=
    fun z hz => (hΦ z hz 0).trans (h0 _)
  have hΦe : ∀ (g : G) (z : CDisk (n + 1)), ‖(z : EuclideanSpace ℂ (Fin (n + 1)))‖ = 1 → ∀ t,
      Φ (u g • z, t) = g • Φ (z, t) := fun g z hz t => by
    rw [hΦ z hz, hΦ (u g • z) ((norm_smul_disk _ _).trans hz)]
    exact hF g ⟨z, mem_sphere_zero_iff_norm.2 hz⟩ t
  have hb := nullOutside_bottomMap hΦ0
  -- the obstruction is invariant
  have hinv : ∀ g, smulHom _ hx g (κ.cls (bottomMap Φ) hb) = κ.cls (bottomMap Φ) hb := fun g => by
    let Φ' : C(CDisk (n + 1) × I, M) :=
      ⟨fun p => g • Φ (u g⁻¹ • p.1, p.2), (Φ.continuous.comp (by fun_prop)).const_smul g⟩
    have h2 : NullHomotopic x (bottomMap Φ) (bottomMap Φ') := by
      refine nullHomotopic_bottomMap hΦ0 (fun z hz t => ?_) fun z => ?_
      · change _ = g • Φ (u g⁻¹ • z, t)
        rw [hΦe g⁻¹ z hz, smul_inv_smul]
      · change _ = g • Φ (u g⁻¹ • z, 1)
        rw [hΦ1, hΦ1, hy]
    let gb : C(EuclideanSpace ℂ (Fin (n + 1)), M) :=
      ⟨fun v => g • bottomMap Φ v, (bottomMap Φ).continuous.const_smul g⟩
    have hgb : NullOutside x gb := fun v hv => (congrArg (g • ·) (hb v hv)).trans (hx g)
    have h3 : NullHomotopic x gb (bottomMap Φ') := by
      refine hgb.nullHomotopic_rotate (u g⁻¹) fun v => ?_
      change g • Φ (u g⁻¹ • ballRetraction _ v, 0) = g • Φ (ballRetraction _ _, 0)
      congr 3
      refine Subtype.ext ?_
      rw [coe_smul_disk, coe_ballRetraction, coe_ballRetraction, norm_smul,
        mem_sphere_zero_iff_norm.1 (u g⁻¹).2, one_mul, smul_comm]
    refine Eq.trans ?_ (κ.cls_eq_of_nullHomotopic hgb hb (h3.trans h2.symm))
    exact (κ.mapHom_cls ⟨fun z => g • z, continuous_const_smul g⟩ (hx g) hb hgb fun _ => rfl).symm
  obtain ⟨a, ha⟩ := hM _ hinv
  obtain ⟨l, hl, hla, hle, δ, hδ, hlδ⟩ := exists_equivariant_norm u hu hx a
  obtain ⟨K, hK0, hK1, hK⟩ := (κ.cls_eq_iff hl hb).1 (hla.trans ha.symm)
  -- the first piece: the equivariant map on the spheres with radius from `min δ 1` to `1`
  let ρ : I → ℝ := fun t => min δ 1 + t * (1 - min δ 1)
  have hρ : Continuous ρ := by fun_prop
  let Λ : C(CDisk (n + 1) × I, M) :=
    l.comp ⟨fun p => ρ p.2 • (p.1 : EuclideanSpace ℂ _), by fun_prop⟩
  have hΛ : ∀ z t, Λ (z, t) = l (ρ t • (z : EuclideanSpace ℂ (Fin (n + 1)))) := fun _ _ => rfl
  let K' : C(CDisk (n + 1) × I, M) :=
    K.comp ⟨fun p => (p.2, (p.1 : EuclideanSpace ℂ _)), by fun_prop⟩
  have hK' : ∀ z t, K' (z, t) = K (t, (z : EuclideanSpace ℂ (Fin (n + 1)))) := fun _ _ => rfl
  obtain ⟨Θ, hΘ0, hΘ1, hΘ⟩ := exists_concat_slices K' Φ fun z => by
    rw [hK', hK1, bottomMap_coe]
  obtain ⟨Ψ, hΨ0, hΨ1, hΨ⟩ := exists_concat_slices Λ Θ fun z => by
    rw [hΘ0, hK', hK0, hΛ]
    change l ((min δ 1 + ((1 : I) : ℝ) * (1 - min δ 1)) • _) = _
    rw [Icc.coe_one, one_mul, add_sub_cancel, one_smul]
  refine ⟨Ψ, fun g v t => ?_, fun z => ?_, fun z => ?_⟩
  · have hv : ‖(sphereToDisk (n + 1) v : EuclideanSpace ℂ (Fin (n + 1)))‖ = 1 :=
      mem_sphere_zero_iff_norm.1 v.2
    rw [sphereToDisk_smul]
    have hv' := (norm_smul_disk (u g) (sphereToDisk (n + 1) v)).trans hv
    obtain ⟨s, h2 | h2⟩ := hΨ t
    · rw [h2, h2, hΛ, hΛ, coe_smul_disk, smul_comm, hle]
    · rw [h2, h2]
      obtain ⟨r, h3 | h3⟩ := hΘ s
      · rw [h3, h3, hK', hK', hK _ _ hv.ge, hK _ _ hv'.ge]
        exact (hx g).symm
      · rw [h3, h3, hΦe g _ hv]
  · rw [hΨ0, hΛ]
    refine hlδ _ ?_
    change ‖(min δ 1 + ((0 : I) : ℝ) * (1 - min δ 1)) • (z : EuclideanSpace ℂ (Fin (n + 1)))‖ ≤ δ
    rw [Icc.coe_zero, zero_mul, add_zero, norm_smul, Real.norm_eq_abs,
      abs_of_pos (lt_min hδ one_pos)]
    exact (mul_le_of_le_one_right (lt_min hδ one_pos).le (mem_closedBall_zero_iff.1 z.2)).trans
      (min_le_left _ _)
  · rw [hΨ1, hΘ1, hΦ1]

end TopComb
