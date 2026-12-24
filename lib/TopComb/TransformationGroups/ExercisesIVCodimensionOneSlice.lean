module

public import TopComb.TransformationGroups.CodimensionOneCompact
public import TopComb.TransformationGroups.CodimensionOneSection
public import TopComb.TransformationGroups.ExercisesIVEvenSpheresFixed
import TopComb.TransformationGroups.FixedPrincipalOrbits

/-!
# Slices at the nonprincipal orbits in codimension one

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Section IV.8
(pp. 205–207). Let a compact Lie group `G` act locally smoothly on `X` with orbits of codimension
one, and let `H` be a principal isotropy group.

* `IsOrbitPath H γ`: the path `γ : [0, 1] → X` meets every orbit exactly once, with `G_{γ(s)} = H`
  for `0 < s < 1`, `H ⊆ G_{γ(s)}` for all `s`, and `G(γ(0))`, `G(γ(1))` not principal.
* `exists_isOrbitPath`: if `X` is compact, `X/G` is connected and some orbit is not principal,
  there is such a path.
* `exists_orthogonal_transitive_of_mem_closure`: let `x` be a point on a nonprincipal orbit which is
  a limit of points with isotropy group `H`. Then `G_x` has an orthogonal representation which is
  transitive on the unit sphere and for which `H` is the isotropy group of a unit vector. In
  particular `G_x/H` is a sphere.
* `nonempty_quotient_homeomorph_unit_sphere`, `eq_add_one_of_transitive`: if a compact group `K`
  is transitive on the unit sphere of `ℝᵐ`, with isotropy group `L` at a unit vector, then `K/L` is
  homeomorphic to this sphere, and `m = dim K/L + 1`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Module
open scoped unitInterval Pointwise

namespace TopComb

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]

/-- **A path which meets every orbit once** (Bredon, *Introduction to Compact Transformation
Groups*, proof of Theorem IV.8.2, p. 206). The path `γ : [0, 1] → X` meets every orbit in exactly
one point, the isotropy group is `H` at the interior points of the path and contains `H` at its end
points, and the orbits of the end points are not principal. -/
structure IsOrbitPath (H : Subgroup G) (γ : C(I, X)) : Prop where
  exists_smul_eq : ∀ x : X, ∃ (g : G) (s : I), g • γ s = x
  eq_of_smul_eq : ∀ (g : G) (s t : I), g • γ s = γ t → s = t
  le_stabilizer : ∀ s, H ≤ stabilizer G (γ s)
  stabilizer_eq : ∀ s, s ≠ 0 → s ≠ 1 → stabilizer G (γ s) = H
  not_isPrincipalOrbit_zero : ¬IsPrincipalOrbit G (γ 0)
  not_isPrincipalOrbit_one : ¬IsPrincipalOrbit G (γ 1)

omit [CompactSpace G] [T2Space X] [ContinuousSMul G X] [TopologicalSpace G] in
/-- The path in the opposite direction. -/
theorem IsOrbitPath.symm {H : Subgroup G} {γ : C(I, X)} (h : IsOrbitPath H γ) :
    IsOrbitPath H (γ.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩) where
  exists_smul_eq x := by
    obtain ⟨g, s, hs⟩ := h.exists_smul_eq x
    exact ⟨g, unitInterval.symm s, by
      change g • γ (unitInterval.symm (unitInterval.symm s)) = x
      rwa [unitInterval.symm_symm]⟩
  eq_of_smul_eq g s t hst := by
    have := h.eq_of_smul_eq g _ _ hst
    exact unitInterval.symm_bijective.injective this
  le_stabilizer s := h.le_stabilizer _
  stabilizer_eq s h0 h1 := h.stabilizer_eq _ (fun h2 => h1 (unitInterval.symm_eq_zero.1 h2))
    fun h2 => h0 (unitInterval.symm_eq_one.1 h2)
  not_isPrincipalOrbit_zero := by
    change ¬IsPrincipalOrbit G (γ (unitInterval.symm 0))
    rw [unitInterval.symm_zero]
    exact h.not_isPrincipalOrbit_one
  not_isPrincipalOrbit_one := by
    change ¬IsPrincipalOrbit G (γ (unitInterval.symm 1))
    rw [unitInterval.symm_one]
    exact h.not_isPrincipalOrbit_zero

omit [CompactSpace G] [T2Space X] in
/-- The translate of the path by a group element. -/
theorem IsOrbitPath.smul {H : Subgroup G} {γ : C(I, X)} (h : IsOrbitPath H γ) (g : G) :
    IsOrbitPath (H.map (MulAut.conj g).toMonoidHom)
      (⟨fun s => g • γ s, continuous_const.smul γ.continuous⟩ : C(I, X)) where
  exists_smul_eq x := by
    obtain ⟨g', s, hs⟩ := h.exists_smul_eq x
    exact ⟨g' * g⁻¹, s, by
      change (g' * g⁻¹) • g • γ s = x
      rw [smul_smul, inv_mul_cancel_right, hs]⟩
  eq_of_smul_eq g' s t hst := h.eq_of_smul_eq (g⁻¹ * (g' * g)) s t (by
    rw [mul_smul, mul_smul, inv_smul_eq_iff]
    exact hst)
  le_stabilizer s := by
    change _ ≤ stabilizer G (g • γ s)
    rw [stabilizer_smul_eq_stabilizer_map_conj]
    exact Subgroup.map_mono (h.le_stabilizer s)
  stabilizer_eq s h0 h1 := by
    change stabilizer G (g • γ s) = _
    rw [stabilizer_smul_eq_stabilizer_map_conj, h.stabilizer_eq s h0 h1]
  not_isPrincipalOrbit_zero := fun h1 =>
    h.not_isPrincipalOrbit_zero ((isPrincipalOrbit_smul_iff g).1 h1)
  not_isPrincipalOrbit_one := fun h1 =>
    h.not_isPrincipalOrbit_one ((isPrincipalOrbit_smul_iff g).1 h1)

omit [CompactSpace G] [T2Space X] [ContinuousSMul G X] [TopologicalSpace G] in
/-- The initial point of the path is a limit of points with isotropy group `H`. -/
theorem IsOrbitPath.mem_closure {H : Subgroup G} {γ : C(I, X)} (h : IsOrbitPath H γ) :
    γ 0 ∈ closure {y : X | stabilizer G y = H} := by
  have h1 : (0 : I) ∈ closure (Ioo (0 : I) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  refine closure_mono ?_ (image_closure_subset_closure_image γ.continuous (mem_image_of_mem γ h1))
  rintro _ ⟨s, ⟨h0, h1⟩, rfl⟩
  exact h.stabilizer_eq s h0.ne' h1.ne

/-- **The orbit path in codimension one** (Bredon, *Introduction to Compact Transformation
Groups*, proof of Theorem IV.8.2, p. 206). Let a compact Lie group `G` act locally smoothly on the
compact space `X` with connected orbit space, principal orbits of codimension one and principal
isotropy group `H`. If some orbit is not principal, there is a path which meets every orbit
once. -/
theorem exists_isOrbitPath (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) [SecondCountableTopology X] [CompactSpace X]
    [ConnectedSpace (orbitRel.Quotient G X)]
    (hD : Dense {q : orbitRel.Quotient G X | IsLocallyEuclideanAt q 1}) {H : Subgroup G}
    (hH : IsPrincipalIsotropy G X H) (hnp : ∃ x : X, ¬IsPrincipalOrbit G x) :
    ∃ γ : C(I, X), IsOrbitPath H γ := by
  obtain ⟨e, he⟩ := (orbitSpace_codimOne_compact_cases hG hX hD).resolve_right
    fun h => let ⟨x, hx⟩ := hnp; hx (h.2 x)
  obtain ⟨sec, hsec, hsecH, hsecI⟩ := exists_section_codimOne_arc hG hX hD hH e he
  have heγ : ∀ s, e (Quotient.mk (orbitRel G X) (sec (e.symm s))) = s := fun s => by
    rw [hsec, e.apply_symm_apply]
  refine ⟨⟨fun s => sec (e.symm s), by fun_prop⟩, fun x => ?_, fun g s t h => ?_,
    fun s => hsecH _, fun s h0 h1 => ?_, ?_, ?_⟩
  · obtain ⟨g, hg⟩ := Quotient.exact (e.injective
      ((heγ (e (Quotient.mk (orbitRel G X) x))).symm : e (Quotient.mk (orbitRel G X) x) = _))
    exact ⟨g, _, hg⟩
  · rw [← heγ s, ← heγ t]
    exact congrArg e (Quotient.sound (show (sec (e.symm s)) ∈ orbit G (sec (e.symm t)) from
      ⟨g⁻¹, inv_smul_eq_iff.2 h.symm⟩))
  · exact hsecI _ (by rw [e.apply_symm_apply]; exact unitInterval.pos_iff_ne_zero.2 h0)
      (by rw [e.apply_symm_apply]; exact unitInterval.lt_one_iff_ne_one.2 h1)
  · exact (he _).2 (Or.inl (congrArg Subtype.val (heγ 0)))
  · exact (he _).2 (Or.inr (congrArg Subtype.val (heγ 1)))

/-- **The representation at a nonprincipal orbit in codimension one** (Bredon, *Introduction to
Compact Transformation Groups*, Section IV.8, pp. 205–206). Let `G(x)` be a nonprincipal orbit and
let `x` be a limit of points with isotropy group `H`, a principal isotropy group. Then there is an
orthogonal representation of `G_x` which is transitive on the unit sphere, and `H` is the isotropy
group of a unit vector. -/
theorem exists_orthogonal_transitive_of_mem_closure
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X)
    [PreconnectedSpace (orbitRel.Quotient G X)]
    (hD : Dense {q : orbitRel.Quotient G X | IsLocallyEuclideanAt q 1}) {H : Subgroup G}
    (hH : IsPrincipalIsotropy G X H) {x : X} (hx : ¬IsPrincipalOrbit G x)
    (hcl : x ∈ closure {y : X | stabilizer G y = H}) :
    ∃ (m : ℕ) (ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ)
      (v : EuclideanSpace ℝ (Fin m)), Continuous ρ ∧ ‖v‖ = 1 ∧
      (∀ k : stabilizer G x, orthogonalOp ρ k v = v ↔ (k : G) ∈ H) ∧
      ∀ w : EuclideanSpace ℝ (Fin m), ‖w‖ = 1 → ∃ k : stabilizer G x, orthogonalOp ρ k v = w := by
  have := hG.isTopologicalGroup
  obtain ⟨S, hS⟩ := hX x
  obtain ⟨m, ρ, e, hρ, he, hx0⟩ := hS.exists_zero
  let _ := orthogonalMulAction ρ
  have := continuousSMul_orthogonalMulAction ρ hρ
  have := compactSpace_stabilizer (G := G) x
  obtain ⟨f, hf, hfs⟩ := hS.1.exists_isOpenEmbedding_orbitSpace e he
  have hDK := dense_isLocallyEuclideanAt_of_isOpenEmbedding hD hf
  have hnt := hx
  rw [isPrincipalOrbit_iff_forall_smul_eq ρ e hG hX hS.1 hρ he] at hnt
  push Not at hnt
  obtain ⟨k₀, v₀, hkv⟩ := hnt
  obtain ⟨htr, h, hh⟩ := exists_homeomorph_euclideanHalfSpace_orthogonal ρ
    (isFiniteDimRealLieGroup_stabilizer hG x) hρ hDK k₀ v₀ hkv
  have hlin := isLinearIsometricAction_orthogonalMulAction ρ
  have hv₀ : v₀ ≠ 0 := fun hv => hkv (by rw [hv, hlin.smul_zero])
  -- the points of the slice other than `x` are principal
  have hprinc : ∀ v : EuclideanSpace ℝ (Fin m), v ≠ 0 → IsPrincipalOrbit G (e.symm v : X) := by
    intro v hv
    rw [← not_not (a := IsPrincipalOrbit G _), ← mk_mem_manifoldBoundary_iff hG hX hD,
      show Quotient.mk (orbitRel G X) (e.symm v : X) = f (Quotient.mk _ v) by
        rw [← hfs, Homeomorph.apply_symm_apply],
      mem_manifoldBoundary_iff_of_isOpenEmbedding hf,
      ← preimage_manifoldBoundary_of_homeomorph h, mem_preimage,
      mem_manifoldBoundary_euclideanHalfSpace, hh]
    exact norm_ne_zero_iff.2 hv
  have hstab := stabilizer_coe_symm e hS.1 he
  have hfix : ∀ (l : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)),
      (l : G) ∈ stabilizer G (e.symm v : X) ↔ orthogonalOp ρ l v = v := fun l v => by
    rw [hstab]
    constructor
    · rintro ⟨l', hl', h1⟩
      obtain rfl : l' = l := Subtype.ext h1
      exact hl'
    · exact fun h1 => ⟨l, h1, rfl⟩
  have hK : ∀ v, stabilizer G (e.symm v : X) ≤ stabilizer G x := fun v =>
    hstab v ▸ Subgroup.map_subtype_le _
  have hunit : ∀ v : EuclideanSpace ℝ (Fin m), v ≠ 0 → ‖‖v‖⁻¹ • v‖ = 1 := fun v hv => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  set u₀ : EuclideanSpace ℝ (Fin m) := ‖v₀‖⁻¹ • v₀
  have hu₀ : ‖u₀‖ = 1 := hunit v₀ hv₀
  have hHc := hH.isClosed
  -- a conjugate in `G_x` of the isotropy group of a unit vector lies in `H`
  obtain ⟨k, hk⟩ : ∃ k : stabilizer G x, ∀ l ∈ stabilizer G (e.symm u₀ : X),
      (k : G) * l * (k : G)⁻¹ ∈ H := by
    by_contra! hcon
    set P : Set G := {g | ∀ l ∈ stabilizer G (e.symm u₀ : X), g * l * g⁻¹ ∈ H}
    have hP : IsClosed P := by
      have : P = ⋂ l ∈ stabilizer G (e.symm u₀ : X), {g | g * l * g⁻¹ ∈ H} := by
        ext g
        simp only [P, mem_ofPred_eq, mem_iInter]
      rw [this]
      exact isClosed_biInter fun l _ => hHc.preimage (by fun_prop)
    have hKc : IsClosed (stabilizer G x : Set G) := isClosed_stabilizer_of_continuousSMul x
    obtain ⟨V, hV, hVK⟩ := compact_open_separated_mul_left hKc.isCompact hP.isOpen_compl
      (fun g hg hgP => by
        obtain ⟨l, hl, hl'⟩ := hcon ⟨g, hg⟩
        exact hl' (hgP l hl))
    set C : Set X := (fun g : G => g • x) '' (interior V * (stabilizer G x : Set G))ᶜ
    have hC : IsClosed C := ((isOpen_interior.mul_right).isClosed_compl.isCompact.image
      (continuous_id.smul continuous_const)).isClosed
    have hxC : x ∉ C := by
      rintro ⟨g, hg, hgx⟩
      exact hg ⟨1, mem_interior_iff_mem_nhds.2 hV, g, hgx, one_mul g⟩
    obtain ⟨r, hr, -, hrS⟩ := hS.1.exists_retraction
    have hsat : IsOpen ((saturation G S : SubMulAction G X) : Set X) :=
      ((isSlice_iff hS.1.mem).1 hS.1).2.1
    have hO : IsOpen (Subtype.val '' {y : saturation G S | (r y : X) ∉ C}) :=
      hsat.isOpenMap_subtype_val _
        (hC.isOpen_compl.preimage (continuous_subtype_val.comp r.continuous))
    have hsub : S ⊆ (saturation G S : Set X) := subset_saturation S
    have hrs : ∀ v, (r ⟨e.symm v, hsub (e.symm v).2⟩ : X) = x := fun v =>
      congrArg Subtype.val ((hrS _).2 (e.symm v).2)
    have hxO : x ∈ Subtype.val '' {y : saturation G S | (r y : X) ∉ C} := by
      refine ⟨⟨x, hsub hS.1.mem⟩, ?_, rfl⟩
      change (r _ : X) ∉ C
      rwa [(hrS ⟨x, hsub hS.1.mem⟩).2 hS.1.mem]
    obtain ⟨_, ⟨y, hyC, rfl⟩, hyH⟩ := mem_closure_iff.1 hcl _ hO hxO
    obtain ⟨g, v, hgv⟩ := exists_eq_smul_coe_symm (G := G) e y.2
    have hyr : (r y : X) = g • x := by
      rw [show y = g • ⟨e.symm v, hsub (e.symm v).2⟩ from Subtype.ext hgv, hr]
      exact congrArg (g • ·) (hrs v)
    have hgmem : g ∈ interior V * (stabilizer G x : Set G) := by
      by_contra hgn
      exact hyC (hyr ▸ ⟨g, hgn, rfl⟩)
    obtain ⟨a, ha, b, hb, hab⟩ := hgmem
    have hyp : IsPrincipalOrbit G (y : X) := by
      change IsPrincipalIsotropy G X _
      rw [show stabilizer G (y : X) = H from hyH]
      exact hH
    have hv : v ≠ 0 := by
      rintro rfl
      rw [hgv, ← hx0, e.symm_apply_apply] at hyp
      exact hx ((isPrincipalOrbit_smul_iff g).1 hyp)
    obtain ⟨k', hk'⟩ := htr u₀ _ hu₀ (hunit v hv)
    refine hVK (mul_mem_mul (interior_subset ha) (mul_mem hb k'.2) : a * (b * k') ∈ _)
      fun l hl => ?_
    have h1 : orthogonalOp ρ (k' * ⟨l, hK _ hl⟩ * k'⁻¹) v = v := by
      have hw : orthogonalOp ρ k'⁻¹ (‖v‖⁻¹ • v) = u₀ := by
        rw [← hk', ← orthogonalOp_mul_apply, inv_mul_cancel, orthogonalOp_one]
        rfl
      have h2 : orthogonalOp ρ (k' * ⟨l, hK _ hl⟩ * k'⁻¹) (‖v‖⁻¹ • v) = ‖v‖⁻¹ • v := by
        rw [orthogonalOp_mul_apply, hw, orthogonalOp_mul_apply, (hfix ⟨l, hK _ hl⟩ u₀).1 hl, hk']
      rw [map_smul] at h2
      exact (smul_right_inj (inv_ne_zero (norm_ne_zero_iff.2 hv))).1 h2
    have h2 := (hfix _ _).2 h1
    have h3 : ((k' : G) * l * (k' : G)⁻¹) • (e.symm v : X) = e.symm v := h2
    rw [← show stabilizer G (y : X) = H from hyH, mem_stabilizer_iff, hgv, ← hab, smul_smul,
      show a * (b * (k' : G)) * l * (a * (b * k'))⁻¹ * (a * b) =
        a * b * (k' * l * (k' : G)⁻¹) by group, mul_smul _ _ (e.symm v : X), h3]
  refine ⟨m, ρ, orthogonalOp ρ k u₀, hρ, ?_, fun l => ?_, fun w hw => ?_⟩
  · rw [← hu₀]
    exact ContinuousLinearMap.norm_map_of_mem_unitary (orthogonalOp_mem_unitary ρ k) u₀
  · have hu₀' : u₀ ≠ 0 := fun h => by
      rw [h, norm_zero] at hu₀
      exact zero_ne_one hu₀
    have hv0 : orthogonalOp ρ k u₀ ≠ 0 := by
      rw [← norm_ne_zero_iff]
      exact ((ContinuousLinearMap.norm_map_of_mem_unitary (orthogonalOp_mem_unitary ρ k) u₀).trans
        hu₀).trans_ne one_ne_zero
    have hle : stabilizer G (e.symm (orthogonalOp ρ k u₀) : X) ≤ H := fun l hl => by
      have h1 := hk ((k : G)⁻¹ * l * k) (by
        rw [mem_stabilizer_iff, mul_smul, ← he, mul_smul, mem_stabilizer_iff.1 hl, he,
          inv_smul_smul])
      convert h1 using 1
      group
    obtain ⟨y, hy⟩ := hH.1
    have heq : stabilizer G (e.symm (orthogonalOp ρ k u₀) : X) = H := by
      have hyp : IsPrincipalOrbit G y := by
        change IsPrincipalIsotropy G X _
        rw [hy]
        exact hH
      rw [← hy]
      exact (isPrincipalOrbit_iff_eq (hprinc _ hv0) (hle.trans hy.ge)).1 hyp
    rw [← hfix, heq]
  · obtain ⟨k', hk'⟩ := htr u₀ w hu₀ hw
    refine ⟨k' * k⁻¹, ?_⟩
    rw [← orthogonalOp_mul_apply, inv_mul_cancel_right, hk']

section Sphere

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] {m : ℕ}
  {ρ : K →* Matrix.orthogonalGroup (Fin m) ℝ} {v : EuclideanSpace ℝ (Fin m)} {L : Subgroup K}

/-- **A sphere as a homogeneous space.** If the compact group `K` is transitive on the unit sphere
of `ℝᵐ` and `L` is the isotropy group of a unit vector, then `K/L` is homeomorphic to the unit
sphere. -/
theorem nonempty_quotient_homeomorph_unit_sphere (hρ : Continuous ρ) (hv : ‖v‖ = 1)
    (hL : ∀ k : K, orthogonalOp ρ k v = v ↔ k ∈ L)
    (htr : ∀ w : EuclideanSpace ℝ (Fin m), ‖w‖ = 1 → ∃ k : K, orthogonalOp ρ k v = w) :
    Nonempty (K ⧸ L ≃ₜ {w : EuclideanSpace ℝ (Fin m) | w ∈ (⊤ : Submodule ℝ _) ∧ ‖w‖ = 1}) := by
  have hiff : ∀ a b : K, orthogonalOp ρ a v = orthogonalOp ρ b v ↔ a⁻¹ * b ∈ L := fun a b => by
    rw [← hL, orthogonalOp_mul_apply]
    constructor
    · intro h
      rw [← h, ← orthogonalOp_mul_apply, inv_mul_cancel, orthogonalOp_one]
      rfl
    · intro h
      conv_lhs => rw [← h]
      rw [← orthogonalOp_mul_apply, mul_inv_cancel, orthogonalOp_one]
      rfl
  let f : K ⧸ L → {w : EuclideanSpace ℝ (Fin m) | w ∈ (⊤ : Submodule ℝ _) ∧ ‖w‖ = 1} :=
    Quotient.lift (fun k => ⟨orthogonalOp ρ k v, trivial,
      (ContinuousLinearMap.norm_map_of_mem_unitary (orthogonalOp_mem_unitary ρ k) v).trans hv⟩)
      fun a b h => Subtype.ext ((hiff a b).2 (QuotientGroup.leftRel_apply.1 h))
  have hf : Continuous f := Continuous.quotient_lift
    (((continuous_orthogonalOp ρ hρ).clm_apply continuous_const).subtype_mk _) _
  refine ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨?_, ?_⟩)⟩
  · intro p q h
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective p
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
    exact QuotientGroup.eq.2 ((hiff a b).1 (congrArg Subtype.val h))
  · rintro ⟨w, -, hw⟩
    obtain ⟨k, hk⟩ := htr w hw
    exact ⟨(k : K ⧸ L), Subtype.ext hk⟩

/-- **The dimension of the representation**: `m = dim K/L + 1`. -/
theorem eq_add_one_of_transitive (hρ : Continuous ρ) (hv : ‖v‖ = 1)
    (hL : ∀ k : K, orthogonalOp ρ k v = v ↔ k ∈ L)
    (htr : ∀ w : EuclideanSpace ℝ (Fin m), ‖w‖ = 1 → ∃ k : K, orthogonalOp ρ k v = w) {d : ℕ}
    (hd : coveringDim (K ⧸ L) = d) : m = d + 1 := by
  obtain ⟨f⟩ := nonempty_quotient_homeomorph_unit_sphere hρ hv hL htr
  have h := finrank_eq_of_homeomorph_sphere hd f
  rwa [finrank_top, finrank_euclideanSpace_fin] at h

end Sphere

end TopComb
