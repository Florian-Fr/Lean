module

public import TopComb.TransformationGroups.SigmaHomology.ManifoldHomology
public import TopComb.TransformationGroups.ComplementaryDimensionSectionUniqueness
public import TopComb.TransformationGroups.CodimensionOneCompact
public import TopComb.TransformationGroups.KnotManifoldPunctured
public import TopComb.TransformationGroups.KnotManifoldSpheres

/-!
# Actions with two fixed points and principal orbits of codimension one

Theorem V.2.1 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 230, for `n - d - 1 = 0`. Let a compact Lie group `G` act locally smoothly on a compact
`(d + 1)`-manifold `M` that is a cohomology `(d + 1)`-sphere, with principal orbits of dimension `d`
and an isolated fixed point. Then `M` is the unit sphere of `ℝᵈ⁺¹ × ℝ` with an orthogonal action of
`G` on `ℝᵈ⁺¹`, transitive on `Sᵈ`, and the trivial action on `ℝ`.

* `TopComb.exists_suspension_homeomorph`: the equivariant homeomorphism.
* `TopComb.exists_homeomorph_of_isolated`: `M` is determined by `H`.
* `TopComb.SuspensionSphere.simplyConnectedSpace_iff`: this sphere is simply connected if and only
  if `d ≥ 1`; for `d = 0` it is a circle.
* `TopComb.exists_fixedPoints_eq_pair`: there are exactly two fixed points, the other orbits are
  principal, and `M/G` is an arc with the fixed points as its ends.
-/

@[expose] public section

noncomputable section

open Set Function Topology MulAction Module TauCeti TopComb.Cech Metric unitInterval WithLp

namespace TopComb

universe u

/-- The unit sphere `Sᵈ⁺¹` of `ℝᵈ⁺¹ × ℝ`. -/
abbrev SuspensionSphere (d : ℕ) : Type :=
  sphere (0 : WithLp 2 (EuclideanSpace ℝ (Fin (d + 1)) × ℝ)) 1

namespace SuspensionSphere

variable {d : ℕ}

theorem mem_iff (w : WithLp 2 (EuclideanSpace ℝ (Fin (d + 1)) × ℝ)) :
    w ∈ sphere (0 : WithLp 2 (EuclideanSpace ℝ (Fin (d + 1)) × ℝ)) 1 ↔
      ‖w.fst‖ ^ 2 + w.snd ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero,
    WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]

/-- The point `(sin(πt) u, cos(πt))` over the unit vector `u`. -/
def meridian (u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) (t : I) : SuspensionSphere d :=
  ⟨toLp 2 (Real.sin (Real.pi * t) • u.1, Real.cos (Real.pi * t)), (mem_iff _).2 (by
    rw [toLp_fst, toLp_snd, norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one, Real.norm_eq_abs,
      sq_abs, Real.sin_sq_add_cos_sq])⟩

variable (d) in
/-- The map `(u, t) ↦ (sin(πt) u, cos(πt))`. -/
def meridianMap : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 × I, SuspensionSphere d) where
  toFun p := meridian p.1 p.2
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (WithLp.prod_continuous_toLp 2 _ _).comp (by fun_prop)

theorem meridian_inj_snd {u u' : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1} {t t' : I}
    (h : meridian u t = meridian u' t') : t = t' := by
  have h₁ : Real.cos (Real.pi * t) = Real.cos (Real.pi * t') :=
    congrArg (fun w : SuspensionSphere d => w.1.snd) h
  have h₂ (s : I) : Real.pi * s ∈ Icc 0 Real.pi :=
    ⟨mul_nonneg Real.pi_pos.le s.2.1, mul_le_of_le_one_right Real.pi_pos.le s.2.2⟩
  exact Subtype.ext (mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos (h₂ t) (h₂ t') h₁))

theorem sin_pos {t : I} (h₀ : t ≠ 0) (h₁ : t ≠ 1) : 0 < Real.sin (Real.pi * t) := by
  have h₀' : (0 : ℝ) < t := unitInterval.pos_iff_ne_zero.2 h₀
  have h₁' : (t : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 h₁
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

theorem meridian_inj_fst {u u' : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1} {t : I}
    (h₀ : t ≠ 0) (h₁ : t ≠ 1) (h : meridian u t = meridian u' t) : u = u' :=
  Subtype.ext (smul_right_injective _ (sin_pos h₀ h₁).ne'
    (congrArg (fun w : SuspensionSphere d => w.1.fst) h))

theorem meridian_zero (u u' : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    meridian u 0 = meridian u' 0 := by
  refine Subtype.ext ?_
  simp [meridian]

theorem meridian_one (u u' : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    meridian u 1 = meridian u' 1 := by
  refine Subtype.ext ?_
  simp [meridian]

theorem exists_meridian_eq (w : SuspensionSphere d) : ∃ u t, meridian u t = w := by
  have hw := (mem_iff _).1 w.2
  have h₁ : w.1.snd ∈ Icc (-1 : ℝ) 1 := abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by
    nlinarith [sq_nonneg ‖w.1.fst‖]))
  have hc := Real.cos_arccos h₁.1 h₁.2
  let t : I := ⟨Real.arccos w.1.snd / Real.pi, div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
    div_le_one_of_le₀ (Real.arccos_le_pi _) Real.pi_pos.le⟩
  have ht : Real.pi * t = Real.arccos w.1.snd := mul_div_cancel₀ _ Real.pi_ne_zero
  have hs : Real.sin (Real.pi * t) = ‖w.1.fst‖ := by
    rw [ht, Real.sin_arccos, ← Real.sqrt_sq (norm_nonneg _)]
    congr 1
    linarith
  obtain ⟨u, hu⟩ : ∃ u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      ‖w.1.fst‖ • u.1 = w.1.fst := by
    by_cases h : w.1.fst = 0
    · exact ⟨⟨EuclideanSpace.single 0 1, by simp⟩, by rw [h, norm_zero, zero_smul]⟩
    · exact ⟨⟨‖w.1.fst‖⁻¹ • w.1.fst, by simp [norm_smul, h]⟩,
        smul_inv_smul₀ (norm_ne_zero_iff.2 h) _⟩
  refine ⟨u, t, Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))⟩
  · exact (congrArg (· • u.1) hs).trans hu
  · exact (congrArg Real.cos ht).trans hc

theorem finrank_eq :
    finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin (d + 1)) × ℝ)) = d + 1 + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, finrank_prod, finrank_euclideanSpace_fin, finrank_self]

/-- The complement of a point of `Sᵈ⁺¹` is an open cell. -/
theorem isOpenCell_compl_singleton (y : SuspensionSphere d) :
    IsOpenCell (d + 1) ({y}ᶜ : Set (SuspensionSphere d)) := by
  have : Fact (finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin (d + 1)) × ℝ)) = d + 1 + 1) :=
    ⟨finrank_eq⟩
  refine ⟨isOpen_compl_singleton, ⟨?_⟩⟩
  exact ((Homeomorph.setCongr (stereographic'_source y).symm).trans
    (stereographic' (d + 1) y).toHomeomorphSourceTarget).trans
      ((Homeomorph.setCongr (stereographic'_target y)).trans (Homeomorph.Set.univ _))

/-- `Sᵈ⁺¹` is simply connected if and only if `d ≥ 1`. -/
theorem simplyConnectedSpace_iff : SimplyConnectedSpace (SuspensionSphere d) ↔ 1 ≤ d := by
  constructor
  · intro h
    by_contra hd
    have hr : finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin (d + 1)) × ℝ)) = 2 := by
      rw [finrank_eq]
      omega
    let c : SuspensionSphere d ≃ₜ Circle :=
      (((stdOrthonormalBasis ℝ _).reindex (finCongr hr)).repr.trans
        Complex.orthonormalBasisOneI.repr.symm).unitSphereIsometryEquiv.toHomeomorph
    have := c.symm.toHomotopyEquiv.simplyConnectedSpace
    exact not_subsingleton (Multiplicative ℤ)
      (Circle.fundamentalGroupMulEquiv 1).symm.toEquiv.subsingleton
  · intro hd
    refine simplyConnectedSpace_sphere ?_ 0 zero_le_one
    rw [← finrank_eq_rank, finrank_eq]
    exact_mod_cast (by omega : 2 < d + 1 + 1)

end SuspensionSphere

/-! ### The map onto the sphere -/

section Suspension

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {M : Type u}
  [TopologicalSpace M] [T2Space M] [MulAction G M] [ContinuousSMul G M] {H : Subgroup G} {d : ℕ}
  (e : orbitRel.Quotient G M ≃ₜ I) (γ : C(I, M))
  (hγ : ∀ s, Quotient.mk (orbitRel G M) (γ s) = e.symm s)
  (hH : ∀ s, s ≠ 0 → s ≠ 1 → stabilizer G (γ s) = H) (h₀ : γ 0 ∈ fixedPoints G M)
  (φ : G ⧸ H ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)

/-- The map `(g, s) ↦ g γ(s)`. -/
def sweepProd : C(G × I, M) := ⟨fun p => p.1 • γ p.2, by fun_prop⟩

include hγ in
omit [CompactSpace G] [T2Space M] in
theorem surjective_sweepProd : Surjective (sweepProd (G := G) γ) := fun x => by
  have h : Quotient.mk (orbitRel G M) (γ (e (Quotient.mk _ x))) = Quotient.mk _ x := by
    rw [hγ, e.symm_apply_apply]
  obtain ⟨g, hg⟩ := Quotient.exact h.symm
  exact ⟨(g, _), hg⟩

include hγ in
theorem isQuotientMap_sweepProd : IsQuotientMap (sweepProd (G := G) γ) :=
  (sweepProd γ).continuous.isClosedMap.isQuotientMap (sweepProd γ).continuous
    (surjective_sweepProd e γ hγ)

include hγ in
omit [TopologicalSpace G] [CompactSpace G] [T2Space M] [ContinuousSMul G M] in
theorem eq_of_smul_section_eq {g g' : G} {s s' : I} (h : g • γ s = g' • γ s') : s = s' := by
  refine e.symm.injective ?_
  rw [← hγ, ← hγ]
  refine Quotient.sound ⟨g⁻¹ * g', ?_⟩
  change (g⁻¹ * g') • γ s' = γ s
  rw [mul_smul, ← h, inv_smul_smul]

include hH in
omit [TopologicalSpace G] [CompactSpace G] [T2Space M] [ContinuousSMul G M] in
theorem smul_section_eq_iff {g g' : G} {s : I} (h₀ : s ≠ 0) (h₁ : s ≠ 1) :
    g • γ s = g' • γ s ↔ (g : G ⧸ H) = g' := by
  rw [QuotientGroup.eq, ← hH s h₀ h₁, mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, eq_comm]

/-- The map `(g, s) ↦ (sin(πs) φ(gH), cos(πs))`. -/
def suspensionProd : C(G × I, SuspensionSphere d) :=
  (SuspensionSphere.meridianMap d).comp
    (((φ : C(G ⧸ H, _)).comp ⟨((↑) : G → G ⧸ H), continuous_quot_mk⟩).prodMap (.id I))

omit [CompactSpace G] in
theorem suspensionProd_apply (g : G) (s : I) :
    suspensionProd φ (g, s) = SuspensionSphere.meridian (φ g) s :=
  rfl

include hγ hH in
omit [CompactSpace G] [T2Space M] [ContinuousSMul G M] in
theorem suspensionProd_eq {g g' : G} {s s' : I} (h : g • γ s = g' • γ s') :
    suspensionProd φ (g, s) = suspensionProd φ (g', s') := by
  obtain rfl := eq_of_smul_section_eq e γ hγ h
  rw [suspensionProd_apply, suspensionProd_apply]
  by_cases hs₀ : s = 0
  · subst hs₀
    exact SuspensionSphere.meridian_zero _ _
  by_cases hs₁ : s = 1
  · subst hs₁
    exact SuspensionSphere.meridian_one _ _
  · rw [(smul_section_eq_iff γ hH hs₀ hs₁).1 h]

include hγ hH h₀ in
/-- **The map onto the suspension**: let `M/G` be an arc with a cross section `γ` that has isotropy
group `H` over the interior of the arc and begins in a fixed point, and let `φ : G/H ≅ Sᵈ`. The map
`g γ(s) ↦ (sin(πs) φ(gH), cos(πs))` of `M` onto `Sᵈ⁺¹` is injective off the orbit of `γ(1)`. -/
theorem exists_suspension_map : ∃ F : C(M, SuspensionSphere d),
    (∀ (g : G) s, F (g • γ s) = SuspensionSphere.meridian (φ g) s) ∧ Surjective F ∧
      ∀ x y, F x = F y → x = y ∨ x ∈ orbit G (γ 1) ∧ y ∈ orbit G (γ 1) := by
  have hP := isQuotientMap_sweepProd e γ hγ
  have hfac (p q : G × I) (h : sweepProd γ p = sweepProd γ q) :
      suspensionProd φ p = suspensionProd φ q := suspensionProd_eq e γ hγ hH φ h
  obtain ⟨F, hF⟩ : ∃ F : C(M, SuspensionSphere d), ∀ (g : G) s,
      F (g • γ s) = SuspensionSphere.meridian (φ g) s :=
    ⟨hP.lift (suspensionProd φ) hfac, fun g s =>
      ContinuousMap.congr_fun (hP.lift_comp (suspensionProd φ) hfac) (g, s)⟩
  refine ⟨F, hF, fun w => ?_, fun x y h => ?_⟩
  · obtain ⟨u, t, rfl⟩ := SuspensionSphere.exists_meridian_eq w
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (φ.symm u)
    refine ⟨g • γ t, ?_⟩
    rw [hF, hg, φ.apply_symm_apply]
  · obtain ⟨⟨g, s⟩, rfl⟩ := surjective_sweepProd e γ hγ x
    obtain ⟨⟨g', s'⟩, rfl⟩ := surjective_sweepProd e γ hγ y
    change F (g • γ s) = F (g' • γ s') at h
    change g • γ s = g' • γ s' ∨ _
    rw [hF, hF] at h
    obtain rfl := SuspensionSphere.meridian_inj_snd h
    by_cases hs₀ : s = 0
    · subst hs₀
      exact .inl ((h₀ g).trans (h₀ g').symm)
    by_cases hs₁ : s = 1
    · subst hs₁
      exact .inr ⟨⟨g, rfl⟩, ⟨g', rfl⟩⟩
    · exact .inl ((smul_section_eq_iff γ hH hs₀ hs₁).2
        (φ.injective (SuspensionSphere.meridian_inj_fst hs₀ hs₁ h)))

include hγ hH h₀ φ in
/-- The complement of the orbit of `γ(1)` is an open cell. -/
theorem isOpenCell_compl_orbit [CompactSpace M] : IsOpenCell (d + 1) (orbit G (γ 1))ᶜ := by
  obtain ⟨F, hF, hFs, hFi⟩ := exists_suspension_map e γ hγ hH h₀ φ
  let y := SuspensionSphere.meridian (φ (1 : G)) 1
  have hFy (g : G) : F (g • γ 1) = y := (hF g 1).trans (SuspensionSphere.meridian_one _ _)
  have hpre : (orbit G (γ 1))ᶜ = F ⁻¹' {y}ᶜ := by
    ext x
    rw [preimage_compl]
    refine not_congr ⟨?_, fun h => ?_⟩
    · rintro ⟨g, rfl⟩
      exact hFy g
    · rcases hFi x (γ 1) (h.trans (one_smul G (γ 1) ▸ hFy 1).symm) with rfl | h
      · exact mem_orbit_self _
      · exact h.1
  obtain ⟨hy, ⟨c⟩⟩ := SuspensionSphere.isOpenCell_compl_singleton y
  rw [hpre]
  refine ⟨hy.preimage F.continuous, ⟨?_⟩⟩
  let F' := ({y}ᶜ : Set (SuspensionSphere d)).restrictPreimage F
  have hinj : Injective F' := fun a b h => by
    rcases hFi a b (congrArg Subtype.val h) with h | h
    · exact Subtype.ext h
    · obtain ⟨g, hg⟩ := h.1
      exact absurd ((congrArg F hg).symm.trans (hFy g)) a.2
  have hcl : IsClosedMap F' := F.continuous.isClosedMap.restrictPreimage _
  exact ((Equiv.ofBijective F' ⟨hinj, hFs.restrictPreimage _⟩).toHomeomorphOfContinuousClosed
    F.continuous.restrictPreimage hcl).trans c

include hγ hH h₀ in
/-- **The suspension**: if the cross section also ends in a fixed point, then `M ≅ Sᵈ⁺¹` through
`g γ(s) ↦ (sin(πs) φ(gH), cos(πs))`. -/
theorem exists_homeomorph_of_arc [CompactSpace M] (h₁ : γ 1 ∈ fixedPoints G M) :
    ∃ F : M ≃ₜ SuspensionSphere d, ∀ (g : G) s,
      F (g • γ s) = SuspensionSphere.meridian (φ g) s := by
  obtain ⟨F, hF, hFs, hFi⟩ := exists_suspension_map e γ hγ hH h₀ φ
  have hFinj : Injective F := fun x y h => by
    rcases hFi x y h with h | ⟨⟨g, hg⟩, ⟨g', hg'⟩⟩
    · exact h
    · exact (hg.symm.trans (h₁ g)).trans ((h₁ g').symm.trans hg')
  exact ⟨F.continuous.homeoOfEquivCompactToT2 (f := .ofBijective F ⟨hFinj, hFs⟩), hF⟩

end Suspension

/-! ### The second fixed point -/

/-- **A compact manifold with the mod 2 cohomology of a point is a point.** -/
theorem subsingleton_of_isAcyclicPair {Y : Type u} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {b : ℕ} (hY : Cech.IsLocallyEuclidean b Y) (y : Y)
    (h : IsAcyclicPair (Smith.fieldCoeff.{0, u} (ZMod 2)) Y {y}) : Subsingleton Y := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := hY.secondCountableTopology_of_compactSpace
  have := preconnectedSpace_of_subsingleton_pointed 2 y (h 0)
  have : Nonempty Y := ⟨y⟩
  obtain ⟨f⟩ := (isOrientable_zmod_two hY).nonempty_linearEquiv_of_compactSpace hY
  have hb : b = 0 := by
    by_contra hb
    have := h b
    have h₁ : Subsingleton (cohomology PUnit.{1} Y ∅ (Smith.fieldCoeff.{0, u} (ZMod 2)) b) :=
      (pointedCohomologyEquiv (Smith.fieldCoeff.{0, u} (ZMod 2)) y hb).symm.toEquiv.subsingleton
    have h₂ : Subsingleton (ZMod 2) := f.symm.toEquiv.subsingleton
    exact zero_ne_one (Subsingleton.elim (0 : ZMod 2) 1)
  subst hb
  have hd (z : Y) : IsOpen ({z} : Set Y) := by
    obtain ⟨U, ⟨hU, ⟨c⟩⟩, hz⟩ := hY z
    have : Subsingleton U := c.toEquiv.subsingleton
    rwa [← subset_antisymm (fun w hw => congrArg Subtype.val (Subsingleton.elim (⟨w, hw⟩ : U)
      ⟨z, hz⟩)) (singleton_subset_iff.2 hz)]
  have huniv : ({y} : Set Y) = univ :=
    IsClopen.eq_univ (s := {y}) ⟨isClosed_singleton, hd y⟩ ⟨y, rfl⟩
  exact ⟨fun z w => (show z ∈ ({y} : Set Y) from huniv ▸ mem_univ z).trans
    (show w ∈ ({y} : Set Y) from huniv ▸ mem_univ w).symm⟩

section Main

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {M : Type u}
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M] [MulAction G M]
  [ContinuousSMul G M] {d : ℕ}

/-- **An orbit whose complement is an open cell is a fixed point**, for the action of a compact Lie
group on a closed manifold that is a mod 2 cohomology sphere. -/
theorem mem_fixedPoints_of_isOpenCell_compl (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {n : ℕ} (hn : n ≠ 0) (hM : Cech.IsLocallyEuclidean n M)
    (hS : HasSphereCohomology (Smith.fieldCoeff.{0, u} (ZMod 2)) M n) [PreconnectedSpace M] {x : M}
    (hx : IsOpenCell n (orbit G x)ᶜ) : x ∈ fixedPoints G M := by
  have := hG.isTopologicalGroup
  have : IsNoetherian (ZMod 2) (Smith.fieldCoeff.{0, u} (ZMod 2)) :=
    inferInstanceAs (IsNoetherian (ZMod 2) (ULift.{u} (ZMod 2)))
  have h := isAcyclicPair_compl_cell hM hn hS.1 hS.2.some hx (y := x)
    fun h => h (mem_orbit_self x)
  rw [compl_compl] at h
  have : CompactSpace (orbit G x) := isCompact_iff_compactSpace.1
    (isCompact_range (by fun_prop : Continuous fun g : G => g • x))
  obtain ⟨b, -, hb⟩ := exists_coveringDim_quotient_eq hG
    (TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const))
  have hO : Cech.IsLocallyEuclidean b (orbit G x) :=
    (Cech.isLocallyEuclidean_iff.2 hb).homeomorph (quotientStabilizerHomeomorphOrbit x)
  have hy : (Subtype.val ⁻¹' {x} : Set (orbit G x)) = {⟨x, mem_orbit_self x⟩} := by
    ext z
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  rw [hy] at h
  have := subsingleton_of_isAcyclicPair hO _ h
  exact fun g => congrArg Subtype.val
    (Subsingleton.elim (⟨g • x, mem_orbit x g⟩ : orbit G x) ⟨x, mem_orbit_self x⟩)

omit [SecondCountableTopology M] [CompactSpace M] in
/-- **The action near an isolated fixed point**: if the principal orbits `G/H` have codimension one
and `x₀` is an isolated fixed point, then `G/H` is the unit sphere of an orthogonal representation
on `ℝᵈ⁺¹`, and the orbit of `x₀` is not principal. -/
theorem exists_sphere_of_isolated [PreconnectedSpace (orbitRel.Quotient G M)]
    [Nonempty M] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hM : IsLocallySmooth G M) (hMe : Cech.IsLocallyEuclidean (d + 1) M) {H : Subgroup G}
    (hH : IsPrincipalIsotropy G M H) (hd : coveringDim (G ⧸ H) = d) {x₀ : M}
    (hx₀ : x₀ ∈ fixedPoints G M) (hloc : IsLocallyEuclideanAt (⟨x₀, hx₀⟩ : fixedPoints G M) 0) :
    ¬ IsPrincipalOrbit G x₀ ∧ ∃ ρ : G →* Matrix.orthogonalGroup (Fin (d + 1)) ℝ, Continuous ρ ∧
      ∃ φ : G ⧸ H ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ∀ (g : G) (q : G ⧸ H),
        (φ (g • q) : EuclideanSpace ℝ (Fin (d + 1))) = orthogonalOp ρ g (φ q) := by
  have := hG.isTopologicalGroup
  let _ := (nonempty_chartedSpace_of_isLocallyEuclidean hMe).some
  obtain ⟨-, hHd⟩ := hH.isOpen_dense_pointsOfType hG hM
  obtain ⟨U, ρ, f, hU, hρ, hf, hxU, -⟩ :=
    exists_fixedPoints_chart_of_chartedSpace (n := d + 1) hM hx₀
  have hk : finrank ℝ (orthogonalFixed ρ) = 0 :=
    (isLocallyEuclideanAt_fixedPoints_of_chart hU hf ⟨x₀, hxU⟩ hx₀).eq hloc
  have htr := forall_exists_orthogonalOp_eq_of_chart hG hρ hU hf hHd hd (by omega)
  obtain ⟨y₁, hy₁F⟩ := exists_notMem_fixedPoints_of_chart hf (by omega)
  have hy₁ := mem_pointsOfType_of_chart hU hf htr hHd hy₁F
  refine ⟨fun h => ?_, ?_⟩
  · have hxP := (isPrincipalOrbit_iff_mem_pointsOfType hH).1 h
    have h1 : OrbitType.mk (stabilizer G x₀) = OrbitType.mk (stabilizer G (y₁ : M)) :=
      (show OrbitType.mk (stabilizer G x₀) = OrbitType.mk H from hxP).trans hy₁.symm
    have hst : stabilizer G x₀ = ⊤ := eq_top_iff.2 fun g _ => hx₀ g
    obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 h1
    rw [hst, Subgroup.map_top_of_surjective _ (MulAut.conj a).surjective] at ha
    exact hy₁F fun g => (ha ▸ Subgroup.mem_top g : g ∈ stabilizer G (y₁ : M))
  obtain ⟨y₂, hy₂F, hst₂⟩ := exists_stabilizer_eq_of_chart hf hy₁F hy₁
  let _ := orthogonalMulAction (orthogonalFixedComplRep ρ)
  set u := ((orthogonalFixedSplit ρ).symm (f y₂)).1
  have hu := split_fst_ne_zero_of_chart hf hy₂F
  have hstu : stabilizer G (‖u‖⁻¹ • u) = H := by
    rw [stabilizer_inv_norm_smul _ hu, ← stabilizer_eq_of_chart hf y₂]
    exact hst₂
  have hρW := continuous_orthogonalFixedComplRep ρ hρ
  have h := exists_homeomorph_sphere_of_transitive _ hρW htr (u := ‖u‖⁻¹ • u)
    (norm_smul_inv_norm hu)
  rw [hstu] at h
  have hsph : ∃ ρ' : G →* Matrix.orthogonalGroup (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ)) ℝ,
      Continuous ρ' ∧ ∃ φ : G ⧸ H ≃ₜ sphere
        (0 : EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ))) 1,
        ∀ (g : G) (q : G ⧸ H), (φ (g • q) : EuclideanSpace ℝ (Fin (finrank ℝ
          (orthogonalFixed ρ)ᗮ))) = orthogonalOp ρ' g (φ q) :=
    ⟨_, hρW, h⟩
  have hc : finrank ℝ (orthogonalFixed ρ)ᗮ = d + 1 := by
    have := finrank_orthogonalFixed_add_finrank_orthogonal ρ
    omega
  rwa [hc] at hsph

omit [TopologicalSpace G] [CompactSpace G] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ContinuousSMul G M] in
theorem connectedSpace_orbitSpace (hS : Cech.IsIntCohomologySphere M (d + 1)) (x₀ : M) :
    ConnectedSpace (orbitRel.Quotient G M) := by
  have : PreconnectedSpace M := hS.preconnectedSpace (Nat.succ_ne_zero d)
  have : ConnectedSpace M := { toNonempty := ⟨x₀⟩ }
  exact inferInstanceAs (ConnectedSpace (Quotient (orbitRel G M)))

/-- **The arc of orbits and its cross section** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem V.2.1, p. 230, for `n - d - 1 = 0`). Let a compact Lie group `G` act locally
smoothly on a compact `(d + 1)`-manifold `M` that is an integral cohomology `(d + 1)`-sphere, with
principal orbits `G/H` of dimension `d` and with an isolated fixed point. Then `M/G` is an arc and
has a cross section `γ` with `γ(0)`, `γ(1)` fixed and with isotropy group `H` elsewhere. -/
theorem exists_arc_section (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hM : IsLocallySmooth G M) (hMe : Cech.IsLocallyEuclidean (d + 1) M)
    (hS : Cech.IsIntCohomologySphere M (d + 1)) {H : Subgroup G} (hH : IsPrincipalIsotropy G M H)
    (hd : coveringDim (G ⧸ H) = d) {x₀ : M} (hx₀ : x₀ ∈ fixedPoints G M)
    (hloc : IsLocallyEuclideanAt (⟨x₀, hx₀⟩ : fixedPoints G M) 0) :
    ∃ (e : orbitRel.Quotient G M ≃ₜ I) (γ : C(I, M)),
      (∀ s, Quotient.mk (orbitRel G M) (γ s) = e.symm s) ∧
        (∀ s, s ≠ 0 → s ≠ 1 → stabilizer G (γ s) = H) ∧
          γ 0 ∈ fixedPoints G M ∧ γ 1 ∈ fixedPoints G M := by
  have := hG.isTopologicalGroup
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : PreconnectedSpace M := hS.preconnectedSpace (Nat.succ_ne_zero d)
  have : Nonempty M := ⟨x₀⟩
  have := connectedSpace_orbitSpace (G := G) hS x₀
  have hD : Dense {q : orbitRel.Quotient G M | IsLocallyEuclideanAt q 1} := by
    have h := dense_isLocallyEuclideanAt_orbitSpace hG hM (Cech.isLocallyEuclidean_iff.1 hMe) hH hd
    rwa [Nat.add_sub_cancel_left] at h
  obtain ⟨hnp, ρ, hρ, φ, hφ⟩ := exists_sphere_of_isolated hG hM hMe hH hd hx₀ hloc
  -- the arc
  obtain ⟨e, he, he₀⟩ : ∃ e : orbitRel.Quotient G M ≃ₜ I, (∀ x : M, ¬IsPrincipalOrbit G x ↔
      ((e (Quotient.mk _ x) : ℝ) = 0 ∨ (e (Quotient.mk _ x) : ℝ) = 1)) ∧
        e (Quotient.mk _ x₀) = 0 := by
    obtain ⟨e, he⟩ := (orbitSpace_codimOne_compact_cases hG hM hD).resolve_right
      fun h => hnp (h.2 x₀)
    rcases (he x₀).1 hnp with h | h
    · exact ⟨e, he, Subtype.ext h⟩
    · refine ⟨e.trans unitInterval.symmHomeomorph, fun x => (he x).trans ?_, Subtype.ext ?_⟩
      · change _ ↔ (1 - (e _ : ℝ) = 0 ∨ 1 - (e _ : ℝ) = 1)
        rw [sub_eq_zero, sub_eq_self, or_comm, eq_comm (a := (1 : ℝ))]
      · change 1 - (e _ : ℝ) = 0
        rw [h, sub_self]
  obtain ⟨sec, hsec, -, hsecI⟩ := exists_section_codimOne_arc hG hM hD hH e he
  let γ : C(I, M) := sec.comp (e.symm : C(I, _))
  have hγ (s : I) : Quotient.mk (orbitRel G M) (γ s) = e.symm s := hsec _
  have hγH (s : I) (h₀ : s ≠ 0) (h₁ : s ≠ 1) : stabilizer G (γ s) = H :=
    hsecI _ ((congrArg Subtype.val (e.apply_symm_apply s)).symm ▸
      unitInterval.pos_iff_ne_zero.2 h₀) ((congrArg Subtype.val (e.apply_symm_apply s)).symm ▸
        unitInterval.lt_one_iff_ne_one.2 h₁)
  have hγ₀ : γ 0 ∈ fixedPoints G M := by
    have h : Quotient.mk (orbitRel G M) (γ 0) = Quotient.mk _ x₀ := by
      rw [hγ, ← he₀, e.symm_apply_apply]
    obtain ⟨g, hg⟩ := Quotient.exact h
    have hg' : γ 0 = x₀ := hg.symm.trans (hx₀ g)
    rwa [hg']
  have hγ₁ : γ 1 ∈ fixedPoints G M := mem_fixedPoints_of_isOpenCell_compl hG (Nat.succ_ne_zero d)
    hMe ((hS.isModCohomologySphere 2).hasSphereCohomology (Nat.succ_ne_zero d))
    (isOpenCell_compl_orbit e γ hγ hγH hγ₀ φ)
  exact ⟨e, γ, hγ, hγH, hγ₀, hγ₁⟩

/-- **Theorem V.2.1 for `n - d - 1 = 0`** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem V.2.1, p. 230). Let a compact Lie group `G` act locally smoothly on a compact
`(d + 1)`-manifold `M` that is an integral cohomology `(d + 1)`-sphere, with principal orbits `G/H`
of dimension `d` and with an isolated fixed point. Then there are a continuous orthogonal
representation `ρ` of `G` on `ℝᵈ⁺¹`, transitive on `Sᵈ` with isotropy group `H` at a unit vector
`v`, and a homeomorphism `F` of `M` onto the unit sphere of `ℝᵈ⁺¹ × ℝ` that is equivariant for the
action `ρ` on `ℝᵈ⁺¹` and the trivial action on `ℝ`. -/
theorem exists_suspension_homeomorph (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hM : IsLocallySmooth G M) (hMe : Cech.IsLocallyEuclidean (d + 1) M)
    (hS : Cech.IsIntCohomologySphere M (d + 1)) {H : Subgroup G} (hH : IsPrincipalIsotropy G M H)
    (hd : coveringDim (G ⧸ H) = d) {x₀ : M} (hx₀ : x₀ ∈ fixedPoints G M)
    (hloc : IsLocallyEuclideanAt (⟨x₀, hx₀⟩ : fixedPoints G M) 0) :
    ∃ ρ : G →* Matrix.orthogonalGroup (Fin (d + 1)) ℝ, Continuous ρ ∧
      (∀ u v : EuclideanSpace ℝ (Fin (d + 1)), ‖u‖ = 1 → ‖v‖ = 1 → ∃ g, orthogonalOp ρ g u = v) ∧
      (∃ v : EuclideanSpace ℝ (Fin (d + 1)), ‖v‖ = 1 ∧ ∀ g, orthogonalOp ρ g v = v ↔ g ∈ H) ∧
      ∃ F : M ≃ₜ SuspensionSphere d, ∀ (g : G) x,
        (F (g • x)).1.fst = orthogonalOp ρ g (F x).1.fst ∧ (F (g • x)).1.snd = (F x).1.snd := by
  have := hG.isTopologicalGroup
  have : Nonempty M := ⟨x₀⟩
  have := connectedSpace_orbitSpace (G := G) hS x₀
  obtain ⟨-, ρ, hρ, φ, hφ⟩ := exists_sphere_of_isolated hG hM hMe hH hd hx₀ hloc
  obtain ⟨e, γ, hγ, hγH, hγ₀, hγ₁⟩ := exists_arc_section hG hM hMe hS hH hd hx₀ hloc
  obtain ⟨F, hF⟩ := exists_homeomorph_of_arc e γ hγ hγH hγ₀ φ hγ₁
  refine ⟨ρ, hρ, fun u v hu hv => ?_, ⟨φ ((1 : G) : G ⧸ H), mem_sphere_zero_iff_norm.1 (φ _).2,
    fun g => ?_⟩, F, fun g x => ?_⟩
  · obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (φ.symm ⟨u, mem_sphere_zero_iff_norm.2 hu⟩)
    obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (φ.symm ⟨v, mem_sphere_zero_iff_norm.2 hv⟩)
    refine ⟨b * a⁻¹, ?_⟩
    have h := hφ (b * a⁻¹) a
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, inv_mul_cancel_right, ha, hb,
      φ.apply_symm_apply, φ.apply_symm_apply] at h
    exact h.symm
  · rw [← hφ, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, Subtype.val_inj,
      φ.injective.eq_iff, eq_comm, QuotientGroup.eq, inv_one, one_mul]
  · obtain ⟨⟨a, s⟩, rfl⟩ := surjective_sweepProd e γ hγ x
    change (F (g • a • γ s)).1.fst = orthogonalOp ρ g (F (a • γ s)).1.fst ∧
      (F (g • a • γ s)).1.snd = (F (a • γ s)).1.snd
    rw [smul_smul, hF, hF]
    refine ⟨?_, rfl⟩
    have h := hφ g a
    rw [MulAction.Quotient.smul_coe, smul_eq_mul] at h
    change Real.sin (Real.pi * s) • (φ (g * a : G)).1 =
      orthogonalOp ρ g (Real.sin (Real.pi * s) • (φ a).1)
    rw [h, map_smul]

/-- **Uniqueness in Theorem V.2.1 for `n - d - 1 = 0`** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem V.2.1, p. 230). Two actions as in `exists_arc_section` with the same
principal isotropy group `H` are equivalent. -/
theorem exists_homeomorph_of_isolated (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hM : IsLocallySmooth G M) (hMe : Cech.IsLocallyEuclidean (d + 1) M)
    (hS : Cech.IsIntCohomologySphere M (d + 1)) {H : Subgroup G} (hH : IsPrincipalIsotropy G M H)
    (hd : coveringDim (G ⧸ H) = d) {x₀ : M} (hx₀ : x₀ ∈ fixedPoints G M)
    (hloc : IsLocallyEuclideanAt (⟨x₀, hx₀⟩ : fixedPoints G M) 0)
    {N : Type*} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
    [MulAction G N] [ContinuousSMul G N] (hN : IsLocallySmooth G N)
    (hNe : Cech.IsLocallyEuclidean (d + 1) N) (hSN : Cech.IsIntCohomologySphere N (d + 1))
    (hHN : IsPrincipalIsotropy G N H) {y₀ : N} (hy₀ : y₀ ∈ fixedPoints G N)
    (hlocN : IsLocallyEuclideanAt (⟨y₀, hy₀⟩ : fixedPoints G N) 0) :
    ∃ F : M ≃ₜ N, ∀ (g : G) x, F (g • x) = g • F x := by
  have : Nonempty M := ⟨x₀⟩
  have := connectedSpace_orbitSpace (G := G) hS x₀
  obtain ⟨-, -, -, φ, -⟩ := exists_sphere_of_isolated hG hM hMe hH hd hx₀ hloc
  obtain ⟨e, γ, hγ, hγH, hγ₀, hγ₁⟩ := exists_arc_section hG hM hMe hS hH hd hx₀ hloc
  obtain ⟨F, hF⟩ := exists_homeomorph_of_arc e γ hγ hγH hγ₀ φ hγ₁
  obtain ⟨e', γ', hγ', hγH', hγ₀', hγ₁'⟩ := exists_arc_section hG hN hNe hSN hHN hd hy₀ hlocN
  obtain ⟨F', hF'⟩ := exists_homeomorph_of_arc e' γ' hγ' hγH' hγ₀' φ hγ₁'
  have h (g : G) (s : I) : F.trans F'.symm (g • γ s) = g • γ' s := by
    rw [Homeomorph.trans_apply, hF, ← hF', F'.symm_apply_apply]
  refine ⟨F.trans F'.symm, fun g x => ?_⟩
  obtain ⟨⟨a, s⟩, rfl⟩ := surjective_sweepProd e γ hγ x
  change F.trans F'.symm (g • a • γ s) = g • F.trans F'.symm (a • γ s)
  rw [smul_smul, h, h, mul_smul]

/-- **The orbits in Theorem V.2.1 for `n - d - 1 = 0`** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem V.2.1, p. 230). Under the hypotheses of `exists_arc_section` the
fixed point set consists of exactly two points, all other orbits are principal, `M/G` is an arc with
the two fixed points over its ends, and the orbit map has a cross section in `M^H`. -/
theorem exists_fixedPoints_eq_pair (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hM : IsLocallySmooth G M) (hMe : Cech.IsLocallyEuclidean (d + 1) M)
    (hS : Cech.IsIntCohomologySphere M (d + 1)) {H : Subgroup G} (hH : IsPrincipalIsotropy G M H)
    (hd : coveringDim (G ⧸ H) = d) {x₀ : M} (hx₀ : x₀ ∈ fixedPoints G M)
    (hloc : IsLocallyEuclideanAt (⟨x₀, hx₀⟩ : fixedPoints G M) 0) :
    (∃ x₁ x₂ : M, x₁ ≠ x₂ ∧ fixedPoints G M = {x₁, x₂}) ∧
    (∀ x ∉ fixedPoints G M, IsPrincipalOrbit G x) ∧
    ∃ e : orbitRel.Quotient G M ≃ₜ I,
      (∀ x : M, x ∈ fixedPoints G M ↔
        (e (Quotient.mk _ x) : ℝ) = 0 ∨ (e (Quotient.mk _ x) : ℝ) = 1) ∧
      ∃ σ' : C(orbitRel.Quotient G M, M), (∀ q, Quotient.mk (orbitRel G M) (σ' q) = q) ∧
        ∀ q, H ≤ stabilizer G (σ' q) := by
  have := hG.isTopologicalGroup
  have : Nonempty M := ⟨x₀⟩
  have := connectedSpace_orbitSpace (G := G) hS x₀
  obtain ⟨hnp, -⟩ := exists_sphere_of_isolated hG hM hMe hH hd hx₀ hloc
  obtain ⟨e, γ, hγ, hγH, hγ₀, hγ₁⟩ := exists_arc_section hG hM hMe hS hH hd hx₀ hloc
  have heq (g : G) (s : I) : e (Quotient.mk _ (g • γ s)) = s := by
    rw [quotient_mk_orbitRel_smul, hγ, e.apply_symm_apply]
  have hpr (g : G) (s : I) (h₀ : s ≠ 0) (h₁ : s ≠ 1) : IsPrincipalOrbit G (g • γ s) := by
    refine (isPrincipalOrbit_iff_mem_pointsOfType hH).2
      (orbitType_mk_eq_mk_iff.2 ⟨g, ?_⟩ : OrbitType.mk H = _).symm
    rw [stabilizer_smul_eq_stabilizer_map_conj, hγH s h₀ h₁]
  -- the isotropy group `H` is not all of `G`
  have hHt : H ≠ ⊤ := fun h => hnp ((isPrincipalOrbit_iff_mem_pointsOfType hH).2
    (congrArg OrbitType.mk ((eq_top_iff.2 fun g _ => hx₀ g).trans h.symm)))
  have hfix (g : G) (s : I) : g • γ s ∈ fixedPoints G M ↔ s = 0 ∨ s = 1 := by
    constructor
    · intro h
      by_contra hs
      obtain ⟨hs₀, hs₁⟩ := not_or.1 hs
      refine hHt (eq_top_iff.2 fun a _ => ?_)
      rw [← hγH s hs₀ hs₁, mem_stabilizer_iff]
      have h' := (h (g * a * g⁻¹))
      rwa [smul_smul, inv_mul_cancel_right, mul_smul, smul_left_cancel_iff] at h'
    · rintro (rfl | rfl)
      · rwa [hγ₀ g]
      · rwa [hγ₁ g]
  have hcoe (s : I) : ((s : ℝ) = 0 ∨ (s : ℝ) = 1) ↔ s = 0 ∨ s = 1 := by
    rw [Subtype.ext_iff, Subtype.ext_iff]
    rfl
  refine ⟨⟨γ 0, γ 1, fun h => ?_, ?_⟩, fun x hx => ?_, e, fun x => ?_, γ.comp (e : C(_, _)),
    fun q => (hγ (e q)).trans (e.symm_apply_apply q), fun q => ?_⟩
  · have h₁ := heq 1 0
    rw [h, heq] at h₁
    exact one_ne_zero h₁
  · ext x
    obtain ⟨⟨g, s⟩, rfl⟩ := surjective_sweepProd e γ hγ x
    refine (hfix g s).trans ⟨?_, ?_⟩
    · rintro (rfl | rfl)
      · exact .inl (hγ₀ g)
      · exact .inr (hγ₁ g)
    · rintro (h | h)
      · exact .inl ((heq g s).symm.trans ((congrArg (fun x => e (Quotient.mk _ x))
          (h.trans (one_smul G _).symm)).trans (heq 1 0)))
      · exact .inr ((heq g s).symm.trans ((congrArg (fun x => e (Quotient.mk _ x))
          (h.trans (one_smul G _).symm)).trans (heq 1 1)))
  · obtain ⟨⟨g, s⟩, rfl⟩ := surjective_sweepProd e γ hγ x
    obtain ⟨hs₀, hs₁⟩ := not_or.1 (mt (hfix g s).2 hx)
    exact hpr g s hs₀ hs₁
  · obtain ⟨⟨g, s⟩, rfl⟩ := surjective_sweepProd e γ hγ x
    refine (hfix g s).trans ?_
    change _ ↔ (e (Quotient.mk _ (g • γ s)) : ℝ) = 0 ∨ (e (Quotient.mk _ (g • γ s)) : ℝ) = 1
    rw [heq, hcoe]
  · change H ≤ stabilizer G (γ (e q))
    by_cases hs₀ : e q = 0
    · rw [hs₀]
      exact fun g _ => hγ₀ g
    by_cases hs₁ : e q = 1
    · rw [hs₁]
      exact fun g _ => hγ₁ g
    · rw [hγH _ hs₀ hs₁]

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
/-- **The nonfixed orbits are the spheres of the representation**: if `M` is the suspension of the
unit sphere of a representation `ρ` that is transitive on it, then every orbit that is not a point
is equivalent to this unit sphere. -/
theorem exists_orbit_homeomorph_of_suspension {ρ : G →* Matrix.orthogonalGroup (Fin (d + 1)) ℝ}
    (htr : ∀ u v : EuclideanSpace ℝ (Fin (d + 1)), ‖u‖ = 1 → ‖v‖ = 1 → ∃ g, orthogonalOp ρ g u = v)
    (F : M ≃ₜ SuspensionSphere d) (hF : ∀ (g : G) x,
      (F (g • x)).1.fst = orthogonalOp ρ g (F x).1.fst ∧ (F (g • x)).1.snd = (F x).1.snd)
    {x : M} (hx : x ∉ fixedPoints G M) :
    ∃ e : orbit G x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ∀ (g : G) (y : orbit G x),
      (e (g • y) : EuclideanSpace ℝ (Fin (d + 1))) = orthogonalOp ρ g (e y) := by
  have hF' (y z : M) (h₁ : (F y).1.fst = (F z).1.fst) (h₂ : (F y).1.snd = (F z).1.snd) : y = z :=
    F.injective (Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext h₁ h₂)))
  have h₀ : (F x).1.fst ≠ 0 := fun h => hx fun g =>
    hF' _ _ (by rw [(hF g x).1, h, map_zero]) (hF g x).2
  set r := ‖(F x).1.fst‖
  have hr : r⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 h₀)
  have hu : ‖r⁻¹ • (F x).1.fst‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) h₀
  have hn (y : orbit G x) : r⁻¹ • (F y).1.fst ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
    obtain ⟨_, g, rfl⟩ := y
    change r⁻¹ • (F (g • x)).1.fst ∈ _
    rw [(hF g x).1, ← map_smul, mem_sphere_zero_iff_norm, norm_orthogonalOp_apply, hu]
  let e : orbit G x → sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := fun y => ⟨_, hn y⟩
  have hec : Continuous e := by
    have h : Continuous fun y : orbit G x => (F y).1.fst :=
      (WithLp.prod_continuous_ofLp 2 _ _).fst.comp
        (continuous_subtype_val.comp (F.continuous.comp continuous_subtype_val))
    exact (h.const_smul r⁻¹).subtype_mk hn
  have hei : Injective e := by
    rintro ⟨_, g, rfl⟩ ⟨_, g', rfl⟩ h
    exact Subtype.ext (hF' _ _ (smul_right_injective _ hr (congrArg Subtype.val h))
      ((hF g x).2.trans (hF g' x).2.symm))
  have hes : Surjective e := fun v => by
    obtain ⟨g, hg⟩ := htr _ _ hu (mem_sphere_zero_iff_norm.1 v.2)
    refine ⟨⟨g • x, g, rfl⟩, Subtype.ext ?_⟩
    change r⁻¹ • (F (g • x)).1.fst = v
    rw [(hF g x).1, ← map_smul, hg]
  have : CompactSpace (orbit G x) := isCompact_iff_compactSpace.1
    (isCompact_range (by fun_prop : Continuous fun g : G => g • x))
  refine ⟨hec.homeoOfEquivCompactToT2 (f := .ofBijective e ⟨hei, hes⟩), fun g y => ?_⟩
  change r⁻¹ • (F (g • y.1)).1.fst = orthogonalOp ρ g (r⁻¹ • (F y.1).1.fst)
  rw [(hF g y.1).1, map_smul]

end Main

end TopComb
