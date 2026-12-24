module

public import TopComb.Cech.QuaternionThomBundle
public import TopComb.Cech.OrbitCylinderBase
public import TopComb.Cech.OrbitCylinderRestrict
public import TopComb.CompactLie.LieBridge

/-!
# The Thom isomorphism of a free action of a sphere group

Let `G` be a compact Lie group acting freely on a paracompact Hausdorff space `P` with orbit space
`B`, and let `E = M_π` be the mapping cylinder of the orbit map (`Cech.OrbitCyl G P`), a bundle over
`B` whose fibre is the cone `D = M_{G → pt}` (`Cech.OrbitCyl G G`) over `G`, with base `G`. The maps
`φ_x : D → E`, `[t, g] ↦ [t, g x]`, `x ∈ P` (`Cech.EvenThom.coneMap`), are the fibres
(`Cech.EvenThom.isFibreBundle_coneMap`). If `G` is path connected and `(D, G)` has a Thom class `V`
of even degree `d > 0`, which for a Lie group means that `G` is a sphere of odd dimension `d − 1`
(the circle or the group of unit quaternions), then `V` is preserved by the right translations of
`D`. For a finitistic orbit space `B` the general results of `Cech/QuaternionThomBundle.lean` give:

* `Cech.EvenThom.freeThomClass`: the **Thom class** `u ∈ Ȟᵈ(M_π, P; R)`, which restricts to `V` on
  every fibre (`Cech.EvenThom.isBundleClass_freeThomClass`) and is natural for equivariant maps
  (`Cech.EvenThom.cohomologyMap_freeThomClass`);
* `Cech.EvenThom.isThom_freeThomClass`: the **Thom isomorphism**
  `Ȟⁱ(B, K; M) ≅ Ȟᵈ⁺ⁱ(M_π, P ∪ M_π|K; M)`, `a ↦ u ∪ p^*a`, for closed `K ⊆ B`, and the
  vanishing of the groups of degrees `< d`.

* `Cech.EvenThom.exists_isThomFibre_cone`: for a compact group `G` homeomorphic to the unit sphere
  of a real normed space of dimension `4`, the pair `(D, G)` has a Thom class of degree `4`.

Compare Bredon, *Introduction to Compact Transformation Groups*, p. 161 (the circle) and
Exercise III.12, p. 169 (the unit quaternions).
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TauCeti TauCeti.MappingCylinder
open scoped Manifold ContDiff

namespace TopComb.Cech.EvenThom

universe u v

section Cone

variable {G : Type} [Group G] [TopologicalSpace G]
  {P : Type u} [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P]

/-- **The maps `φ_x : D → M_π`** of the cone `D = M_{G → pt}`, `[t, g] ↦ [t, g x]`. -/
def coneMap (x : P) : C(OrbitCyl G G, OrbitCyl G P) :=
  TopComb.MappingCylinder.cylMap ⟨fun g => g • x, continuous_id.smul continuous_const⟩
    ⟨fun _ => orbitMk G P x, continuous_const⟩ fun g => orbitMk_smul g x

theorem coneMap_mkCyl (x : P) (q : unitInterval × G) :
    coneMap x (mkCyl (orbitMk G G) q) = mkCyl (orbitMk G P) (q.1, q.2 • x) :=
  TopComb.MappingCylinder.cylMap_mkCyl _ _ _ q

omit [TopologicalSpace G] [ContinuousSMul G P] in
/-- Every point of the cylinder of the orbit map is of the form `[t, x]`. -/
theorem exists_mkCyl_eq (m : OrbitCyl G P) : ∃ q, mkCyl (orbitMk G P) q = m := by
  induction m using ind with
  | cyl q => exact ⟨q, rfl⟩
  | base y =>
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
    exact ⟨(1, x), mkCyl_one x⟩

theorem proj_coneMap (x : P) (z : OrbitCyl G G) :
    proj (orbitMk G P) (coneMap x z) = orbitMk G P x := by
  obtain ⟨q, rfl⟩ := exists_mkCyl_eq z
  rw [coneMap_mkCyl, proj_mkCyl]
  exact orbitMk_smul q.2 x

theorem coneMap_mem_bottom (x : P) (z : OrbitCyl G G) :
    coneMap x z ∈ orbitCylBottom G P ↔ z ∈ orbitCylBottom G G := by
  obtain ⟨q, rfl⟩ := exists_mkCyl_eq z
  rw [coneMap_mkCyl, orbitCylBottom, orbitCylBottom, mkCyl_mem_range_incl_iff,
    mkCyl_mem_range_incl_iff]

variable [IsTopologicalGroup G]

/-- `φ_{g x} = φ_x ∘ ρ_g` with the right translation `ρ_g = φ_g` of the cone. -/
theorem coneMap_smul (g : G) (x : P) (z : OrbitCyl G G) :
    coneMap (g • x) z = coneMap x (coneMap g z) := by
  obtain ⟨q, rfl⟩ := exists_mkCyl_eq z
  rw [coneMap_mkCyl, coneMap_mkCyl, coneMap_mkCyl, smul_eq_mul, mul_smul]

theorem coneMap_one (z : OrbitCyl G G) : coneMap (1 : G) z = z := by
  obtain ⟨q, rfl⟩ := exists_mkCyl_eq z
  rw [coneMap_mkCyl, smul_eq_mul, mul_one]

variable [CompactSpace G] [T2Space G]

instance t2Space_cone : T2Space (OrbitCyl G G) :=
  have : T2Space (orbitRel.Quotient G G) := t2Space_orbitRel_quotient
  inferInstance

instance compactSpace_cone : CompactSpace (OrbitCyl G G) := by
  have h : range (mkCyl (orbitMk G G)) = univ := range_eq_univ.2 exists_mkCyl_eq
  exact ⟨h ▸ isCompact_range (mkCyl (orbitMk G G)).continuous⟩

omit [CompactSpace G] [T2Space G] in
/-- The maps `φ_x(z)` are jointly continuous in `x` and `z`. -/
theorem continuous_coneMap [CompactSpace G] [T2Space G] :
    Continuous fun x : P × OrbitCyl G G => coneMap x.1 x.2 := by
  have h₁ : IsProperMap (mkCyl (orbitMk G G)) := (mkCyl (orbitMk G G)).continuous.isProperMap
  have h₂ := (isProperMap_id (X := P)).prodMap h₁
  have hq : IsQuotientMap (Prod.map (id : P → P) (mkCyl (orbitMk G G))) :=
    h₂.isClosedMap.isQuotientMap h₂.continuous
      (Function.surjective_id.prodMap exists_mkCyl_eq)
  rw [hq.continuous_iff]
  have : (fun x : P × OrbitCyl G G => coneMap x.1 x.2) ∘ Prod.map id (mkCyl (orbitMk G G)) =
      fun q : P × (unitInterval × G) => mkCyl (orbitMk G P) (q.2.1, q.2.2 • q.1) :=
    funext fun q => coneMap_mkCyl q.1 q.2
  rw [this]
  exact (mkCyl (orbitMk G P)).continuous.comp (by fun_prop)

/-- **The mapping cylinder of the orbit map is a bundle of cones over `G`.** -/
theorem isFibreBundle_coneMap : IsFibreBundle (proj (orbitMk G P)) (orbitCylBottom G P)
    (fun x : P => (coneMap x : OrbitCyl G G → OrbitCyl G P)) (orbitMk G P)
    (orbitCylBottom G G) where
  continuous_proj := (proj _).continuous
  isClosed := isClosed_orbitCylBottom
  continuous_fibre := continuous_coneMap
  proj_fibre := proj_coneMap
  mem_iff := coneMap_mem_bottom
  surjective := Quotient.mk_surjective

end Cone

section Sections

variable (G : Type) [Group G] {P : Type u} [TopologicalSpace P] [MulAction G P]

/-- **Sections of the orbit map over `W`**: maps `σ : W → P` with `π ∘ σ = id`. -/
def HasOrbitSection (W : Set (orbitRel.Quotient G P)) : Prop :=
  ∃ σ : W → P, Continuous σ ∧ ∀ c, orbitMk G P (σ c) = c

variable {G}

theorem HasOrbitSection.mono {W W' : Set (orbitRel.Quotient G P)} (h : HasOrbitSection G W)
    (hW : W' ⊆ W) : HasOrbitSection G W' := by
  obtain ⟨σ, hσ, hs⟩ := h
  exact ⟨σ ∘ inclusion hW, hσ.comp (continuous_inclusion hW), fun c => hs _⟩

/-- **Sections over disjoint open sets combine.** -/
theorem hasOrbitSection_sUnion (𝒲 : Set (Set (orbitRel.Quotient G P)))
    (h𝒲 : ∀ W ∈ 𝒲, IsOpen W ∧ HasOrbitSection G W) (hd : 𝒲.PairwiseDisjoint id) :
    HasOrbitSection G (⋃₀ 𝒲) := by
  classical
  choose σ hσ hs using fun W (hW : W ∈ 𝒲) => (h𝒲 W hW).2
  have hpick : ∀ x : ↥(⋃₀ 𝒲), ∃ W, ∃ hW : W ∈ 𝒲, (x : orbitRel.Quotient G P) ∈ W :=
    fun x => by
      obtain ⟨W, hW, hx⟩ := mem_sUnion.1 x.2
      exact ⟨W, hW, hx⟩
  choose W₀ hW₀ hx₀ using hpick
  have huniq : ∀ (x : ↥(⋃₀ 𝒲)) (W : Set _) (hW : W ∈ 𝒲)
      (hx : (x : orbitRel.Quotient G P) ∈ W), W = W₀ x :=
    fun x W hW hx => by
      by_contra hne
      exact disjoint_left.1 (hd hW (hW₀ x) hne) hx (hx₀ x)
  have hval : ∀ (x : ↥(⋃₀ 𝒲)) (W : Set _) (hW : W ∈ 𝒲)
      (hx : (x : orbitRel.Quotient G P) ∈ W),
      σ (W₀ x) (hW₀ x) ⟨x, hx₀ x⟩ = σ W hW ⟨x, hx⟩ := fun x W hW hx => by
    obtain rfl := huniq x W hW hx
    rfl
  refine ⟨fun x => σ (W₀ x) (hW₀ x) ⟨x, hx₀ x⟩,
    continuous_iff_continuousAt.2 fun x => ?_, fun x => hs _ _ _⟩
  let O : Set ↥(⋃₀ 𝒲) := Subtype.val ⁻¹' W₀ x
  have hO : IsOpen O := ((h𝒲 _ (hW₀ x)).1).preimage continuous_subtype_val
  refine ((continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt (hO.mem_nhds (hx₀ x)))
  have : O.domRestrict (fun x => σ (W₀ x) (hW₀ x) ⟨x, hx₀ x⟩) =
      fun y : O => σ (W₀ x) (hW₀ x) ⟨y.1, y.2⟩ := funext fun y => hval y.1 _ (hW₀ x) y.2
  rw [this]
  exact (hσ _ _).comp (Continuous.subtype_mk (continuous_subtype_val.comp
    continuous_subtype_val) _)

variable [TopologicalSpace G] [CompactSpace G] [ContinuousSMul G P]
  [T2Space P]

/-- **Local sections**: for a free action of a compact Lie group, every point of `B` has an open
neighbourhood with a section (Bredon, *Introduction to Compact Transformation Groups*, the remark
after Corollary II.1.2, p. 72). -/
theorem exists_local_orbitSection [ParacompactSpace P]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hfree : ∀ (g : G) (x : P), g • x = x → g = 1) (b : orbitRel.Quotient G P) :
    ∃ W, IsOpen W ∧ b ∈ W ∧ HasOrbitSection G W := by
  obtain ⟨_, d, _, hL⟩ := hG
  have : LieGroup (𝓡 d) ∞ G := hL
  obtain ⟨φ, -, hb⟩ := (hasEquivariantCharts_of_lieGroup (𝓡 d) hfree).exists_chart b
  refine ⟨φ.base, φ.isOpen_base, hb, fun c => (φ.toHomeomorph (1, c) : P),
    continuous_subtype_val.comp (φ.toHomeomorph.continuous.comp
      (continuous_const.prodMk continuous_id)), fun c => φ.proj_toHomeomorph (1, c)⟩

variable [IsTopologicalGroup G] [T2Space G]

/-- **Trivializations of the mapping cylinder over sections**, for a free action. -/
theorem HasOrbitSection.hasTrivialization {F : Set (orbitRel.Quotient G P)}
    (h : HasOrbitSection G F) (hF : IsClosed F)
    (hfree : ∀ (g : G) (x : P), g • x = x → g = 1) :
    HasTrivialization (proj (orbitMk G P))
      (fun x : P => (coneMap x : OrbitCyl G G → OrbitCyl G P)) (orbitMk G P) F := by
  have : T2Space (orbitRel.Quotient G P) := t2Space_orbitRel_quotient
  obtain ⟨s, hsc, hs⟩ := h
  have hcont : Continuous fun x : F × OrbitCyl G G => coneMap (s x.1) x.2 :=
    continuous_coneMap.comp (hsc.prodMap continuous_id)
  refine ⟨s, hsc, hs, ?_, ?_⟩
  · have hp : IsProperMap (proj (orbitMk G P) ∘
        fun x : F × OrbitCyl G G => coneMap (s x.1) x.2) := by
      have : proj (orbitMk G P) ∘ (fun x : F × OrbitCyl G G => coneMap (s x.1) x.2) =
          Subtype.val ∘ Prod.fst := by
        funext x
        rw [Function.comp_apply, proj_coneMap, hs]
        rfl
      rw [this]
      exact hF.isClosedEmbedding_subtypeVal.isProperMap.comp isProperMap_fst_of_compactSpace
    have hprop := isProperMap_of_comp_of_t2 hcont (proj (orbitMk G P)).continuous hp
    refine .of_continuous_injective_isClosedMap hcont ?_ hprop.isClosedMap
    rintro ⟨c, z⟩ ⟨c', z'⟩ h
    have hc : c = c' := by
      have := congrArg (proj (orbitMk G P)) h
      dsimp only at this
      rw [proj_coneMap, proj_coneMap, hs, hs] at this
      exact Subtype.ext this
    subst hc
    refine Prod.ext rfl ?_
    obtain ⟨⟨t, g⟩, rfl⟩ := exists_mkCyl_eq z
    obtain ⟨⟨t', g'⟩, rfl⟩ := exists_mkCyl_eq z'
    have h' : mkCyl (orbitMk G P) (t, g • s c) = mkCyl (orbitMk G P) (t', g' • s c) :=
      (coneMap_mkCyl _ (t, g)).symm.trans (h.trans (coneMap_mkCyl _ (t', g')))
    rcases mkCyl_eq_mkCyl_iff.1 h' with ⟨rfl, hg⟩ | ⟨rfl, rfl, -⟩
    · have := hfree (g'⁻¹ * g) (s c) (by rw [mul_smul, hg, inv_smul_smul])
      rw [inv_mul_eq_one] at this
      rw [this]
    · rw [mkCyl_one, mkCyl_one]
      refine congrArg (mkBase (orbitMk G G)) (Quotient.sound
        (orbitRel_apply.2 (mem_orbit_iff.2 ⟨g * g'⁻¹, ?_⟩)))
      rw [smul_eq_mul, inv_mul_cancel_right]
  · intro m hm
    obtain ⟨⟨t, x⟩, rfl⟩ := exists_mkCyl_eq m
    have hx : orbitMk G P x ∈ F := by rwa [mem_preimage, proj_mkCyl] at hm
    obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact (hs ⟨_, hx⟩).symm))
    refine ⟨(⟨_, hx⟩, mkCyl (orbitMk G G) (t, g)), ?_⟩
    dsimp only
    rw [coneMap_mkCyl]
    exact congrArg (fun y => mkCyl (orbitMk G P) (t, y)) hg

end Sections

section Ball

variable {G : Type} [Group G] [TopologicalSpace G] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] (ι : G ≃ₜ Metric.sphere (0 : F) 1)

/-- The map `[t, g] ↦ (1 − t) ι(g)` of the cone over a sphere `G` to the ball. -/
def coneToBall : C(OrbitCyl G G, F) :=
  lift ⟨fun q => (1 - (q.1 : ℝ)) • (ι q.2 : F), by fun_prop⟩ ⟨fun _ => 0, continuous_const⟩
    fun g => by simp

theorem coneToBall_mkCyl (q : unitInterval × G) :
    coneToBall ι (mkCyl (orbitMk G G) q) = (1 - (q.1 : ℝ)) • (ι q.2 : F) :=
  lift_mkCyl _ q

theorem norm_coneToBall (q : unitInterval × G) :
    ‖coneToBall ι (mkCyl (orbitMk G G) q)‖ = 1 - (q.1 : ℝ) := by
  rw [coneToBall_mkCyl, norm_smul, mem_sphere_zero_iff_norm.1 (ι q.2).2, mul_one,
    Real.norm_of_nonneg (sub_nonneg.2 q.1.2.2)]

theorem coneToBall_mem (z : OrbitCyl G G) : coneToBall ι z ∈ Metric.closedBall (0 : F) 1 := by
  obtain ⟨q, rfl⟩ := exists_mkCyl_eq z
  rw [mem_closedBall_zero_iff, norm_coneToBall]
  linarith [q.1.2.1]

theorem injective_coneToBall : Function.Injective (coneToBall ι) := by
  intro z z' h
  obtain ⟨⟨t, g⟩, rfl⟩ := exists_mkCyl_eq z
  obtain ⟨⟨t', g'⟩, rfl⟩ := exists_mkCyl_eq z'
  have ht : t = t' := by
    have := congrArg norm h
    rw [norm_coneToBall, norm_coneToBall] at this
    exact Subtype.ext (by linarith)
  subst ht
  by_cases h1 : t = 1
  · subst h1
    rw [mkCyl_one, mkCyl_one]
    refine congrArg (mkBase (orbitMk G G)) (Quotient.sound (orbitRel_apply.2
      (mem_orbit_iff.2 ⟨g * g'⁻¹, ?_⟩)))
    rw [smul_eq_mul, inv_mul_cancel_right]
  · have h0 : (1 - (t : ℝ)) ≠ 0 := fun h' => h1 (Subtype.ext (by
      change (t : ℝ) = 1
      linarith))
    rw [coneToBall_mkCyl, coneToBall_mkCyl] at h
    have := ι.injective (Subtype.ext (smul_right_injective F h0 h))
    exact congrArg (fun x => mkCyl (orbitMk G G) (t, x)) this

theorem exists_coneToBall_eq {x : F} (hx : ‖x‖ ≤ 1) : ∃ z, coneToBall ι z = x := by
  by_cases h0 : x = 0
  · exact ⟨mkBase (orbitMk G G) (orbitMk G G 1), (lift_mkBase _ _).trans h0.symm⟩
  · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 h0
    refine ⟨mkCyl (orbitMk G G) (⟨1 - ‖x‖, by linarith, by linarith [norm_nonneg x]⟩,
      ι.symm ⟨‖x‖⁻¹ • x, ?_⟩), ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    · rw [coneToBall_mkCyl, ι.apply_symm_apply]
      change (1 - (1 - ‖x‖)) • ‖x‖⁻¹ • x = x
      rw [sub_sub_cancel, smul_smul, mul_inv_cancel₀ hn, one_smul]

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

/-- **The cone over a sphere is the ball**: the homeomorphism `[t, g] ↦ (1 − t) ι(g)`. -/
def coneHomeomorph : OrbitCyl G G ≃ₜ Metric.closedBall (0 : F) 1 :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
    (fun z => (⟨coneToBall ι z, coneToBall_mem ι z⟩ : Metric.closedBall (0 : F) 1))
    ⟨fun _ _ h => injective_coneToBall ι (congrArg Subtype.val h), fun x => by
      obtain ⟨z, hz⟩ := exists_coneToBall_eq ι (mem_closedBall_zero_iff.1 x.2)
      exact ⟨z, Subtype.ext hz⟩⟩)
    ((coneToBall ι).continuous.subtype_mk _)

omit [IsTopologicalGroup G] [T2Space G] in
theorem coneHomeomorph_preimage :
    coneHomeomorph ι ⁻¹' {x | ‖(x : F)‖ = 1} = orbitCylBottom G G := by
  ext z
  obtain ⟨q, rfl⟩ := exists_mkCyl_eq z
  change ‖coneToBall ι (mkCyl (orbitMk G G) q)‖ = 1 ↔ _
  rw [norm_coneToBall, orbitCylBottom, mkCyl_mem_range_incl_iff]
  exact ⟨fun h => Subtype.ext (show (q.1 : ℝ) = 0 by linarith), fun h => by rw [h]; simp⟩

variable (R : Type v) [CommRing R]

omit [IsTopologicalGroup G] [T2Space G] in
include ι in
/-- **Thom classes of cones over spheres of dimension three**: if the compact group `G` is
homeomorphic to the unit sphere of a real normed space of dimension `4`, then the pair `(D, G)` of
the cone over `G` and its base has a Thom class of degree `4`. -/
theorem exists_isThomFibre_cone (hF : Module.finrank ℝ F = 4) :
    ∃ V : cohomology PUnit.{1} (PUnit.{u + 1} × OrbitCyl G G) (Prod.snd ⁻¹' orbitCylBottom G G)
      (Smith.fieldCoeff.{v, u} R) 4, IsThomFibre V := by
  obtain ⟨V, hV⟩ := exists_isThomFibre_closedBall.{u, v} R F hF
  exact ⟨_, hV.of_homeomorph (coneHomeomorph ι) (coneHomeomorph_preimage ι)⟩

end Ball

section Group

variable (G : Type) [Group G] [TopologicalSpace G] {R : Type v} [CommRing R] {d : ℕ}

/-- **Groups with a Thom class**: `G` is a Lie group, `d` is even and positive, and `V` is a Thom
class of degree `d` of the pair of the cone over `G` and its base `G`. For a compact connected `G`
this is the property of a sphere of dimension `d − 1`; it holds for the unit quaternions. -/
structure IsThomGroup (V : cohomology PUnit.{1} (PUnit.{u + 1} × OrbitCyl G G)
    (Prod.snd ⁻¹' orbitCylBottom G G) (Smith.fieldCoeff.{v, u} R) d) : Prop where
  isLie : TopologicalGroup.IsFiniteDimRealLieGroup G
  isThomFibre : IsThomFibre V
  even : Even d
  pos : 0 < d

variable {G} [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [PathConnectedSpace G]
  (V : cohomology PUnit.{1} (PUnit.{u + 1} × OrbitCyl G G)
    (Prod.snd ⁻¹' orbitCylBottom G G) (Smith.fieldCoeff.{v, u} R) d)
  {P : Type u} [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P]

/-- **The right translations of the cone preserve every class** of the pair `(D, G)`, for a path
connected `G`. -/
theorem cohomologyMap_coneMap (g : G) (h : (Prod.snd ⁻¹' orbitCylBottom G G : Set _) ⊆
      Prod.map (id : PUnit.{u + 1} → PUnit.{u + 1}) (coneMap g) ⁻¹'
        (Prod.snd ⁻¹' orbitCylBottom G G)) :
    (cohomologyMap .rel _ d (continuous_id.prodMap (coneMap g).continuous) (punit_equivariant _)
      h).hom V = V := by
  let γ : Path (1 : G) g := PathConnectedSpace.somePath 1 g
  let f₀ : C(PUnit.{u + 1} × OrbitCyl G G, PUnit.{u + 1} × OrbitCyl G G) := ContinuousMap.id _
  let f₁ : C(PUnit.{u + 1} × OrbitCyl G G, PUnit.{u + 1} × OrbitCyl G G) :=
    ⟨_, continuous_id.prodMap (coneMap g).continuous⟩
  let H : f₀.Homotopy f₁ :=
    { toFun := fun q => (q.2.1, coneMap (γ q.1) q.2.2)
      continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
        (continuous_coneMap.comp ((γ.continuous.comp continuous_fst).prodMk
          (continuous_snd.comp continuous_snd)))
      map_zero_left := fun q => Prod.ext rfl (by
        change coneMap (γ 0) q.2 = q.2
        rw [γ.source, coneMap_one])
      map_one_left := fun q => Prod.ext rfl (by
        change coneMap (γ 1) q.2 = coneMap g q.2
        rw [γ.target]) }
  have e := cohomologyMap_eq_of_homotopy .rel (Smith.fieldCoeff.{v, u} R) d H
    (A := Prod.snd ⁻¹' orbitCylBottom G G) (B := Prod.snd ⁻¹' orbitCylBottom G G)
    (fun t x hx => (coneMap_mem_bottom (γ t) x.2).2 hx) (fun _ hx => hx) h
  have e' := cohomologyMap_eq_id .rel (Smith.fieldCoeff.{v, u} R) d continuous_id
    (punit_equivariant _) rfl (A := (Prod.snd ⁻¹' orbitCylBottom G G :
      Set (PUnit.{u + 1} × OrbitCyl G G))) subset_rfl
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (e.symm.trans e')) V

variable (P) in
/-- The class `V` is preserved by the changes of the maps `φ_x`. -/
theorem isFibreInvariant_coneMap : IsFibreInvariant
    (fun x : P => (coneMap x : OrbitCyl G G → OrbitCyl G P)) (orbitMk G P) V := by
  intro x x' hx
  obtain ⟨g, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact hx.symm))
  exact ⟨coneMap g, (coneMap g).continuous, fun z hz => (coneMap_mem_bottom g z).2 hz,
    coneMap_smul g x, cohomologyMap_coneMap V g _⟩

end Group

section Maps

variable {G : Type} [Group G] {P P' : Type u} [TopologicalSpace P] [MulAction G P]
  [TopologicalSpace P'] [MulAction G P'] {f : P' → P} (hf : Continuous f)
  (hfe : ∀ (g : G) x, f (g • x) = g • f x)

/-- **The map of orbit spaces** of an equivariant map. -/
def orbitQuotientMap : C(orbitRel.Quotient G P', orbitRel.Quotient G P) :=
  ⟨Quotient.map' f fun a b hab => by
    obtain ⟨g, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 hab)
    exact orbitRel_apply.2 (mem_orbit_iff.2 ⟨g, (hfe g b).symm⟩),
    Continuous.quotient_map' hf _⟩

theorem orbitQuotientMap_mk (x : P') :
    orbitQuotientMap hf hfe (orbitMk G P' x) = orbitMk G P (f x) :=
  rfl

/-- **The map of the mapping cylinders of the orbit maps** of an equivariant map. -/
def orbitCylMap : C(OrbitCyl G P', OrbitCyl G P) :=
  TopComb.MappingCylinder.cylMap ⟨f, hf⟩ (orbitQuotientMap hf hfe) fun _ => rfl

theorem orbitCylMap_mkCyl (q : unitInterval × P') :
    orbitCylMap hf hfe (mkCyl (orbitMk G P') q) = mkCyl (orbitMk G P) (q.1, f q.2) :=
  TopComb.MappingCylinder.cylMap_mkCyl _ _ _ q

theorem proj_orbitCylMap (m : OrbitCyl G P') :
    proj (orbitMk G P) (orbitCylMap hf hfe m) =
      orbitQuotientMap hf hfe (proj (orbitMk G P') m) :=
  TopComb.MappingCylinder.proj_cylMap _ _ _ m

theorem orbitCylMap_preimage_bottom :
    orbitCylMap hf hfe ⁻¹' orbitCylBottom G P = orbitCylBottom G P' := by
  ext m
  obtain ⟨q, rfl⟩ := exists_mkCyl_eq m
  rw [mem_preimage, orbitCylMap_mkCyl, orbitCylBottom, orbitCylBottom, mkCyl_mem_range_incl_iff,
    mkCyl_mem_range_incl_iff]

end Maps

section Free

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [PathConnectedSpace G] {R : Type v} [CommRing R] {d : ℕ}
  {V : cohomology PUnit.{1} (PUnit.{u + 1} × OrbitCyl G G)
    (Prod.snd ⁻¹' orbitCylBottom G G) (Smith.fieldCoeff.{v, u} R) d} (hT : IsThomGroup G V)
  {P : Type u} [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P] [T2Space P]
  [ParacompactSpace P] (hfree : ∀ (g : G) (x : P), g • x = x → g = 1)
  (hB : Finitistic (orbitRel.Quotient G P))

omit [PathConnectedSpace G] in
include hT hfree hB in
/-- **Trivializations over a finite closed covering**: for a free action with finitistic orbit
space `B`, `B` is the union of finitely many closed sets with trivializations of `M_π`. -/
theorem exists_closed_cover_trivializations :
    ∃ n : ℕ, ∃ F : Fin n → Set (orbitRel.Quotient G P), (∀ k, IsClosed (F k)) ∧
      (⋃ k, F k) = univ ∧ ∀ k, HasTrivialization (proj (orbitMk G P))
        (fun x : P => (coneMap x : OrbitCyl G G → OrbitCyl G P)) (orbitMk G P) (F k) := by
  have : T2Space (orbitRel.Quotient G P) := t2Space_orbitRel_quotient
  have : ParacompactSpace (orbitRel.Quotient G P) := paracompactSpace_orbitRel_quotient
  obtain ⟨n, F, hFc, hFU, hFs⟩ := hB.exists_closed_cover (HasOrbitSection G)
    (exists_local_orbitSection hT.isLie hfree) (fun _ _ _ h hs => hs.mono h)
    (fun 𝒲 h𝒲 hd => hasOrbitSection_sUnion 𝒲 h𝒲 hd)
  exact ⟨n, F, hFc, hFU, fun k => by
    obtain ⟨W, -, hFW, hW⟩ := hFs k
    exact (hW.mono hFW).hasTrivialization (hFc k) hfree⟩

include hT hfree hB in
theorem exists_freeThomClass :
    ∃ u : cohomology PUnit.{1} (OrbitCyl G P) (orbitCylBottom G P) (Smith.fieldCoeff.{v, u} R) d,
      IsBundleClass V (isFibreBundle_coneMap (G := G) (P := P)) u := by
  have : T2Space (orbitRel.Quotient G P) := t2Space_orbitRel_quotient
  have : ParacompactSpace (orbitRel.Quotient G P) := paracompactSpace_orbitRel_quotient
  obtain ⟨n, F, hF, hcov, hsec⟩ := exists_closed_cover_trivializations hT hfree hB
  exact exists_isBundleClass _ hF hcov hsec hT.isThomFibre (isFibreInvariant_coneMap V P)

/-- **The Thom class of a free action** of `G` with finitistic orbit space. -/
def freeThomClass :
    cohomology PUnit.{1} (OrbitCyl G P) (orbitCylBottom G P) (Smith.fieldCoeff.{v, u} R) d :=
  (exists_freeThomClass hT hfree hB).choose

theorem isBundleClass_freeThomClass :
    IsBundleClass V (isFibreBundle_coneMap (G := G) (P := P)) (freeThomClass hT hfree hB) :=
  (exists_freeThomClass hT hfree hB).choose_spec

/-- **The Thom isomorphism of a free action** of `G` with finitistic orbit space `B`: for every
closed `K ⊆ B` the maps `Ȟⁱ(B, K; M) → Ȟᵈ⁺ⁱ(M_π, P ∪ M_π|K; M)`, `a ↦ u ∪ p^*a`, are bijective,
and the groups of `(M_π, P ∪ M_π|K)` of degrees `< d` vanish. -/
theorem isThom_freeThomClass {K : Set (orbitRel.Quotient G P)} (hK : IsClosed K) :
    IsThom (proj (orbitMk G P)).continuous (freeThomClass hT hfree hB) K := by
  have : T2Space (orbitRel.Quotient G P) := t2Space_orbitRel_quotient
  have : ParacompactSpace (orbitRel.Quotient G P) := paracompactSpace_orbitRel_quotient
  obtain ⟨n, F, hF, hcov, hsec⟩ := exists_closed_cover_trivializations hT hfree hB
  exact (isBundleClass_freeThomClass hT hfree hB).isThom _ hT.even hT.pos hF hcov hsec
    hT.isThomFibre hK

variable {P' : Type u} [TopologicalSpace P'] [MulAction G P'] [ContinuousSMul G P'] [T2Space P']
  [ParacompactSpace P'] {f : P' → P} (hf : Continuous f)
  (hfe : ∀ (g : G) x, f (g • x) = g • f x) (hfree' : ∀ (g : G) (x : P'), g • x = x → g = 1)
  (hB' : Finitistic (orbitRel.Quotient G P'))

/-- **Naturality of the Thom class** for equivariant maps of free `G`-spaces. -/
theorem cohomologyMap_freeThomClass :
    (cohomologyMap .rel _ d (orbitCylMap hf hfe).continuous (punit_equivariant _)
      (orbitCylMap_preimage_bottom hf hfe).ge).hom (freeThomClass hT hfree hB) =
      freeThomClass hT hfree' hB' := by
  have : T2Space (orbitRel.Quotient G P') := t2Space_orbitRel_quotient
  have : ParacompactSpace (orbitRel.Quotient G P') := paracompactSpace_orbitRel_quotient
  obtain ⟨n, F, hF, hcov, hsec⟩ := exists_closed_cover_trivializations hT hfree' hB'
  refine (isBundleClass_freeThomClass hT hfree' hB').unique _ hT.even hT.pos hF hcov hsec
    (fun x => ?_) hT.isThomFibre
  refine (cohomologyMap_cohomologyMap_apply _ d
    (isFibreBundle_coneMap.continuous_fibreMap x) (orbitCylMap hf hfe).continuous
    (isFibreBundle_coneMap.continuous_fibreMap (f x)) (fun y => ?_)
    (isFibreBundle_coneMap.fibreMap_subset x) (orbitCylMap_preimage_bottom hf hfe).ge
    (isFibreBundle_coneMap.fibreMap_subset (f x)) _).trans
    (isBundleClass_freeThomClass hT hfree hB (f x))
  obtain ⟨_, z⟩ := y
  obtain ⟨q, rfl⟩ := exists_mkCyl_eq z
  dsimp only [fibreMap]
  rw [coneMap_mkCyl, orbitCylMap_mkCyl, coneMap_mkCyl, hfe]

end Free

end TopComb.Cech.EvenThom
