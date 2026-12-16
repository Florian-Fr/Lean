module

public import TopComb.TransformationGroups.ConicalNeighborhood
public import TopComb.TransformationGroups.TwistedProduct
public import TopComb.TransformationGroups.Representation
public import TopComb.TransformationGroups.TubesSlices

/-!
# Linear actions are conical

For a compact group `K` acting linearly and isometrically on a finite-dimensional real normed
space `F` (`IsLinearIsometricAction`), the orbit space `F/K` is the open cone on `S/K`, `S` the
unit sphere: `[v] ↦ [[v/‖v‖], ‖v‖]` is a homeomorphism `F/K ≅ C°(S/K)`
(`IsLinearIsometricAction.coneHomeomorph`), carrying the orbit structure of `F/K` off `0` to the
orbit structure of `S/K` along the rays.

* `OpenCone.exists_radius_lt_subset`: over a compact Hausdorff base, the sets
  `{x | radius x < ε}` form a neighborhood basis of the vertex;
* `OpenCone.not_isOpen_singleton_mk_zero`: the vertex is not isolated;
* `OpenCone.metrizableSpace_of_homeomorph`: the base of an open cone homeomorphic to a metrizable
  space is metrizable;
* `IsLinearIsometricAction.isConicalCollapse_coneHomeomorph`: the orbit structure of `F/K` is
  conical with vertex `0*`, base `S/K` and the orbit structure of `S/K` as labels;
* `isConicalCollapse_of_isConical`: a conical orbit structure on `X/G` with vertex `x₀*` is a
  conical structure of `(X/A)/G` with vertex `{A}*`, `A` the orbit of `x₀`;
* `metrizableSpace_orbitRel_quotient`: the orbit space of a compact group acting on a locally
  compact, second countable Hausdorff space is metrizable;
* `ballMap`: an equivariant homeomorphism of `F` onto a ball about `0`;
* `IsConical.not_isOpen_singleton`, `IsConical.metrizableSpace`: the vertex of a conical space
  is not isolated, and the base of a metrizable conical space is metrizable;
* `conjMulAction`: the action on `F` conjugate to a representation on `E` by `e : E ≃ F`;
* `exists_equivariantHomeomorph_of_isConical_of_chart`,
  `exists_homeomorph_of_isConical_of_contRepresentation`: Corollary II.8.4 of G. E. Bredon,
  *Introduction to Compact Transformation Groups* (Academic Press, 1972), p. 103: a `G`-space
  with a stationary point `x₀`, a conical orbit structure with vertex `x₀*` and a linear
  coordinate system about `x₀` is equivalent to euclidean space with the linear action;
* `nonempty_equivariantHomeomorph_twistedProduct_of_isConical`: Corollary II.8.5 of the book: a
  `G`-space with a conical orbit structure with vertex `x₀*` and a slice `S` at `x₀` that is
  euclidean space with a linear `G_{x₀}`-action is equivalent to `G ×_{G_{x₀}} S`.

The proof of Corollary II.8.4 shrinks the coordinate system to an invariant ball, which is
equivalent to the whole space by `ballMap`, and applies Theorem II.8.3
(`exists_equivariantHomeomorph_of_isConicalCollapse`) with the cone structure of `F/K`. The proof
of Corollary II.8.5 applies Theorem II.8.3 to the tube `G ×_H S → M` of the slice, with the cone
structure of `(G ×_H S)/G ≅ S/H` (Proposition II.3.3). In both, a continuous representation is
first made orthogonal (Theorem 0.3.5 of the book, `exists_orthogonal_congr_euclideanSpace`), so
that it acts isometrically.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MulAction Function Metric
open scoped NNReal

namespace TopComb

/-! ### The vertex of an open cone -/

namespace OpenCone

variable {B : Type*} [TopologicalSpace B]

/-- **Neighborhoods of the vertex over a compact base.** For a compact Hausdorff space `B`, every
open set of `C°B` containing the vertex contains the points of radius less than some `ε > 0`. -/
theorem exists_radius_lt_subset [CompactSpace B] [T2Space B] {V : Set (OpenCone B)}
    (hV : IsOpen V) (hv : ∀ b, mk b 0 ∈ V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x, (radius x : ℝ) < ε → x ∈ V := by
  rcases isEmpty_or_nonempty B with hB | hB
  · refine ⟨1, one_pos, fun x _ => ?_⟩
    obtain ⟨b, -, -⟩ := exists_eq_mk x
    exact isEmptyElim b
  obtain ⟨α, hα, hαV⟩ := exists_atMost_subset hV hv
  obtain ⟨b₀, -, hb₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty α.continuous.continuousOn
  refine ⟨α b₀, hα b₀, fun x hx => hαV ?_⟩
  obtain ⟨b, s, rfl⟩ := exists_eq_mk x
  rw [radius_mk] at hx
  exact (mk_mem_atMost fun b => (hα b).le).2 (hx.le.trans (hb₀ (mem_univ b)))

/-- **The vertex of an open cone is not isolated.** -/
theorem not_isOpen_singleton_mk_zero (b : B) : ¬IsOpen ({mk b 0} : Set (OpenCone B)) := by
  intro h
  have hc : Continuous fun s : ℝ≥0 => mk b s :=
    continuous_mk.comp (continuous_const.prodMk continuous_id)
  have h0 : IsOpen ({0} : Set ℝ≥0) := by
    convert h.preimage hc using 1
    ext s
    simp only [mem_singleton_iff, mem_preimage]
    refine ⟨fun hs => by rw [hs], fun hs => ?_⟩
    have := congrArg radius hs
    rwa [radius_mk, radius_mk] at this
  exact not_isOpen_singleton (0 : ℝ≥0) h0

/-- `b ↦ [b, 1]` is an embedding of the base into the open cone. -/
theorem isEmbedding_mk_one [Nonempty B] : IsEmbedding fun b : B => mk b 1 := by
  set j : B → {x : OpenCone B | radius x ≠ 0} := fun b => ⟨mk b 1, by
    rw [mem_ofPred_eq, radius_mk]
    exact one_ne_zero⟩
  have hj : Continuous j :=
    (continuous_mk.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  have hr : Continuous fun x : {x : OpenCone B | radius x ≠ 0} => ray (x : OpenCone B) :=
    continuousOn_iff_continuous_domRestrict.1 continuousOn_ray
  have hinv : LeftInverse (fun x : {x : OpenCone B | radius x ≠ 0} => ray (x : OpenCone B)) j :=
    fun b => ray_mk_of_ne_zero b one_ne_zero
  exact IsEmbedding.subtypeVal.comp (hinv.isEmbedding hr hj)

/-- **The base of a metrizable open cone is metrizable.** -/
theorem metrizableSpace_of_homeomorph [Nonempty B] {Y : Type*} [TopologicalSpace Y]
    [TopologicalSpace.MetrizableSpace Y] (h : OpenCone B ≃ₜ Y) :
    TopologicalSpace.MetrizableSpace B :=
  (h.isEmbedding.comp isEmbedding_mk_one).metrizableSpace

end OpenCone

open OpenCone

/-! ### Linear isometric actions -/

/-- **Linear isometric actions.** An action of `K` on a real normed space `F` commuting with the
scalar multiplication and preserving the norm. -/
structure IsLinearIsometricAction (K F : Type*) [Group K] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [MulAction K F] : Prop where
  smul_real_smul : ∀ (g : K) (r : ℝ) (v : F), g • (r • v) = r • g • v
  norm_smul_eq : ∀ (g : K) (v : F), ‖g • v‖ = ‖v‖

namespace IsLinearIsometricAction

variable {K F : Type*} [Group K] [NormedAddCommGroup F] [NormedSpace ℝ F] [MulAction K F]
  (h : IsLinearIsometricAction K F)

include h

theorem smul_zero (g : K) : g • (0 : F) = 0 := by
  have := h.smul_real_smul g 0 0
  rwa [zero_smul, zero_smul] at this

theorem smul_ne_zero (g : K) {v : F} (hv : v ≠ 0) : g • v ≠ 0 := by
  rw [← norm_ne_zero_iff, h.norm_smul_eq]
  exact norm_ne_zero_iff.2 hv

/-- The unit sphere of `F`, an invariant subset. -/
def sphere : SubMulAction K F where
  carrier := Metric.sphere 0 1
  smul_mem' g v hv :=
    mem_sphere_zero_iff_norm.2 ((h.norm_smul_eq g v).trans (mem_sphere_zero_iff_norm.1 hv))

theorem mem_sphere_iff {v : F} : v ∈ h.sphere ↔ ‖v‖ = 1 :=
  mem_sphere_zero_iff_norm

theorem norm_coe_sphere (s : h.sphere) : ‖(s : F)‖ = 1 :=
  h.mem_sphere_iff.1 s.2

theorem inv_norm_smul_mem_sphere {v : F} (hv : v ≠ 0) : ‖v‖⁻¹ • v ∈ h.sphere := by
  rw [h.mem_sphere_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]

section Proj

variable [Nonempty h.sphere]

open Classical in
/-- The radial projection `v ↦ v/‖v‖` to the unit sphere (an arbitrary value at `0`). -/
def sphereProj (v : F) : h.sphere :=
  if hv : v = 0 then Classical.arbitrary _ else ⟨‖v‖⁻¹ • v, h.inv_norm_smul_mem_sphere hv⟩

theorem coe_sphereProj {v : F} (hv : v ≠ 0) : (h.sphereProj v : F) = ‖v‖⁻¹ • v := by
  rw [sphereProj, dite_eq_right_of_eq_false (eq_false hv)]

theorem norm_smul_sphereProj (v : F) : ‖v‖ • (h.sphereProj v : F) = v := by
  by_cases hv : v = 0
  · rw [hv, norm_zero, zero_smul]
  · rw [h.coe_sphereProj hv, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]

theorem sphereProj_smul (g : K) {v : F} (hv : v ≠ 0) :
    h.sphereProj (g • v) = g • h.sphereProj v := by
  apply Subtype.ext
  rw [SubMulAction.val_smul, h.coe_sphereProj hv, h.coe_sphereProj (h.smul_ne_zero g hv),
    h.smul_real_smul, h.norm_smul_eq]

theorem sphereProj_coe_smul (s : h.sphere) {r : ℝ} (hr : 0 < r) :
    h.sphereProj (r • (s : F)) = s := by
  have hne : r • (s : F) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_smul, h.norm_coe_sphere, mul_one, Real.norm_eq_abs,
      abs_of_pos hr]
    exact hr.ne'
  apply Subtype.ext
  rw [h.coe_sphereProj hne, norm_smul, h.norm_coe_sphere, mul_one, Real.norm_eq_abs,
    abs_of_pos hr, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

theorem continuousAt_sphereProj {v : F} (hv : v ≠ 0) : ContinuousAt h.sphereProj v := by
  rw [IsInducing.subtypeVal.continuousAt_iff]
  have heq : (fun w => ‖w‖⁻¹ • w) =ᶠ[𝓝 v] fun w => (h.sphereProj w : F) :=
    (eventually_ne_nhds hv).mono fun w hw => (h.coe_sphereProj hw).symm
  exact ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hv)).smul
    continuousAt_id).congr heq

/-- The stabilizer of `v/‖v‖` is that of `v`. -/
theorem stabilizer_sphereProj {v : F} (hv : v ≠ 0) :
    stabilizer K (h.sphereProj v) = stabilizer K v := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, ← h.sphereProj_smul g hv]
  refine ⟨fun hg => ?_, fun hg => by rw [hg]⟩
  rw [← h.norm_smul_sphereProj (g • v), hg, h.norm_smul_eq, h.norm_smul_sphereProj]

/-- The map `v ↦ [[v/‖v‖], ‖v‖]` from `F` to the open cone on `S/K`. -/
def coneFun (v : F) : OpenCone (orbitRel.Quotient K h.sphere) :=
  OpenCone.mk (Quotient.mk _ (h.sphereProj v)) ‖v‖₊

theorem radius_coneFun (v : F) : radius (h.coneFun v) = ‖v‖₊ :=
  radius_mk _ _

theorem coneFun_smul (g : K) (v : F) : h.coneFun (g • v) = h.coneFun v := by
  by_cases hv : v = 0
  · rw [hv, h.smul_zero]
  · have hn : ‖g • v‖₊ = ‖v‖₊ := NNReal.eq (h.norm_smul_eq g v)
    rw [coneFun, coneFun, h.sphereProj_smul g hv, hn, quotient_mk_orbitRel_smul]

theorem coneFun_coe_smul (s : h.sphere) (r : ℝ≥0) :
    h.coneFun ((r : ℝ) • (s : F)) = OpenCone.mk (Quotient.mk _ s) r := by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [NNReal.coe_zero, zero_smul, coneFun, nnNorm_zero, OpenCone.mk_zero_eq]
  · have hn : ‖(r : ℝ) • (s : F)‖₊ = r := by
      apply NNReal.eq
      rw [coe_nnNorm, norm_smul, h.norm_coe_sphere, mul_one, Real.norm_eq_abs,
        abs_of_nonneg r.coe_nonneg]
    rw [coneFun, hn, h.sphereProj_coe_smul s (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hr))]

/-- The map `[v] ↦ [[v/‖v‖], ‖v‖]` from `F/K` to the open cone on `S/K`. -/
def coneMap : orbitRel.Quotient K F → OpenCone (orbitRel.Quotient K h.sphere) :=
  Quotient.lift h.coneFun fun a b hab => by
    obtain ⟨g, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 hab)
    exact h.coneFun_smul g b

theorem coneMap_mk (v : F) : h.coneMap (Quotient.mk _ v) = h.coneFun v :=
  rfl

theorem coneMap_bijective : Bijective h.coneMap := by
  refine ⟨fun q q' hq => ?_, fun y => ?_⟩
  · induction q using Quotient.inductionOn with
    | h v =>
    induction q' using Quotient.inductionOn with
    | h w =>
    rw [coneMap_mk, coneMap_mk] at hq
    have hn : ‖v‖₊ = ‖w‖₊ := by rw [← h.radius_coneFun, hq, h.radius_coneFun]
    by_cases hv : v = 0
    · have hw : w = 0 := by
        rw [hv, nnNorm_zero, eq_comm, nnNorm_eq_zero] at hn
        exact hn
      rw [hv, hw]
    have hv' : ‖v‖₊ ≠ 0 := by rwa [ne_eq, nnNorm_eq_zero]
    obtain ⟨hq', -⟩ := (mk_eq_mk_of_ne_zero hv').1 hq
    obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact hq'.symm))
    have hn' : ‖v‖ = ‖w‖ := congrArg NNReal.toReal hn
    have hgv : g • v = w := by
      rw [← h.norm_smul_sphereProj v, h.smul_real_smul, ← SubMulAction.val_smul, hg, hn',
        h.norm_smul_sphereProj]
    exact Quotient.sound (orbitRel_apply.2 (mem_orbit_iff.2 ⟨g⁻¹, by rw [← hgv, inv_smul_smul]⟩))
  · obtain ⟨q, r, rfl⟩ := exists_eq_mk y
    induction q using Quotient.inductionOn with
    | h s => exact ⟨Quotient.mk _ ((r : ℝ) • (s : F)), h.coneFun_coe_smul s r⟩

/-- The bijection `F/K ≃ C°(S/K)`, `[v] ↦ [[v/‖v‖], ‖v‖]`. -/
def coneEquiv : orbitRel.Quotient K F ≃ OpenCone (orbitRel.Quotient K h.sphere) :=
  Equiv.ofBijective h.coneMap h.coneMap_bijective

end Proj

section Topology

variable [TopologicalSpace K] [CompactSpace K] [ContinuousSMul K F] [FiniteDimensional ℝ F]

instance compactSpace_sphere : CompactSpace h.sphere :=
  isCompact_iff_compactSpace.1 (isCompact_sphere (0 : F) 1)

instance t2Space_sphereQuotient : T2Space (orbitRel.Quotient K h.sphere) :=
  t2Space_orbitRel_quotient

/-- The orbit space `S/K` of the unit sphere is metrizable. -/
theorem metrizableSpace_sphereQuotient :
    TopologicalSpace.MetrizableSpace (orbitRel.Quotient K h.sphere) := by
  have : SecondCountableTopology (orbitRel.Quotient K h.sphere) :=
    MulAction.isOpenQuotientMap_quotientMk.secondCountableTopology
  exact TopologicalSpace.metrizableSpace_of_t3_secondCountable _

/-- The orbit space `S/K` of the unit sphere is hereditarily paracompact. -/
theorem hereditarilyParacompact_sphereQuotient :
    HereditarilyParacompact (orbitRel.Quotient K h.sphere) :=
  have := metrizableSpace_sphereQuotient h
  HereditarilyParacompact.of_metrizableSpace

variable [Nonempty h.sphere]

theorem continuous_coneFun : Continuous h.coneFun := by
  refine continuous_iff_continuousAt.2 fun v => ?_
  by_cases hv : v = 0
  · subst hv
    refine fun W hW => ?_
    obtain ⟨V, hVW, hV, hv⟩ := mem_nhds_iff.1 hW
    have hv' : ∀ q, OpenCone.mk q 0 ∈ V := fun q => by
      rw [coneFun, nnNorm_zero] at hv
      rwa [OpenCone.mk_zero_eq q]
    obtain ⟨ε, hε, hεV⟩ := exists_radius_lt_subset hV hv'
    refine mem_map.2 (mem_of_superset (ball_mem_nhds (0 : F) hε) fun w hw => hVW (hεV _ ?_))
    rw [radius_coneFun, coe_nnNorm]
    exact mem_ball_zero_iff.1 hw
  · exact continuous_mk.continuousAt.comp
      ((continuous_quotient_mk'.continuousAt.comp (h.continuousAt_sphereProj hv)).prodMk
        continuous_nnNorm.continuousAt)

omit [CompactSpace K] [FiniteDimensional ℝ F] in
theorem continuous_coneEquiv_symm : Continuous h.coneEquiv.symm := by
  have hP : IsQuotientMap fun p : h.sphere × ℝ≥0 =>
      OpenCone.mk (Quotient.mk (orbitRel K h.sphere) p.1) p.2 :=
    isQuotientMap_mk.comp
      (MulAction.isOpenQuotientMap_quotientMk.prodMap IsOpenQuotientMap.id).isQuotientMap
  refine hP.continuous_iff.2 ((continuous_quotient_mk'.comp
    ((NNReal.continuous_coe.comp continuous_snd).smul
      (continuous_subtype_val.comp continuous_fst))).congr fun p => ?_)
  change Quotient.mk _ ((p.2 : ℝ) • (p.1 : F)) =
    h.coneEquiv.symm (OpenCone.mk (Quotient.mk _ p.1) p.2)
  rw [eq_comm, Equiv.symm_apply_eq]
  exact (h.coneFun_coe_smul p.1 p.2).symm

/-- **A linear isometric action is conical.** The homeomorphism `F/K ≅ C°(S/K)`,
`[v] ↦ [[v/‖v‖], ‖v‖]`, for a compact group `K` acting linearly and isometrically on a
finite-dimensional real normed space `F`, `S` the unit sphere. -/
def coneHomeomorph : orbitRel.Quotient K F ≃ₜ OpenCone (orbitRel.Quotient K h.sphere) where
  toEquiv := h.coneEquiv
  continuous_toFun := h.continuous_coneFun.quotient_lift _
  continuous_invFun := h.continuous_coneEquiv_symm

theorem coneHomeomorph_mk (v : F) :
    h.coneHomeomorph (Quotient.mk _ v) = OpenCone.mk (Quotient.mk _ (h.sphereProj v)) ‖v‖₊ :=
  rfl

/-- **The orbit structure of a linear isometric action is conical** with vertex `0*`, base
`S/K` and the orbit structure of `S/K` as labels. -/
theorem isConicalCollapse_coneHomeomorph :
    IsConicalCollapse K {0} (orbitStructure K) h.coneHomeomorph := by
  refine ⟨h.coneHomeomorph.isQuotientMap, fun v => ?_, fun q q' hq _ =>
    h.coneHomeomorph.injective hq, fun v hv => ?_⟩
  · rw [coneHomeomorph_mk, radius_mk, nnNorm_eq_zero, mem_singleton_iff]
  · have hv' : ‖v‖₊ ≠ 0 := by rwa [ne_eq, nnNorm_eq_zero]
    rw [coneHomeomorph_mk, label_mk_of_ne_zero _ _ hv', orbitStructure_mk, orbitTypeOf,
      orbitTypeOf, h.stabilizer_sphereProj hv]

end Topology

end IsLinearIsometricAction

/-! ### Conical orbit spaces with a single orbit as vertex -/

section Conical

variable {G X B : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [TopologicalSpace B]

/-- **A conical orbit space with vertex an orbit.** If the orbit structure of `X/G` is conical
with vertex `x₀*` and base `(B, tB)`, then `(X/A)/G = X/G`, `A` the orbit of `x₀`, has a conical
structure with vertex `{A}*` and base `(B, tB)`: the inverse of the homeomorphism `C°B ≅ X/G`. -/
theorem isConicalCollapse_of_isConical {tB : B → OrbitType G} {x₀ : X}
    (hX : IsConical (orbitStructure G) tB (Quotient.mk (orbitRel G X) x₀)) :
    ∃ c : orbitRel.Quotient G X → OpenCone B, IsConicalCollapse G (orbit G x₀) tB c := by
  obtain ⟨h, h0, hl⟩ := hX
  have hrad : ∀ x, radius (h.symm (Quotient.mk _ x)) = 0 ↔ x ∈ orbit G x₀ := fun x => by
    obtain ⟨b, s, hbs⟩ := exists_eq_mk (h.symm (Quotient.mk _ x))
    rw [hbs, radius_mk]
    constructor
    · rintro rfl
      have := congrArg h hbs
      rw [h.apply_symm_apply, h0] at this
      exact orbitRel_apply.1 (Quotient.exact this)
    · intro hx
      have : Quotient.mk (orbitRel G X) x = Quotient.mk _ x₀ :=
        Quotient.sound (orbitRel_apply.2 hx)
      rw [this, ← h0 b, h.symm_apply_apply] at hbs
      have := congrArg radius hbs
      rwa [radius_mk, radius_mk, eq_comm] at this
  refine ⟨h.symm, ⟨h.symm.isQuotientMap, hrad, fun q q' hq _ => h.symm.injective hq,
    fun x hx => ?_⟩⟩
  obtain ⟨b, s, hbs⟩ := exists_eq_mk (h.symm (Quotient.mk _ x))
  have hs : s ≠ 0 := fun hs => hx ((hrad x).1 (by rw [hbs, radius_mk, hs]))
  rw [hbs, label_mk_of_ne_zero tB b hs, ← hl b s hs, ← hbs, h.apply_symm_apply,
    orbitStructure_mk]

end Conical

/-- **Metrizable orbit spaces.** The orbit space of a compact group acting on a locally compact,
second countable Hausdorff space is metrizable. -/
theorem metrizableSpace_orbitRel_quotient {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] :
    TopologicalSpace.MetrizableSpace (orbitRel.Quotient G X) := by
  have : T2Space (orbitRel.Quotient G X) := t2Space_orbitRel_quotient
  have : LocallyCompactSpace (orbitRel.Quotient G X) :=
    (locallyCompactSpace_iff_orbitRel_quotient (G := G)).1 inferInstance
  have : SecondCountableTopology (orbitRel.Quotient G X) :=
    MulAction.isOpenQuotientMap_quotientMk.secondCountableTopology
  exact TopologicalSpace.metrizableSpace_of_t3_secondCountable _

/-! ### Balls -/

section Ball

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The homeomorphism `w ↦ r (1 + ‖w‖²)^(-1/2) w` of `F` onto the ball of radius `r`. -/
def ballMap (r : ℝ) (w : F) : F :=
  r • (Homeomorph.unitBall w : F)

theorem ballMap_apply (r : ℝ) (w : F) : ballMap r w = (r * (√(1 + ‖w‖ ^ 2))⁻¹) • w := by
  rw [ballMap, Homeomorph.unitBall_apply_coe, OpenPartialHomeomorph.univUnitBall_apply,
    smul_smul]

theorem ballMap_zero (r : ℝ) : ballMap r (0 : F) = 0 := by
  rw [ballMap_apply, smul_zero]

theorem isOpenEmbedding_ballMap {r : ℝ} (hr : 0 < r) : IsOpenEmbedding (ballMap (F := F) r) :=
  (Homeomorph.smulOfNeZero r hr.ne').isOpenEmbedding.comp
    (isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding)

theorem ballMap_mem_ball {r : ℝ} (hr : 0 < r) (w : F) : ballMap r w ∈ ball (0 : F) r := by
  have h1 : (Homeomorph.unitBall w : F) ∈ ball (0 : F) 1 := (Homeomorph.unitBall w).2
  rw [mem_ball_zero_iff] at h1 ⊢
  rw [ballMap, norm_smul, Real.norm_of_nonneg hr.le]
  exact mul_lt_of_lt_one_right hr h1

theorem IsLinearIsometricAction.ballMap_smul {K : Type*} [Group K] [MulAction K F]
    (h : IsLinearIsometricAction K F) (r : ℝ) (g : K) (w : F) :
    ballMap r (g • w) = g • ballMap r w := by
  rw [ballMap_apply, ballMap_apply, h.smul_real_smul, h.norm_smul_eq]

end Ball

/-! ### Theorem II.8.4 -/

section Chart

variable {G M F : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [TopologicalSpace M] [MulAction G M] [ContinuousSMul G M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MulAction G F]
  [ContinuousSMul G F]

/-- **Corollary II.8.4 for a linear isometric chart** (Bredon, *Introduction to Compact
Transformation Groups*, p. 103). Let `G` be a compact Lie group acting on `M`, let `x₀` be a
stationary point and let the orbit structure of `M/G` be conical with vertex `x₀*` and a
paracompact Hausdorff base. If an invariant open neighborhood `U` of `x₀` has an equivariant open
embedding `φ : U → F` with `φ(x₀) = 0`, `G` acting linearly and isometrically on `F`, then `M` is
equivalent to `F`, by an equivalence taking `0` to `x₀`. -/
theorem exists_equivariantHomeomorph_of_isConical_of_chart
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (h : IsLinearIsometricAction G F)
    {x₀ : M} (hx₀ : ∀ g : G, g • x₀ = x₀) {B : Type*} [TopologicalSpace B] [ParacompactSpace B]
    [T2Space B] {tB : B → OrbitType G}
    (hM : IsConical (orbitStructure G) tB (Quotient.mk (orbitRel G M) x₀))
    (U : SubMulAction G M) (hU : IsOpen (U : Set M)) (hx₀U : x₀ ∈ U) {φ : U → F}
    (hφ : IsOpenEmbedding φ) (hφG : ∀ (g : G) u, φ (g • u) = g • φ u)
    (hφ₀ : φ ⟨x₀, hx₀U⟩ = 0) :
    ∃ Φ : EquivariantHomeomorph G F M, Φ 0 = x₀ := by
  have := hG.isTopologicalGroup
  have horb : orbit G x₀ = {x₀} := by
    ext x
    simp only [mem_orbit_iff, hx₀, mem_singleton_iff, exists_const, eq_comm]
  rcases subsingleton_or_nontrivial F with hF | hF
  · -- a point is not conical
    exfalso
    have hU₀ : (U : Set M) = {x₀} := by
      refine eq_singleton_iff_unique_mem.2 ⟨hx₀U, fun x hx => ?_⟩
      have := hφ.injective (Subsingleton.elim (φ ⟨x, hx⟩) (φ ⟨x₀, hx₀U⟩))
      exact congrArg Subtype.val this
    have hopen : IsOpen {Quotient.mk (orbitRel G M) x₀} := by
      rw [← image_singleton]
      exact MulAction.isOpenQuotientMap_quotientMk.isOpenMap _ (hU₀ ▸ hU)
    obtain ⟨h, h0, -⟩ := hM
    obtain ⟨b, -, -⟩ := exists_eq_mk (h.symm (Quotient.mk _ x₀))
    have hpre : h ⁻¹' {Quotient.mk (orbitRel G M) x₀} = {mk b 0} := by
      ext y
      rw [mem_preimage, mem_singleton_iff, mem_singleton_iff, ← h0 b, h.injective.eq_iff]
    exact not_isOpen_singleton_mk_zero b (hpre ▸ hopen.preimage h.continuous)
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  have : Nonempty h.sphere := ⟨⟨_, h.inv_norm_smul_mem_sphere hv⟩⟩
  obtain ⟨c, hc⟩ := isConicalCollapse_of_isConical hM
  -- the ball of radius `r` about `0` lies in the image of `φ`
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hφ.isOpen_range 0 ⟨_, hφ₀⟩
  have hψ : ∀ w, ∃ u, φ u = ballMap r w := fun w => hball (ballMap_mem_ball hr w)
  choose ψ hψ using hψ
  have hψc : Continuous ψ := by
    rw [hφ.isInducing.continuous_iff]
    exact (continuous_congr hψ).2 (isOpenEmbedding_ballMap hr).continuous
  have hψi : Injective ψ := fun w w' hw => (isOpenEmbedding_ballMap hr).injective (by
    rw [← hψ, ← hψ, hw])
  have hψG : ∀ (g : G) w, ψ (g • w) = g • ψ w := fun g w => hφ.injective (by
    rw [hψ, hφG, hψ, h.ballMap_smul])
  have hψ0 : ψ 0 = ⟨x₀, hx₀U⟩ := hφ.injective (by rw [hψ, ballMap_zero, hφ₀])
  set ι : F → M := fun w => (ψ w : M)
  have hιi : Injective ι := fun w w' hw => hψi (Subtype.ext hw)
  have hι : IsOpenEmbedding ι := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_subtype_val.comp hψc) hιi fun O hO => ?_
    have himage : ψ '' O = φ ⁻¹' (ballMap r '' O) := by
      ext u
      refine ⟨?_, fun ⟨w, hw, hwu⟩ => ⟨w, hw, hφ.injective (by rw [hψ, hwu])⟩⟩
      rintro ⟨w, hw, rfl⟩
      exact ⟨w, hw, (hψ w).symm⟩
    have : ι '' O = Subtype.val '' (ψ '' O) := by rw [image_image]
    rw [this, himage]
    exact hU.isOpenMap_subtype_val _
      (((isOpenEmbedding_ballMap hr).isOpenMap O hO).preimage hφ.continuous)
  have hιG : ∀ (g : G) w, ι (g • w) = g • ι w := fun g w => by
    simp only [ι, hψG, SubMulAction.val_smul]
  have hι0 : ι 0 = x₀ := by simp only [ι, hψ0]
  have hpre : ι ⁻¹' orbit G x₀ = {0} := by
    ext w
    rw [mem_preimage, horb, mem_singleton_iff, mem_singleton_iff, ← hι0, hιi.eq_iff]
  have hcZ : IsConicalCollapse G (ι ⁻¹' orbit G x₀) (orbitStructure G) h.coneHomeomorph := by
    rw [hpre]
    exact h.isConicalCollapse_coneHomeomorph
  obtain ⟨Φ, V, -, hV, hΦV⟩ := exists_equivariantHomeomorph_of_isConicalCollapse hG
    h.hereditarilyParacompact_sphereQuotient hc hι hιG
    (by rw [horb, singleton_subset_iff]; exact ⟨0, hι0⟩) hcZ
  refine ⟨Φ, ?_⟩
  rw [hΦV 0 (hV (by rw [hpre]; rfl)), hι0]

end Chart

/-! ### Conical spaces -/

section IsConical

variable {Y B α : Type*} [TopologicalSpace Y] [TopologicalSpace B] {tY : Y → α} {tB : B → α}
  {y₀ : Y}

/-- **The vertex of a conical space is not isolated.** -/
theorem IsConical.not_isOpen_singleton (hY : IsConical tY tB y₀) : ¬IsOpen {y₀} := by
  obtain ⟨h, h0, -⟩ := hY
  obtain ⟨b, -, -⟩ := exists_eq_mk (h.symm y₀)
  have hpre : h ⁻¹' {y₀} = {mk b 0} := by
    ext y
    rw [mem_preimage, mem_singleton_iff, mem_singleton_iff, ← h0 b, h.injective.eq_iff]
  exact fun hopen => not_isOpen_singleton_mk_zero b (hpre ▸ hopen.preimage h.continuous)

/-- **The base of a metrizable conical space is metrizable.** -/
theorem IsConical.metrizableSpace [TopologicalSpace.MetrizableSpace Y]
    (hY : IsConical tY tB y₀) : TopologicalSpace.MetrizableSpace B := by
  obtain ⟨h, -, -⟩ := hY
  obtain ⟨b, -, -⟩ := exists_eq_mk (h.symm y₀)
  have : Nonempty B := ⟨b⟩
  exact metrizableSpace_of_homeomorph h

end IsConical

/-! ### Orthogonal forms of representations -/

section Conj

open scoped InnerProductSpace

variable {K E F : Type*} [Group K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **The action conjugate to a representation.** The action `g w = e(π(g)(e⁻¹ w))` of `K` on
`F` for a representation `π` of `K` on `E` and a linear isomorphism `e : E ≃ F`. It is a
definition, to be used through `letI`. -/
abbrev conjMulAction (π : ContRepresentation ℝ K E) (e : E ≃L[ℝ] F) : MulAction K F where
  smul g w := e (π g (e.symm w))
  one_smul w := by
    change e (π 1 (e.symm w)) = w
    rw [map_one, one_apply_eq_self, ContinuousLinearEquiv.apply_symm_apply]
  mul_smul g g' w := by
    change e (π (g * g') (e.symm w)) = e (π g (e.symm (e (π g' (e.symm w)))))
    rw [map_mul, ContinuousLinearEquiv.symm_apply_apply, mul_apply_eq_comp]

theorem conjMulAction_smul (π : ContRepresentation ℝ K E) (e : E ≃L[ℝ] F) (g : K) (w : F) :
    letI := conjMulAction π e
    g • w = e (π g (e.symm w)) :=
  rfl

/-- The conjugate action of a continuous representation is continuous. -/
theorem continuousSMul_conjMulAction [TopologicalSpace K] (π : ContRepresentation ℝ K E)
    (hπ : Continuous π) (e : E ≃L[ℝ] F) :
    letI := conjMulAction π e
    ContinuousSMul K F :=
  letI := conjMulAction π e
  ⟨e.continuous.comp ((hπ.comp continuous_fst).clm_apply
    (e.symm.continuous.comp continuous_snd))⟩

/-- The conjugate action is linear, and isometric when every `e π(g) e⁻¹` is orthogonal. -/
theorem isLinearIsometricAction_conjMulAction (π : ContRepresentation ℝ K E) (e : E ≃L[ℝ] F)
    (he : ∀ (g : K) (v w : F), ⟪e (π g (e.symm v)), e (π g (e.symm w))⟫_ℝ = ⟪v, w⟫_ℝ) :
    letI := conjMulAction π e
    IsLinearIsometricAction K F := by
  let := conjMulAction π e
  refine ⟨fun g r w => ?_, fun g w => ?_⟩
  · change e (π g (e.symm (r • w))) = r • e (π g (e.symm w))
    rw [map_smul, map_smul, map_smul]
  · have := he g w w
    rw [← conjMulAction_smul, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

/-- A map `φ` with `φ(g u) = π(g) φ(u)`, centred at a point `u₀` fixed by `K` and composed with
`e`, is equivariant for the conjugate action. -/
theorem conjMulAction_smul_centre {U : Type*} [MulAction K U] (π : ContRepresentation ℝ K E)
    (e : E ≃L[ℝ] F) {φ : U → E} (hφ : ∀ (g : K) u, φ (g • u) = π g (φ u)) {u₀ : U}
    (hu₀ : ∀ g : K, g • u₀ = u₀) (g : K) (u : U) :
    letI := conjMulAction π e
    e (φ (g • u) - φ u₀) = g • e (φ u - φ u₀) := by
  have hp : π g (φ u₀) = φ u₀ := by rw [← hφ, hu₀]
  rw [conjMulAction_smul, ContinuousLinearEquiv.symm_apply_apply, map_sub (π g), hφ, hp]

end Conj

/-! ### Corollaries II.8.4 and II.8.5 -/

section Representation

variable {G M E : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [TopologicalSpace M] [MulAction G M] [ContinuousSMul G M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Corollary II.8.4** (Bredon, *Introduction to Compact Transformation Groups*, p. 103), for a
locally compact, second countable Hausdorff `G`-space `M`. Let `G` be a compact Lie group, `x₀`
a stationary point of `M` and let the orbit structure of `M/G` be conical with vertex `x₀*`. If
an invariant open neighborhood `U` of `x₀` has an open embedding `φ : U → E` into a
finite-dimensional real normed space with `φ(g u) = π(g) φ(u)` for a continuous representation
`π` of `G` on `E`, then `M` is equivalent to `E` with the linear action `π`, by an equivalence
taking `x₀` to `0`. -/
theorem exists_homeomorph_of_isConical_of_contRepresentation
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [LocallyCompactSpace M]
    [SecondCountableTopology M] (π : ContRepresentation ℝ G E) (hπ : Continuous π) {x₀ : M}
    (hx₀ : ∀ g : G, g • x₀ = x₀) {B : Type*} [TopologicalSpace B] {tB : B → OrbitType G}
    (hM : IsConical (orbitStructure G) tB (Quotient.mk (orbitRel G M) x₀))
    (U : SubMulAction G M) (hU : IsOpen (U : Set M)) (hx₀U : x₀ ∈ U) {φ : U → E}
    (hφ : IsOpenEmbedding φ) (hφG : ∀ (g : G) u, φ (g • u) = π g (φ u)) :
    ∃ Ψ : M ≃ₜ E, (∀ (g : G) x, Ψ (g • x) = π g (Ψ x)) ∧ Ψ x₀ = 0 := by
  have := hG.isTopologicalGroup
  have : TopologicalSpace.MetrizableSpace (orbitRel.Quotient G M) :=
    metrizableSpace_orbitRel_quotient
  have := hM.metrizableSpace
  have : ParacompactSpace B := HereditarilyParacompact.of_metrizableSpace.paracompactSpace
  -- an orthogonal form of `π`
  obtain ⟨e, he⟩ := exists_orthogonal_congr_euclideanSpace π hπ
  let := conjMulAction π e
  have := continuousSMul_conjMulAction π hπ e
  have hlin := isLinearIsometricAction_conjMulAction π e he
  -- the chart, centred at `x₀`
  have hu₀ : ∀ g : G, g • (⟨x₀, hx₀U⟩ : U) = ⟨x₀, hx₀U⟩ := fun g => Subtype.ext (hx₀ g)
  have hφ' : IsOpenEmbedding fun u => e (φ u - φ ⟨x₀, hx₀U⟩) :=
    e.toHomeomorph.isOpenEmbedding.comp
      ((Homeomorph.subRight (φ ⟨x₀, hx₀U⟩)).isOpenEmbedding.comp hφ)
  obtain ⟨Φ, hΦ⟩ := exists_equivariantHomeomorph_of_isConical_of_chart hG hlin hx₀ hM U hU
    hx₀U hφ' (conjMulAction_smul_centre π e hφG hu₀) (by rw [sub_self, map_zero])
  refine ⟨Φ.symm.toHomeomorph.trans e.symm.toHomeomorph, fun g x => ?_, ?_⟩
  · simp only [Homeomorph.trans_apply, EquivariantHomeomorph.toHomeomorph_apply,
      EquivariantHomeomorph.map_smul, ContinuousLinearEquiv.coe_toHomeomorph,
      conjMulAction_smul, ContinuousLinearEquiv.symm_apply_apply]
  · simp only [Homeomorph.trans_apply, EquivariantHomeomorph.toHomeomorph_apply,
      ContinuousLinearEquiv.coe_toHomeomorph]
    rw [← hΦ, EquivariantHomeomorph.symm_apply_apply, map_zero]

local notation "𝔼" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

set_option hygiene false in
local notation "H₀" => stabilizer G x₀

/-- **Corollary II.8.5** (Bredon, *Introduction to Compact Transformation Groups*, p. 103), for a
locally compact, second countable Hausdorff `G`-space `M`. Let `G` be a compact Lie group and let
the orbit structure of `M/G` be conical with vertex `x₀*`. If there is a slice `S` at `x₀`
homeomorphic to a finite-dimensional real normed space `E` by a homeomorphism `ψ` with
`ψ(h s) = π(h) ψ(s)` for a continuous representation `π` of `H = G_{x₀}` on `E`, then `M` is
equivalent, as a `G`-space, to `G ×_H S`. -/
theorem nonempty_equivariantHomeomorph_twistedProduct_of_isConical
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [LocallyCompactSpace M]
    [SecondCountableTopology M] {x₀ : M} {B : Type*} [TopologicalSpace B]
    {tB : B → OrbitType G}
    (hM : IsConical (orbitStructure G) tB (Quotient.mk (orbitRel G M) x₀))
    (S : SubMulAction (stabilizer G x₀) M) (hS : IsSlice G x₀ (S : Set M))
    (π : ContRepresentation ℝ (stabilizer G x₀) E) (hπ : Continuous π) (ψ : S ≃ₜ E)
    (hψ : ∀ (h : stabilizer G x₀) s, ψ (h • s) = π h (ψ s)) :
    Nonempty (EquivariantHomeomorph G (TwistedProduct (stabilizer G x₀) S) M) := by
  have := hG.isTopologicalGroup
  have : CompactSpace H₀ := isCompact_iff_compactSpace.1
    (TauCeti.isClosed_stabilizer (x := x₀) (continuous_id.smul continuous_const)).isCompact
  have : TopologicalSpace.MetrizableSpace (orbitRel.Quotient G M) :=
    metrizableSpace_orbitRel_quotient
  have := hM.metrizableSpace
  have : ParacompactSpace B := HereditarilyParacompact.of_metrizableSpace.paracompactSpace
  have hx₀S : x₀ ∈ S := hS.1
  have htube := IsSlice.isTube S hS
  -- the only point of the slice in the orbit of `x₀` is `x₀`
  have hSorb : ∀ s : S, (s : M) ∈ orbit G x₀ → s = ⟨x₀, hx₀S⟩ := fun s hs => by
    obtain ⟨g, hg⟩ := mem_orbit_iff.1 hs
    have hgH : g ∈ H₀ := hS.mem_stabilizer hx₀S (by rw [hg]; exact s.2)
    exact Subtype.ext (by rw [← hg, mem_stabilizer_iff.1 hgH])
  -- an orthogonal form of `π`
  obtain ⟨e, he⟩ := exists_orthogonal_congr_euclideanSpace π hπ
  let := conjMulAction π e
  have := continuousSMul_conjMulAction π hπ e
  have hlin := isLinearIsometricAction_conjMulAction π e he
  -- the slice as `𝔼`, centred at `x₀`
  have hu₀ : ∀ h : H₀, h • (⟨x₀, hx₀S⟩ : S) = ⟨x₀, hx₀S⟩ := fun h =>
    Subtype.ext (mem_stabilizer_iff.1 h.2)
  set θ : S ≃ₜ 𝔼 := (ψ.trans (Homeomorph.subRight (ψ ⟨x₀, hx₀S⟩))).trans e.toHomeomorph
  have hθ : ∀ (h : H₀) s, θ (h • s) = h • θ s := conjMulAction_smul_centre π e hψ hu₀
  have hθ0 : θ ⟨x₀, hx₀S⟩ = 0 := by
    change e (ψ ⟨x₀, hx₀S⟩ - ψ ⟨x₀, hx₀S⟩) = 0
    rw [sub_self, map_zero]
  have hθs : ∀ (h : H₀) w, θ.symm (h • w) = h • θ.symm w := fun h w => by
    rw [θ.symm_apply_eq, hθ, θ.apply_symm_apply]
  rcases subsingleton_or_nontrivial 𝔼 with hF | hF
  · -- a point is not conical
    exfalso
    have hrange : range (TwistedProduct.twistedSMul S) = orbit G x₀ := by
      refine subset_antisymm ?_ htube.subset_range
      rintro _ ⟨z, rfl⟩
      obtain ⟨g, s, rfl⟩ := TwistedProduct.mk_surjective z
      rw [TwistedProduct.twistedSMul_mk, θ.injective (Subsingleton.elim (θ s) (θ ⟨x₀, hx₀S⟩))]
      exact mem_orbit _ g
    have himage : Quotient.mk (orbitRel G M) '' orbit G x₀ = {Quotient.mk _ x₀} := by
      ext q
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact mem_singleton_iff.2 (Quotient.sound (orbitRel_apply.2 hx))
      · rintro rfl
        exact ⟨x₀, mem_orbit_self x₀, rfl⟩
    refine hM.not_isOpen_singleton ?_
    rw [← himage, ← hrange]
    exact MulAction.isOpenQuotientMap_quotientMk.isOpenMap _ htube.isOpenEmbedding.isOpen_range
  obtain ⟨v, hv⟩ := exists_ne (0 : 𝔼)
  have : Nonempty hlin.sphere := ⟨⟨_, hlin.inv_norm_smul_mem_sphere hv⟩⟩
  obtain ⟨c, hc⟩ := isConicalCollapse_of_isConical hM
  -- the twisted product `G ×_H 𝔼` and its equivariant open embedding `ι` in `M`
  set Θ : TwistedProduct H₀ 𝔼 ≃ₜ TwistedProduct H₀ S := TwistedProduct.mapHomeomorph θ.symm hθs
  have hΘ : ∀ g w, Θ (TwistedProduct.mk g w) = TwistedProduct.mk g (θ.symm w) := fun g w =>
    TwistedProduct.mapHomeomorph_mk _ _ g w
  have hΘG : ∀ (g : G) z, Θ (g • z) = g • Θ z := fun g z => by
    induction z using TwistedProduct.ind with
    | hp g' w => rw [TwistedProduct.smul_mk, hΘ, hΘ, TwistedProduct.smul_mk]
  set ι : TwistedProduct H₀ 𝔼 → M := TwistedProduct.twistedSMul S ∘ Θ
  have hι : IsOpenEmbedding ι := htube.isOpenEmbedding.comp Θ.isOpenEmbedding
  have hιG : ∀ (g : G) z, ι (g • z) = g • ι z := fun g z => by
    simp only [ι, comp_apply, hΘG, TwistedProduct.twistedSMul_smul]
  have : T2Space (TwistedProduct H₀ 𝔼) := hι.isEmbedding.t2Space
  have hιmk : ∀ g w, ι (TwistedProduct.mk g w) = g • (θ.symm w : M) := fun g w => by
    simp only [ι, comp_apply, hΘ, TwistedProduct.twistedSMul_mk]
  have hAι : orbit G x₀ ⊆ range ι := by
    rw [Θ.surjective.range_comp]
    exact htube.subset_range
  have hpre : ∀ g w, ι (TwistedProduct.mk g w) ∈ orbit G x₀ ↔ w = 0 := fun g w => by
    rw [hιmk, ← orbit_eq_iff, orbit_smul, orbit_eq_iff]
    constructor
    · intro hw
      rw [← hθ0, ← θ.apply_symm_apply w, hSorb _ hw]
    · rintro rfl
      rw [← hθ0, θ.symm_apply_apply]
      exact mem_orbit_self x₀
  -- the conical structure of `(G ×_H 𝔼)/G ≅ 𝔼/H₀`
  set κ : orbitRel.Quotient G (TwistedProduct H₀ 𝔼) ≃ₜ
      OpenCone (orbitRel.Quotient H₀ hlin.sphere) :=
    (TwistedProduct.orbitQuotientHomeomorph (H := H₀) (A := 𝔼)).symm.trans hlin.coneHomeomorph
  have hκ : ∀ g w, κ (Quotient.mk _ (TwistedProduct.mk g w)) =
      mk (Quotient.mk _ (hlin.sphereProj w)) ‖w‖₊ := fun g w => by
    have h1 : (Quotient.mk _ (TwistedProduct.mk g w : TwistedProduct H₀ 𝔼) :
        orbitRel.Quotient G (TwistedProduct H₀ 𝔼)) =
        TwistedProduct.orbitQuotientHomeomorph (Quotient.mk _ w) := by
      rw [TwistedProduct.orbitQuotientHomeomorph_mk, TwistedProduct.mk_eq_smul_mk_one,
        quotient_mk_orbitRel_smul]
    rw [Homeomorph.trans_apply, h1, Homeomorph.symm_apply_apply, hlin.coneHomeomorph_mk]
  set tD : orbitRel.Quotient H₀ hlin.sphere → OrbitType G :=
    Quotient.lift (fun s => orbitTypeOf G (TwistedProduct.mk 1 (s : 𝔼) : TwistedProduct H₀ 𝔼))
      fun a b hab => by
        obtain ⟨k, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 hab)
        simp only [SubMulAction.val_smul, TwistedProduct.mk_one_smul, orbitTypeOf_smul]
  have hstab : ∀ w : 𝔼, w ≠ 0 →
      orbitTypeOf G (TwistedProduct.mk 1 w : TwistedProduct H₀ 𝔼) =
        orbitTypeOf G (TwistedProduct.mk 1 (hlin.sphereProj w : 𝔼) : TwistedProduct H₀ 𝔼) :=
    fun w hw => by
      have : stabilizer H₀ w = stabilizer H₀ (hlin.sphereProj w : 𝔼) := by
        rw [← hlin.stabilizer_sphereProj hw]
        ext k
        rw [mem_stabilizer_iff, mem_stabilizer_iff, Subtype.ext_iff, SubMulAction.val_smul]
      rw [orbitTypeOf, orbitTypeOf, TwistedProduct.stabilizer_mk_one,
        TwistedProduct.stabilizer_mk_one, this]
  have hcZ : IsConicalCollapse G (ι ⁻¹' orbit G x₀) tD κ := by
    refine ⟨κ.isQuotientMap, fun z => ?_, fun q q' hq _ => κ.injective hq, fun z hz => ?_⟩
    · obtain ⟨g, w, rfl⟩ := TwistedProduct.mk_surjective z
      rw [hκ, radius_mk, nnNorm_eq_zero, mem_preimage, hpre]
    · obtain ⟨g, w, rfl⟩ := TwistedProduct.mk_surjective z
      have hw : w ≠ 0 := fun hw => hz ((hpre g w).2 hw)
      have hw' : ‖w‖₊ ≠ 0 := by rwa [ne_eq, nnNorm_eq_zero]
      rw [hκ, label_mk_of_ne_zero _ _ hw', TwistedProduct.mk_eq_smul_mk_one, orbitTypeOf_smul,
        hstab w hw]
      rfl
  obtain ⟨Φ, -⟩ := exists_equivariantHomeomorph_of_isConicalCollapse hG
    hlin.hereditarilyParacompact_sphereQuotient hc hι hιG hAι hcZ
  have hΘs : ∀ (g : G) z, Θ.symm (g • z) = g • Θ.symm z := fun g z => by
    rw [Θ.symm_apply_eq, hΘG, Θ.apply_symm_apply]
  exact ⟨⟨Θ.symm.trans Φ.toHomeomorph, fun g z => by
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hΘs,
      EquivariantHomeomorph.toHomeomorph_apply, EquivariantHomeomorph.toHomeomorph_apply,
      Φ.map_smul]⟩⟩
end Representation

end TopComb
