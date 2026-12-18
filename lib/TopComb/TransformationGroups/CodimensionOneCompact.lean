module

public import TopComb.TransformationGroups.MappingCylinderAction
public import TopComb.TransformationGroups.CodimensionOneSection

/-!
# Compact manifolds with orbits of codimension one

Theorem IV.8.2 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 206, for a compact Lie group `G` acting locally smoothly on a compact space `X` whose
principal orbits have codimension one: if some orbit is not principal, then `X/G` is an arc with
exactly the two end points nonprincipal, and `X` is the union of the two mapping cylinders of
`G/H → G/Kᵢ`, glued along the face `G/H`.

## Main results

* `TopComb.sweep`, `TopComb.exists_equivariantHomeomorph_sweep`: a path `τ : I → X` meeting each
  orbit at most once, with isotropy group `H` before its end point and `K ⊇ H` at its end point,
  sweeps out a closed invariant set `G τ(I)` equivalent to the mapping cylinder of
  `G/H → G/K`;
* `TopComb.exists_section_codimOne_arc`: if `X/G` is an arc with nonprincipal end points, the
  orbit map has a cross section with isotropy group exactly `H` over the interior of the arc and
  containing `H` at the end points (rays in linear slices at the two ends, a section of the
  principal part in between, and a translation of the second ray by an element of `N(H)`);
* `TopComb.codimOne_compact_mappingCylinders`: the second case of Theorem IV.8.2.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function unitInterval TauCeti TauCeti.MappingCylinder
open scoped NNReal

namespace TopComb

/-! ### The set swept out by a path -/

section Sweep

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- The invariant set `G τ(I)` swept out by a path `τ`. -/
def sweep (τ : C(I, X)) : SubMulAction G X where
  carrier := {x | ∃ (g : G) (t : I), g • τ t = x}
  smul_mem' g := by
    rintro _ ⟨g', t, rfl⟩
    exact ⟨g * g', t, mul_smul _ _ _⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X] in
theorem mem_sweep {τ : C(I, X)} {x : X} : x ∈ sweep (G := G) τ ↔ ∃ (g : G) (t : I), g • τ t = x :=
  Iff.rfl

omit [IsTopologicalGroup G] in
/-- The swept set of a path is closed. -/
theorem isClosed_sweep [CompactSpace G] [T2Space X] (τ : C(I, X)) :
    IsClosed (sweep (G := G) τ : Set X) := by
  have : (sweep (G := G) τ : Set X) = range fun p : G × I => p.1 • τ p.2 := by
    ext x
    simp [mem_sweep]
  rw [this]
  exact (isCompact_range (continuous_fst.smul (τ.continuous.comp continuous_snd))).isClosed

variable {H K : Subgroup G} (hHK : H ≤ K) (τ : C(I, X))
  (hτ : ∀ t, H ≤ stabilizer G (τ t)) (hτK : stabilizer G (τ 1) = K)

include hτ in
/-- The map `(t, g H) ↦ g τ(t)`. -/
def sweepCyl (p : I × G ⧸ H) : X :=
  Quotient.liftOn' p.2 (fun g => g • τ p.1) fun g g' hgg' => by
    have : g⁻¹ * g' ∈ H := QuotientGroup.leftRel_apply.1 hgg'
    change g • τ p.1 = g' • τ p.1
    rw [← mul_inv_cancel_left g g', mul_smul, hτ p.1 this]

include hτK in
/-- The map `g K ↦ g τ(1)`. -/
def sweepBase (q : G ⧸ K) : X :=
  Quotient.liftOn' q (fun g => g • τ 1) fun g g' hgg' => by
    have : g⁻¹ * g' ∈ stabilizer G (τ 1) := hτK ▸ QuotientGroup.leftRel_apply.1 hgg'
    change g • τ 1 = g' • τ 1
    rw [← mul_inv_cancel_left g g', mul_smul, this]

theorem continuous_sweepCyl : Continuous (sweepCyl τ hτ) := by
  have hq : IsQuotientMap (Prod.map id ((↑) : G → G ⧸ H) : I × G → I × G ⧸ H) :=
    (IsOpenQuotientMap.id.prodMap QuotientGroup.isOpenQuotientMap_mk).isQuotientMap
  rw [hq.continuous_iff]
  exact continuous_snd.smul (τ.continuous.comp continuous_fst)

omit [IsTopologicalGroup G] in
theorem continuous_sweepBase : Continuous (sweepBase τ hτK) := by
  rw [(QuotientGroup.isQuotientMap_mk K).continuous_iff]
  exact continuous_id.smul continuous_const

/-- The map `[t, g H] ↦ g τ(t)` from the mapping cylinder of `G ⧸ H → G ⧸ K` to `X`. -/
def sweepMap : C(TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap, X) :=
  lift ⟨sweepCyl τ hτ, continuous_sweepCyl τ hτ⟩ ⟨sweepBase τ hτK, continuous_sweepBase τ hτK⟩
    fun q => by
      induction q using QuotientGroup.induction_on with
      | H g => rfl

@[simp]
theorem sweepMap_mkCyl (t : I) (g : G) :
    sweepMap hHK τ hτ hτK (mkCyl (cosetProjection hHK).toContinuousMap (t, (g : G ⧸ H))) =
      g • τ t :=
  lift_mkCyl _ _

theorem sweepMap_smul (g : G) (m : TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap) :
    sweepMap hHK τ hτ hτK (g • m) = g • sweepMap hHK τ hτ hτK m := by
  obtain ⟨t, g', rfl⟩ := exists_mkCyl_eq hHK m
  rw [MappingCylinder.smul_mkCyl, MulAction.Quotient.smul_mk, smul_eq_mul, sweepMap_mkCyl,
    sweepMap_mkCyl, mul_smul]

theorem sweepMap_injective
    (hinj : ∀ s t, Quotient.mk (orbitRel G X) (τ s) = Quotient.mk (orbitRel G X) (τ t) → s = t)
    (hτH : ∀ t, t ≠ 1 → stabilizer G (τ t) = H) :
    Injective (sweepMap hHK τ hτ hτK) := by
  intro m m' hmm
  obtain ⟨s, g, rfl⟩ := exists_mkCyl_eq hHK m
  obtain ⟨t, g', rfl⟩ := exists_mkCyl_eq hHK m'
  rw [sweepMap_mkCyl, sweepMap_mkCyl] at hmm
  have hst : s = t := hinj s t (Quotient.sound ⟨g⁻¹ * g', by
    change (g⁻¹ * g') • τ t = τ s
    rw [mul_smul, ← hmm, inv_smul_smul]⟩)
  subst hst
  have hgg : g⁻¹ * g' ∈ stabilizer G (τ s) := by
    rw [mem_stabilizer_iff, mul_smul, ← hmm, inv_smul_smul]
  by_cases hs : s = 1
  · subst hs
    rw [mkCyl_one, mkCyl_one]
    congr 1
    exact QuotientGroup.eq.2 (hτK ▸ hgg)
  · congr 2
    exact QuotientGroup.eq.2 (hτH s hs ▸ hgg)

theorem range_sweepMap : range (sweepMap hHK τ hτ hτK) = (sweep (G := G) τ : Set X) := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨m, rfl⟩
    obtain ⟨t, g, rfl⟩ := exists_mkCyl_eq hHK m
    exact ⟨g, t, (sweepMap_mkCyl hHK τ hτ hτK t g).symm⟩
  · rintro ⟨g, t, rfl⟩
    exact ⟨_, sweepMap_mkCyl hHK τ hτ hτK t g⟩

include hHK in
/-- **The set swept out by a path is a mapping cylinder.** Let `τ : I → X` be a path in a
Hausdorff `G`-space, `G` compact, meeting each orbit at most once, with `G_{τ(t)} = H` for `t < 1`
and `G_{τ(1)} = K ⊇ H`. Then `[t, g H] ↦ g τ(t)` is an equivariant homeomorphism from the mapping
cylinder of `G ⧸ H → G ⧸ K` onto `G τ(I)`. -/
theorem exists_equivariantHomeomorph_sweep [CompactSpace G] [T2Space X]
    (hinj : ∀ s t, Quotient.mk (orbitRel G X) (τ s) = Quotient.mk (orbitRel G X) (τ t) → s = t)
    (hτH : ∀ t, t ≠ 1 → stabilizer G (τ t) = H) (hτK : stabilizer G (τ 1) = K) :
    ∃ Θ : EquivariantHomeomorph G (TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap)
        (sweep (G := G) τ),
      ∀ (t : I) (g : G), (Θ (mkCyl (cosetProjection hHK).toContinuousMap (t, (g : G ⧸ H))) : X) =
        g • τ t := by
  have hτ : ∀ t, H ≤ stabilizer G (τ t) := fun t => by
    by_cases ht : t = 1
    · rw [ht, hτK]
      exact hHK
    · rw [hτH t ht]
  have := MappingCylinder.compactSpace (cosetProjection hHK).toContinuousMap
  have hmem : ∀ m, sweepMap hHK τ hτ hτK m ∈ sweep (G := G) τ := fun m => by
    rw [← SetLike.mem_coe, ← range_sweepMap hHK τ hτ hτK]
    exact mem_range_self m
  let F : C(TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap, sweep (G := G) τ) :=
    ⟨fun m => ⟨_, hmem m⟩, (sweepMap hHK τ hτ hτK).continuous.subtype_mk _⟩
  refine ⟨equivariantHomeomorphOfBijective F ⟨fun m m' h => ?_, fun x => ?_⟩ fun g m => ?_,
    fun t g => sweepMap_mkCyl hHK τ hτ hτK t g⟩
  · exact sweepMap_injective hHK τ hτ hτK hinj hτH (congrArg Subtype.val h)
  · obtain ⟨m, hm⟩ : (x : X) ∈ range (sweepMap hHK τ hτ hτK) := by
      rw [range_sweepMap]
      exact x.2
    exact ⟨m, Subtype.ext hm⟩
  · exact Subtype.ext (sweepMap_smul hHK τ hτ hτK g m)

end Sweep

/-! ### Cross sections over an arc -/

section Section

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [T2Space X]

/-- **A cross section near a nonprincipal end of the orbit space.** In codimension one, for a
nonprincipal orbit `G(x)` and an identification `e` of `X/G` with the unit interval, there are
`a ≠ e(G(x))` arbitrarily close to `e(G(x))` and a cross section of the orbit map over the
points `q` with `e(q)` between `e(G(x))` and `a`, a ray in a linear slice: its isotropy groups
contain `H`, and are equal to `H` off `G(x)`. -/
theorem exists_localSection_end (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X)
    (hD : Dense {q : orbitRel.Quotient G X | IsLocallyEuclideanAt q 1}) {H : Subgroup G}
    (hH : IsPrincipalIsotropy G X H) (e : orbitRel.Quotient G X ≃ₜ I) {x : X}
    (hx : ¬IsPrincipalOrbit G x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (s : orbitRel.Quotient G X → X) (a : ℝ), a ∈ I ∧
      a ≠ (e (Quotient.mk _ x) : ℝ) ∧ |a - e (Quotient.mk _ x)| < δ ∧
      ContinuousOn s {q | (e q : ℝ) ∈ uIcc (e (Quotient.mk _ x) : ℝ) a} ∧
      ∀ q, (e q : ℝ) ∈ uIcc (e (Quotient.mk _ x) : ℝ) a →
        Quotient.mk (orbitRel G X) (s q) = q ∧ H ≤ stabilizer G (s q) ∧
          ((e q : ℝ) ≠ e (Quotient.mk _ x) → stabilizer G (s q) = H) := by
  have : PreconnectedSpace (orbitRel.Quotient G X) := ⟨by
    rw [← e.symm.surjective.range_eq, ← image_univ]
    exact isPreconnected_univ.image _ e.symm.continuous.continuousOn⟩
  obtain ⟨x', r, hx', hHx', hr0, hrH, hemb⟩ := exists_ray hG hX hD hH hx
  set φ : ℝ≥0 → orbitRel.Quotient G X := fun t => Quotient.mk (orbitRel G X) (r t)
  have hφ0 : φ 0 = Quotient.mk _ x := by
    change Quotient.mk _ (r 0) = _
    rw [hr0]
    exact Quotient.sound hx'
  set c : ℝ := (e (Quotient.mk _ x) : ℝ)
  set ψ : ℝ≥0 → ℝ := fun t => (e (φ t) : ℝ)
  have hψ : Continuous ψ := continuous_subtype_val.comp (e.continuous.comp hemb.continuous)
  have hψ0 : ψ 0 = c := by simp only [ψ, hφ0, c]
  obtain ⟨η, hη, hηδ⟩ := Metric.eventually_nhds_iff.1
    ((hψ.tendsto 0).eventually (Metric.ball_mem_nhds (ψ 0) hδ))
  set ε : ℝ≥0 := ⟨η / 2, (half_pos hη).le⟩
  have hε2 : (ε : ℝ) = η / 2 := rfl
  have hε : ε ≠ 0 := fun h => by
    have := congrArg NNReal.toReal h
    rw [hε2, NNReal.coe_zero] at this
    linarith
  have hεδ : dist (ψ ε) (ψ 0) < δ := hηδ (by
    rw [NNReal.dist_eq, hε2, NNReal.coe_zero, sub_zero, abs_of_pos (half_pos hη)]
    linarith)
  have hinj : ∀ t, ψ t = c → t = 0 := fun t ht => by
    have : φ t = φ 0 := e.injective (Subtype.ext (ht.trans hψ0.symm))
    exact hemb.injective this
  have : Nonempty ℝ≥0 := ⟨0⟩
  set P := hemb.toOpenPartialHomeomorph φ
  have hS : {q | (e q : ℝ) ∈ uIcc c (ψ ε)} ⊆ range φ := fun q hq => by
    rw [← hψ0] at hq
    obtain ⟨t, -, ht⟩ := intermediate_value_uIcc hψ.continuousOn hq
    exact ⟨t, e.injective (Subtype.ext ht)⟩
  refine ⟨fun q => r (P.symm q), ψ ε, (e (φ ε)).2, fun h => hε (hinj ε h), ?_, ?_,
    fun q hq => ?_⟩
  · rw [← hψ0, ← Real.dist_eq]
    exact hεδ
  · refine r.continuous.comp_continuousOn (P.continuousOn_symm.mono ?_)
    rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact hS
  · have hq' := hS hq
    have hsec : Quotient.mk (orbitRel G X) (r (P.symm q)) = q :=
      hemb.toOpenPartialHomeomorph_right_inv φ hq'
    have hne : (e q : ℝ) ≠ c → P.symm q ≠ 0 := fun hqc h0 => by
      apply hqc
      rw [← hsec, h0, show Quotient.mk (orbitRel G X) (r 0) = φ 0 from rfl, hφ0]
    refine ⟨hsec, ?_, fun hqc => hrH _ (hne hqc)⟩
    change H ≤ stabilizer G (r (P.symm q))
    by_cases h0 : P.symm q = 0
    · rw [h0, hr0]
      exact hHx'
    · rw [hrH _ h0]

/-- The principal part `{x | 0 < e(G(x)) < 1}` of a `G`-space whose orbit space is identified
with the unit interval. -/
def interiorPart (e : orbitRel.Quotient G X ≃ₜ I) : SubMulAction G X where
  carrier := {x | (e (Quotient.mk (orbitRel G X) x) : ℝ) ∈ Ioo 0 1}
  smul_mem' g x hx := by
    change (e (Quotient.mk (orbitRel G X) (g • x)) : ℝ) ∈ Ioo 0 1
    rwa [Quotient.sound (mem_orbit x g)]

/-- The inclusion of the orbit space of the principal part. -/
def interiorPartIncl (e : orbitRel.Quotient G X ≃ₜ I) :
    orbitRel.Quotient G (interiorPart e) → orbitRel.Quotient G X :=
  Quotient.map' Subtype.val fun u v huv => by
    obtain ⟨g, hg⟩ := huv
    exact ⟨g, congrArg Subtype.val hg⟩

omit [CompactSpace G] [T2Space X] in
theorem isOpenEmbedding_interiorPartIncl [IsTopologicalGroup G]
    (e : orbitRel.Quotient G X ≃ₜ I) : IsOpenEmbedding (interiorPartIncl e) := by
  have hU : IsOpen (interiorPart e : Set X) :=
    isOpen_Ioo.preimage (continuous_subtype_val.comp (e.continuous.comp continuous_quotient_mk'))
  refine .of_continuous_injective_isOpenMap
    (continuous_subtype_val.quotient_map' _) (fun c c' h => ?_) fun V hV => ?_
  · induction c using Quotient.inductionOn' with | h u =>
    induction c' using Quotient.inductionOn' with | h v =>
    obtain ⟨g, hg⟩ := Quotient.exact h
    exact Quotient.sound ⟨g, Subtype.ext hg⟩
  · have hV' : IsOpen (Quotient.mk (orbitRel G (interiorPart e)) ⁻¹' V : Set (interiorPart e)) :=
      hV.preimage continuous_quot_mk
    have : interiorPartIncl e '' V =
        Quotient.mk (orbitRel G X) ''
          (Subtype.val '' (Quotient.mk (orbitRel G (interiorPart e)) ⁻¹' V)) := by
      ext q
      constructor
      · rintro ⟨c, hc, rfl⟩
        induction c using Quotient.inductionOn' with | h u =>
        exact ⟨u, ⟨u, hc, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨_, hu, rfl⟩
    rw [this]
    exact MulAction.isOpenQuotientMap_quotientMk.isOpenMap _
      (hU.isOpenMap_subtype_val _ hV')

/-- **A cross section over the principal part.** If `e` identifies `X/G` with the unit interval
with nonprincipal points exactly over the end points, then for `0 < a ≤ b < 1` and a point `y₀`
over `a` with isotropy group `H`, there is a map `m : X/G → X` which is a cross section with
isotropy group `H` over `e⁻¹[a, b]` and passes through `y₀` (Lemma II.6.1 for `N(H)` on the
principal part, through `exists_section_stabilizer_eq`). -/
theorem exists_middleSection [IsTopologicalGroup G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [CompletelyRegularSpace X]
    {H : Subgroup G} (hH : IsPrincipalIsotropy G X H) (e : orbitRel.Quotient G X ≃ₜ I)
    (he : ∀ x : X, ¬IsPrincipalOrbit G x ↔
      ((e (Quotient.mk _ x) : ℝ) = 0 ∨ (e (Quotient.mk _ x) : ℝ) = 1))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) {y₀ : X}
    (hy₀ : (e (Quotient.mk _ y₀) : ℝ) = a) (hy₀H : stabilizer G y₀ = H) :
    ∃ m : C(orbitRel.Quotient G X, X),
      (∀ q, a ≤ (e q : ℝ) → (e q : ℝ) ≤ b →
        Quotient.mk (orbitRel G X) (m q) = q ∧ stabilizer G (m q) = H) ∧
      m (Quotient.mk _ y₀) = y₀ := by
  set U := interiorPart e
  set ι := interiorPartIncl e
  set F : orbitRel.Quotient G U → ℝ := fun c => (e (ι c) : ℝ)
  have hF : IsEmbedding F := IsEmbedding.subtypeVal.comp
    (e.isEmbedding.comp (isOpenEmbedding_interiorPartIncl e).isEmbedding)
  have hrange : range F = Ioo 0 1 := by
    ext r
    constructor
    · rintro ⟨c, rfl⟩
      induction c using Quotient.inductionOn' with | h u => exact u.2
    · intro hr
      refine ⟨Quotient.mk (orbitRel G U) ⟨(e.symm ⟨r, Ioo_subset_Icc_self hr⟩).out, ?_⟩, ?_⟩
      · change (e (Quotient.mk _ (e.symm ⟨r, _⟩).out) : ℝ) ∈ Ioo 0 1
        rw [Quotient.out_eq, e.apply_symm_apply]
        exact hr
      · change (e (Quotient.mk _ (e.symm ⟨r, _⟩).out) : ℝ) = r
        rw [Quotient.out_eq, e.apply_symm_apply]
  set E : orbitRel.Quotient G U ≃ₜ Ioo (0 : ℝ) 1 := hF.toHomeomorph.trans
    (Homeomorph.setCongr hrange)
  have hE : ∀ c, (E c : ℝ) = F c := fun _ => rfl
  have hιE : ∀ (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1),
      ι (E.symm ⟨r, hr⟩) = e.symm ⟨r, Ioo_subset_Icc_self hr⟩ :=
    fun r hr => by
      apply e.injective
      rw [e.apply_symm_apply]
      apply Subtype.ext
      change F (E.symm ⟨r, hr⟩) = r
      rw [← hE, E.apply_symm_apply]
  have hXU : ∀ u : U, IsOrbitOfType (orbit G u) H := fun u => by
    have hu : IsPrincipalOrbit G (u : X) := by
      rw [← not_not (a := IsPrincipalOrbit G (u : X)), he]
      rintro (h | h)
      · exact u.2.1.ne' h
      · exact u.2.2.ne h
    refine orbitTypeOf_eq_mk_iff_isOrbitOfType.1 ?_
    rw [orbitTypeOf, SubMulAction.stabilizer_of_subMul]
    exact (isPrincipalOrbit_iff_mem_pointsOfType hH).1 hu
  have hy₀U : y₀ ∈ U := by
    change (e (Quotient.mk _ y₀) : ℝ) ∈ Ioo 0 1
    rw [hy₀]
    exact ⟨ha, hab.trans_lt hb⟩
  obtain ⟨sec, hσ, hσH, hσy⟩ := exists_section_stabilizer_eq hG hXU ordConnected_Ioo E
    (x₀ := ⟨y₀, hy₀U⟩) (by rw [SubMulAction.stabilizer_of_subMul]; exact hy₀H)
  have hclamp : ∀ r : ℝ, max a (min b r) ∈ Ioo (0 : ℝ) 1 := fun r =>
    ⟨ha.trans_le (le_max_left _ _), max_lt (hab.trans_lt hb)
      ((min_le_left _ _).trans_lt hb)⟩
  let m : C(orbitRel.Quotient G X, X) :=
    ⟨fun q => (sec (E.symm ⟨max a (min b (e q)), hclamp _⟩) : X),
      continuous_subtype_val.comp (sec.continuous.comp (E.symm.continuous.comp
        ((continuous_const.max (continuous_const.min
          (continuous_subtype_val.comp e.continuous))).subtype_mk _)))⟩
  refine ⟨m, fun q haq hqb => ?_, ?_⟩
  · have hq : max a (min b (e q : ℝ)) = e q := by
      rw [min_eq_right hqb, max_eq_right haq]
    have h1 : Quotient.mk (orbitRel G X) (m q) = q := by
      change ι (Quotient.mk (orbitRel G U) (sec (E.symm ⟨max a (min b (e q)), hclamp _⟩))) = q
      rw [show (Quotient.mk (orbitRel G U) (sec (E.symm ⟨max a (min b (e q)), hclamp _⟩)) :
          orbitRel.Quotient G U) = E.symm ⟨max a (min b (e q)), hclamp _⟩ from hσ _, hιE]
      apply e.injective
      rw [e.apply_symm_apply]
      exact Subtype.ext hq
    refine ⟨h1, ?_⟩
    change stabilizer G ((sec _ : U) : X) = H
    rw [← SubMulAction.stabilizer_of_subMul, hσH]
  · have h2 : E.symm ⟨max a (min b (e (Quotient.mk _ y₀))), hclamp _⟩ =
        Quotient.mk (orbitRel G U) (⟨y₀, hy₀U⟩ : U) := by
      apply E.injective
      rw [E.apply_symm_apply]
      apply Subtype.ext
      change max a (min b (e (Quotient.mk _ y₀) : ℝ)) =
        F (Quotient.mk (orbitRel G U) (⟨y₀, hy₀U⟩ : U))
      change _ = (e (Quotient.mk _ y₀) : ℝ)
      rw [hy₀, min_eq_right hab, max_eq_left le_rfl]
    change (sec (E.symm ⟨max a (min b (e (Quotient.mk _ y₀))), hclamp _⟩) : X) = y₀
    rw [h2]
    exact congrArg Subtype.val hσy

/-- **A cross section over an arc with nonprincipal ends** (Bredon, *Introduction to Compact
Transformation Groups*, proof of Theorem IV.8.2, p. 206). In codimension one, if `e` identifies
`X/G` with the unit interval with nonprincipal points exactly over `0` and `1`, then the orbit
map has a cross section `σ` whose isotropy groups contain `H` and are equal to `H` over the open
interval. It is a ray in a linear slice near each end and a section of the principal part in
between; the second ray is translated by an element of `N(H)` to match the middle section. -/
theorem exists_section_codimOne_arc (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) [CompletelyRegularSpace X]
    (hD : Dense {q : orbitRel.Quotient G X | IsLocallyEuclideanAt q 1}) {H : Subgroup G}
    (hH : IsPrincipalIsotropy G X H) (e : orbitRel.Quotient G X ≃ₜ I)
    (he : ∀ x : X, ¬IsPrincipalOrbit G x ↔
      ((e (Quotient.mk _ x) : ℝ) = 0 ∨ (e (Quotient.mk _ x) : ℝ) = 1)) :
    ∃ sec : C(orbitRel.Quotient G X, X), (∀ q, Quotient.mk (orbitRel G X) (sec q) = q) ∧
      (∀ q, H ≤ stabilizer G (sec q)) ∧
      ∀ q, 0 < (e q : ℝ) → (e q : ℝ) < 1 → stabilizer G (sec q) = H := by
  have := hG.isTopologicalGroup
  have hend : ∀ c : I, (e (Quotient.mk _ (e.symm c).out) : ℝ) = c := fun c => by
    rw [Quotient.out_eq, e.apply_symm_apply]
  have hpt : ∀ (q : orbitRel.Quotient G X) (r : ℝ) (hr : r ∈ I), (e q : ℝ) = r →
      q = e.symm ⟨r, hr⟩ := fun q r hr h => by
    rw [← e.symm_apply_apply q]
    exact congrArg e.symm (Subtype.ext h)
  -- the ray at the end `0`
  obtain ⟨s₀, a, haI, ha0, hahalf, hs₀c, hs₀⟩ := exists_localSection_end hG hX hD hH e
    (x := (e.symm 0).out) ((he _).2 (Or.inl (hend 0))) (δ := 1 / 2) (by norm_num)
  rw [hend 0, Icc.coe_zero] at ha0 hahalf hs₀c hs₀
  rw [uIcc_of_le haI.1] at hs₀c hs₀
  rw [sub_zero, abs_of_nonneg haI.1] at hahalf
  have ha : 0 < a := lt_of_le_of_ne haI.1 (Ne.symm ha0)
  -- the ray at the end `1`
  obtain ⟨s₁, b, hbI, hb1, hbhalf, hs₁c, hs₁⟩ := exists_localSection_end hG hX hD hH e
    (x := (e.symm 1).out) ((he _).2 (Or.inr (hend 1))) (δ := 1 / 2) (by norm_num)
  rw [hend 1, Icc.coe_one] at hb1 hbhalf hs₁c hs₁
  rw [uIcc_of_ge hbI.2] at hs₁c hs₁
  rw [abs_of_nonpos (by linarith [hbI.2]), neg_sub] at hbhalf
  have hb : b < 1 := lt_of_le_of_ne hbI.2 hb1
  have hab : a ≤ b := by linarith
  -- the middle section, through the point of the first ray over `a`
  set y₀ := s₀ (e.symm ⟨a, haI⟩)
  have hy₀ := hs₀ (e.symm ⟨a, haI⟩) (by rw [e.apply_symm_apply]; exact ⟨haI.1, le_rfl⟩)
  rw [e.apply_symm_apply] at hy₀
  obtain ⟨m, hm, hmy⟩ := exists_middleSection hG hH e he ha hab hb
    (y₀ := y₀) (by rw [hy₀.1, e.apply_symm_apply]) (hy₀.2.2 ha0)
  rw [hy₀.1] at hmy
  -- the mismatch at `b`
  have hbm := hm (e.symm ⟨b, hbI⟩) (by rw [e.apply_symm_apply]; exact hab)
    (by rw [e.apply_symm_apply])
  have hy₁ := hs₁ (e.symm ⟨b, hbI⟩) (by rw [e.apply_symm_apply]; exact ⟨le_rfl, hbI.2⟩)
  rw [e.apply_symm_apply] at hy₁
  obtain ⟨g, hg⟩ : ∃ g : G, g • m (e.symm ⟨b, hbI⟩) = s₁ (e.symm ⟨b, hbI⟩) :=
    Quotient.exact (hy₁.1.trans hbm.1.symm)
  have hgH : H.map (MulAut.conj g⁻¹).toMonoidHom = H := by
    have h1 := stabilizer_smul_eq_stabilizer_map_conj g⁻¹ (s₁ (e.symm ⟨b, hbI⟩))
    rw [← eq_inv_smul_iff.2 hg, hbm.2, hy₁.2.2 hb1] at h1
    exact h1.symm
  have hstab₁ : ∀ q, stabilizer G (g⁻¹ • s₁ q) =
      (stabilizer G (s₁ q)).map (MulAut.conj g⁻¹).toMonoidHom := fun q =>
    stabilizer_smul_eq_stabilizer_map_conj _ _
  -- the glued section
  set inner : orbitRel.Quotient G X → X := fun q => if (e q : ℝ) ≤ b then m q else g⁻¹ • s₁ q
  have hinner : Continuous inner := by
    refine continuous_if_le (continuous_subtype_val.comp e.continuous) continuous_const
      m.continuous.continuousOn ((hs₁c.mono fun q hq => ⟨hq, (e q).2.2⟩).const_smul _)
      fun q hq => ?_
    rw [hpt q b hbI hq, ← hg, inv_smul_smul]
  refine ⟨⟨fun q => if (e q : ℝ) ≤ a then s₀ q else inner q, continuous_if_le
    (continuous_subtype_val.comp e.continuous) continuous_const
    (hs₀c.mono fun q hq => ⟨(e q).2.1, hq⟩) hinner.continuousOn fun q hq => ?_⟩, ?_⟩
  · rw [hpt q a haI hq]
    simp only [inner, e.apply_symm_apply, hab, ↓reduceIte]
    exact hmy.symm
  · have key : ∀ q, (Quotient.mk (orbitRel G X)
        (if (e q : ℝ) ≤ a then s₀ q else inner q) = q) ∧
        H ≤ stabilizer G (if (e q : ℝ) ≤ a then s₀ q else inner q) ∧
        (0 < (e q : ℝ) → (e q : ℝ) < 1 →
          stabilizer G (if (e q : ℝ) ≤ a then s₀ q else inner q) = H) := fun q => by
      by_cases hqa : (e q : ℝ) ≤ a
      · simp only [hqa, ↓reduceIte]
        obtain ⟨h1, h2, h3⟩ := hs₀ q ⟨(e q).2.1, hqa⟩
        exact ⟨h1, h2, fun h0 _ => h3 h0.ne'⟩
      simp only [hqa, ↓reduceIte, inner]
      by_cases hqb : (e q : ℝ) ≤ b
      · simp only [hqb, ↓reduceIte]
        obtain ⟨h1, h2⟩ := hm q (le_of_not_ge hqa) hqb
        exact ⟨h1, h2.ge, fun _ _ => h2⟩
      · simp only [hqb, ↓reduceIte]
        obtain ⟨h1, h2, h3⟩ := hs₁ q ⟨le_of_not_ge hqb, (e q).2.2⟩
        refine ⟨?_, ?_, fun _ h1' => ?_⟩
        · rw [Quotient.sound (mem_orbit (s₁ q) g⁻¹)]
          exact h1
        · rw [hstab₁, ← hgH]
          exact Subgroup.map_mono h2
        · rw [hstab₁, h3 h1'.ne, hgH]
    exact ⟨fun q => (key q).1, fun q => (key q).2.1, fun q => (key q).2.2⟩

end Section

/-! ### Theorem IV.8.2 -/

section Compact

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [T2Space X]

/-- For compact `X` in codimension one, `X/G` is an arc with nonprincipal points exactly over its
end points, or a circle and all orbits are principal. -/
theorem orbitSpace_codimOne_compact_cases (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) [SecondCountableTopology X] [CompactSpace X]
    [ConnectedSpace (orbitRel.Quotient G X)]
    (hD : Dense {q : orbitRel.Quotient G X | IsLocallyEuclideanAt q 1}) :
    (∃ e : orbitRel.Quotient G X ≃ₜ I, ∀ x : X,
        ¬IsPrincipalOrbit G x ↔
          ((e (Quotient.mk _ x) : ℝ) = 0 ∨ (e (Quotient.mk _ x) : ℝ) = 1)) ∨
      (Nonempty (orbitRel.Quotient G X ≃ₜ Circle) ∧ ∀ x : X, IsPrincipalOrbit G x) := by
  rcases orbitSpace_codimOne_cases hG hX hD with h | h | ⟨e, -⟩ | ⟨⟨e⟩, -⟩
  · exact Or.inl h
  · exact Or.inr h
  · have : CompactSpace (Ici (0 : ℝ)) := e.compactSpace
    exact absurd (isCompact_iff_compactSpace.2 this).bddAbove (not_bddAbove_Ici 0)
  · have : CompactSpace ℝ := e.compactSpace
    exact absurd this (not_compactSpace_iff.2 inferInstance)

/-- **Theorem IV.8.2, second case** (Bredon, *Introduction to Compact Transformation Groups*,
p. 206). Let a compact Lie group `G` act locally smoothly on a compact space `X` with principal
orbits of codimension one and principal isotropy group `H`, and suppose some orbit is not
principal. Then there are exactly two nonprincipal orbits `G(x₀)`, `G(x₁)`, with isotropy groups
`Kᵢ = G_{xᵢ} ⊇ H`, and `X = A₀ ∪ A₁` for closed invariant sets meeting in one orbit, with
equivariant homeomorphisms from the mapping cylinders of `G ⧸ H → G ⧸ Kᵢ` onto `Aᵢ` which agree
on the face `G ⧸ H` and send the base `G ⧸ Kᵢ` onto `G(xᵢ)`. -/
theorem codimOne_compact_mappingCylinders [IsTopologicalGroup G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) [SecondCountableTopology X] [CompletelyRegularSpace X]
    [CompactSpace X] [ConnectedSpace (orbitRel.Quotient G X)]
    (hD : Dense {q : orbitRel.Quotient G X | IsLocallyEuclideanAt q 1}) {H : Subgroup G}
    (hH : IsPrincipalIsotropy G X H) (hnp : ∃ x : X, ¬IsPrincipalOrbit G x) :
    ∃ (x₀ x₁ : X) (K₀ K₁ : Subgroup G) (h₀ : H ≤ K₀) (h₁ : H ≤ K₁),
      stabilizer G x₀ = K₀ ∧ stabilizer G x₁ = K₁ ∧
      ¬IsPrincipalOrbit G x₀ ∧ ¬IsPrincipalOrbit G x₁ ∧
      Quotient.mk (orbitRel G X) x₀ ≠ Quotient.mk (orbitRel G X) x₁ ∧
      (∀ x : X, ¬IsPrincipalOrbit G x → Quotient.mk (orbitRel G X) x = Quotient.mk _ x₀ ∨
        Quotient.mk (orbitRel G X) x = Quotient.mk _ x₁) ∧
      ∃ (A₀ A₁ : SubMulAction G X)
        (Θ₀ : EquivariantHomeomorph G
          (TauCeti.MappingCylinder (cosetProjection h₀).toContinuousMap) A₀)
        (Θ₁ : EquivariantHomeomorph G
          (TauCeti.MappingCylinder (cosetProjection h₁).toContinuousMap) A₁),
        IsClosed (A₀ : Set X) ∧ IsClosed (A₁ : Set X) ∧ (A₀ : Set X) ∪ A₁ = univ ∧
        (∃ x : X, (A₀ : Set X) ∩ A₁ = orbit G x) ∧
        (∀ q : G ⧸ H, (Θ₀ (incl _ q) : X) = Θ₁ (incl _ q)) ∧
        (∀ g : G, (Θ₀ (mkBase _ (g : G ⧸ K₀)) : X) = g • x₀) ∧
        ∀ g : G, (Θ₁ (mkBase _ (g : G ⧸ K₁)) : X) = g • x₁ := by
  obtain ⟨e, he⟩ := (orbitSpace_codimOne_compact_cases hG hX hD).resolve_right
    fun h => let ⟨x, hx⟩ := hnp; hx (h.2 x)
  obtain ⟨sec, hsec, hsecH, hsecI⟩ := exists_section_codimOne_arc hG hX hD hH e he
  set γ : C(I, X) := ⟨fun s => sec (e.symm s), by fun_prop⟩
  have hγ : ∀ s, Quotient.mk (orbitRel G X) (γ s) = e.symm s := fun s => hsec _
  have heγ : ∀ s, e (Quotient.mk (orbitRel G X) (γ s)) = s := fun s => by
    rw [hγ, e.apply_symm_apply]
  have hγI : ∀ s : I, 0 < (s : ℝ) → (s : ℝ) < 1 → stabilizer G (γ s) = H := fun s h0 h1 =>
    hsecI _ (by rwa [e.apply_symm_apply]) (by rwa [e.apply_symm_apply])
  let lo : C(I, I) := ⟨fun t => ⟨(1 - t) / 2, by linarith [t.2.1, t.2.2],
    by linarith [t.2.1, t.2.2]⟩, by fun_prop⟩
  let hi : C(I, I) := ⟨fun t => ⟨(1 + t) / 2, by linarith [t.2.1, t.2.2],
    by linarith [t.2.1, t.2.2]⟩, by fun_prop⟩
  set τ₀ := γ.comp lo
  set τ₁ := γ.comp hi
  have hlo : ∀ t : I, ((lo t : I) : ℝ) = (1 - t) / 2 := fun _ => rfl
  have hhi : ∀ t : I, ((hi t : I) : ℝ) = (1 + t) / 2 := fun _ => rfl
  have hinj : ∀ (f : C(I, I)), (∀ s t, f s = f t → s = t) → ∀ s t,
      Quotient.mk (orbitRel G X) (γ.comp f s) = Quotient.mk (orbitRel G X) (γ.comp f t) →
        s = t := fun f hf s t h => hf s t (by
    have := congrArg e h
    rwa [ContinuousMap.comp_apply, ContinuousMap.comp_apply, heγ, heγ] at this)
  have hlo_inj : ∀ s t, lo s = lo t → s = t := fun s t h => by
    have := congrArg Subtype.val h
    rw [hlo, hlo] at this
    exact Subtype.ext (by linarith)
  have hhi_inj : ∀ s t, hi s = hi t → s = t := fun s t h => by
    have := congrArg Subtype.val h
    rw [hhi, hhi] at this
    exact Subtype.ext (by linarith)
  have hne1 : ∀ t : I, t ≠ 1 → (t : ℝ) < 1 := fun t ht =>
    lt_of_le_of_ne t.2.2 fun h => ht (Subtype.ext h)
  have hτ₀H : ∀ t, t ≠ 1 → stabilizer G (τ₀ t) = H := fun t ht => by
    have := hne1 t ht
    exact hγI _ (by rw [hlo]; linarith) (by rw [hlo]; linarith [t.2.1])
  have hτ₁H : ∀ t, t ≠ 1 → stabilizer G (τ₁ t) = H := fun t ht => by
    have := hne1 t ht
    exact hγI _ (by rw [hhi]; linarith [t.2.1]) (by rw [hhi]; linarith)
  have hγend : ∀ t : I, (t : ℝ) = 0 ∨ (t : ℝ) = 1 → ¬IsPrincipalOrbit G (γ t) := fun t ht => by
    rw [he, heγ]
    exact ht
  have h0 : ((lo 1 : I) : ℝ) = 0 := by rw [hlo]; norm_num
  have h1 : ((hi 1 : I) : ℝ) = 1 := by rw [hhi]; norm_num
  obtain ⟨Θ₀, hΘ₀⟩ := exists_equivariantHomeomorph_sweep (hsecH _) τ₀ (hinj lo hlo_inj) hτ₀H rfl
  obtain ⟨Θ₁, hΘ₁⟩ := exists_equivariantHomeomorph_sweep (hsecH _) τ₁ (hinj hi hhi_inj) hτ₁H rfl
  have hmem : ∀ (x : X) (s : I), e (Quotient.mk _ x) = s → ∃ g : G, g • γ s = x :=
    fun x s h => Quotient.exact (e.injective (h.trans (heγ s).symm))
  have hπ : ∀ (g : G) (y : X), e (Quotient.mk (orbitRel G X) (g • y)) =
      e (Quotient.mk (orbitRel G X) y) := fun g y => by
    rw [Quotient.sound (mem_orbit y g)]
  have hlohi : lo 0 = hi 0 := Subtype.ext (by rw [hlo, hhi]; norm_num)
  have hbase : ∀ {K : Subgroup G} (hK : H ≤ K) (g : G),
      mkBase (cosetProjection hK).toContinuousMap (g : G ⧸ K) =
        mkCyl (cosetProjection hK).toContinuousMap (1, (g : G ⧸ H)) := fun hK g => by
    rw [mkCyl_one]
    rfl
  refine ⟨τ₀ 1, τ₁ 1, _, _, hsecH _, hsecH _, rfl, rfl, hγend (lo 1) (Or.inl h0),
    hγend (hi 1) (Or.inr h1), fun h => ?_, fun x hx => ?_, sweep τ₀, sweep τ₁, Θ₀, Θ₁,
    isClosed_sweep τ₀, isClosed_sweep τ₁, ?_, ⟨γ (lo 0), ?_⟩, fun q => ?_,
    fun g => by rw [hbase, hΘ₀], fun g => by rw [hbase, hΘ₁]⟩
  · have := congrArg (fun q => ((e q : I) : ℝ)) h
    simp only [τ₀, τ₁, ContinuousMap.comp_apply, heγ, h0, h1] at this
    exact zero_ne_one this
  · rcases (he x).1 hx with hx | hx
    · left
      apply e.injective
      rw [show τ₀ 1 = γ (lo 1) from rfl, heγ]
      exact Subtype.ext (hx.trans h0.symm)
    · right
      apply e.injective
      rw [show τ₁ 1 = γ (hi 1) from rfl, heγ]
      exact Subtype.ext (hx.trans h1.symm)
  · refine eq_univ_of_forall fun x => ?_
    set s := e (Quotient.mk _ x)
    obtain ⟨g, hg⟩ := hmem x s rfl
    by_cases hs : (s : ℝ) ≤ 1 / 2
    · let t : I := ⟨1 - 2 * s, by linarith, by linarith [s.2.1]⟩
      have hts : lo t = s := by
        apply Subtype.ext
        rw [hlo]
        change (1 - (1 - 2 * (s : ℝ))) / 2 = (s : ℝ)
        ring
      refine Or.inl ⟨g, t, ?_⟩
      change g • γ (lo t) = x
      rw [hts, hg]
    · let t : I := ⟨2 * s - 1, by linarith, by linarith [s.2.2]⟩
      have hts : hi t = s := by
        apply Subtype.ext
        rw [hhi]
        change (1 + (2 * (s : ℝ) - 1)) / 2 = (s : ℝ)
        ring
      refine Or.inr ⟨g, t, ?_⟩
      change g • γ (hi t) = x
      rw [hts, hg]
  · ext x
    constructor
    · rintro ⟨⟨g, t, rfl⟩, ⟨g', t', h⟩⟩
      have := congrArg (fun y => ((e (Quotient.mk (orbitRel G X) y) : I) : ℝ)) h
      simp only [hπ, τ₀, τ₁, ContinuousMap.comp_apply, heγ, hlo, hhi] at this
      have ht : t = 0 := Subtype.ext (by rw [Icc.coe_zero]; linarith [t.2.1, t'.2.1])
      subst ht
      exact ⟨g, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨⟨g, 0, rfl⟩, ⟨g, 0, by
        change g • γ (hi 0) = g • γ (lo 0)
        rw [hlohi]⟩⟩
  · induction q using QuotientGroup.induction_on with | H g =>
    rw [incl_apply, incl_apply, hΘ₀, hΘ₁]
    change g • γ (lo 0) = g • γ (hi 0)
    rw [hlohi]

end Compact

end TopComb
