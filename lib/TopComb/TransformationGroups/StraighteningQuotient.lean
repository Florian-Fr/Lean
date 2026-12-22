module

public import TopComb.TransformationGroups.StraighteningGeneral

/-!
# The coset space `Homeo_I^G(M_π) ⧸ S(π)` is contractible

For a compact Lie group `G`, closed subgroups `H`, `K` and an equivariant map `π = R_a : G/H → G/K`,
let `T = Homeo_I^G(M_π)` and `S = S(π)` (G. E. Bredon, *Introduction to Compact Transformation
Groups*, Academic Press, 1972, Section V.4, pp. 238–242). The deformation of the Straightening
Lemma V.4.1 commutes with right multiplication by `S`
(`TopComb.exists_equivariantDeformation_straighteningSubgroup`): the deformation `F` of `G/H`
commutes with the left translations by `N(H) ∩ N(K)` and the function `δ` is invariant under
them (`TopComb.exists_straighteningDeformation_equivariant`), and right multiplication by the
image of `n` in `T` is left translation by `n⁻¹` on cross sections
(`TopComb.sectionHomeomorph_mul_straighteningHom`). Hence the deformation descends to `T ⧸ S`:

* `TopComb.contractibleSpace_straighteningSubgroup_quotient` (and
  `TopComb.contractibleSpace_straighteningGroup_quotient` for the canonical projection): `T ⧸ S`
  is contractible;
* `TopComb.exists_section_straighteningSubgroup_quotient`: `T → T ⧸ S` has a cross section
  `t S ↦ t r(t)⁻¹`, `r` the retraction onto `S`; in particular it has local cross sections, the
  hypothesis of Theorem V.3.1 (`TopComb.exists_localSection_straighteningSubgroup_quotient`).

The book's `S\T` is `T ⧸ S`, through `S t ↦ t⁻¹ S`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter MulAction Function unitInterval TauCeti TauCeti.MappingCylinder
  TopComb.MappingCylinder TopologicalGroup
open scoped TopComb.CompactOpenHomeomorph

namespace TopComb

/-! ### Coset spaces of equivariant deformation retracts -/

section Coset

variable {T : Type*} [Group T] [TopologicalSpace T] [IsTopologicalGroup T] {S : Subgroup T}
  (Φ : C(I × T, T)) (hΦ : ∀ t φ, ∀ s ∈ S, Φ (t, φ * s) = Φ (t, φ) * s)

include hΦ in
omit [IsTopologicalGroup T] in
theorem factorsThrough_coset_deformation :
    FactorsThrough (fun p : I × T => (Φ p : T ⧸ S))
      (Prod.map (id : I → I) (QuotientGroup.mk : T → T ⧸ S)) := by
  rintro ⟨t, φ⟩ ⟨t', φ'⟩ h
  simp only [Prod.map, id, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  have hs : φ⁻¹ * φ' ∈ S := QuotientGroup.eq.1 h
  have hφ : φ' = φ * (φ⁻¹ * φ') := by group
  change (Φ (t, φ) : T ⧸ S) = Φ (t, φ')
  rw [hφ, hΦ t φ _ hs]
  exact QuotientGroup.eq.2 (by rwa [inv_mul_cancel_left])

include hΦ in
/-- **Coset spaces of equivariant deformation retracts are contractible.** Let `Φ` be a homotopy
of a topological group `T` from the identity into a subgroup `S` that commutes with right
multiplication by `S`. Then `T ⧸ S` is contractible. -/
theorem contractibleSpace_quotient_of_deformation (h0 : ∀ φ, Φ (0, φ) = φ)
    (h1 : ∀ φ, Φ (1, φ) ∈ S) : ContractibleSpace (T ⧸ S) := by
  rw [contractible_iff_id_nullhomotopic]
  let q : C(I × T, I × T ⧸ S) :=
    ⟨Prod.map id QuotientGroup.mk, continuous_id.prodMap QuotientGroup.continuous_mk⟩
  have hq : IsQuotientMap q :=
    (IsOpenQuotientMap.id.prodMap QuotientGroup.isOpenQuotientMap_mk).isQuotientMap
  let g : C(I × T, T ⧸ S) := ⟨fun p => (Φ p : T ⧸ S), QuotientGroup.continuous_mk.comp Φ.continuous⟩
  have hfac := factorsThrough_coset_deformation Φ hΦ
  let Ψ := hq.lift g hfac
  have hΨ : ∀ t (φ : T), Ψ (t, (φ : T ⧸ S)) = Φ (t, φ) := fun t φ =>
    ContinuousMap.congr_fun (hq.lift_comp g hfac) (t, φ)
  refine ⟨((1 : T) : T ⧸ S), ⟨⟨Ψ, fun x => ?_, fun x => ?_⟩⟩⟩
  · induction x using QuotientGroup.induction_on with
    | H φ => change Ψ (0, (φ : T ⧸ S)) = φ; rw [hΨ, h0]
  · induction x using QuotientGroup.induction_on with
    | H φ =>
      change Ψ (1, (φ : T ⧸ S)) = ((1 : T) : T ⧸ S)
      rw [hΨ]
      exact QuotientGroup.eq.2 (by rw [mul_one]; exact S.inv_mem (h1 φ))

include hΦ in
/-- **Cross sections of `T → T ⧸ S` from an equivariant retraction.** Let `Φ` be a homotopy of a
topological group `T` into a subgroup `S` that commutes with right multiplication by `S`. Then
`t S ↦ t Φ(1, t)⁻¹` is a cross section of `T → T ⧸ S`. -/
theorem exists_section_quotient_of_deformation (h1 : ∀ φ, Φ (1, φ) ∈ S) :
    ∃ sec : C(T ⧸ S, T), ∀ q, (sec q : T ⧸ S) = q := by
  let q : C(T, T ⧸ S) := ⟨QuotientGroup.mk, QuotientGroup.continuous_mk⟩
  have hq : IsQuotientMap q := QuotientGroup.isQuotientMap_mk S
  let g : C(T, T) := ⟨fun φ => φ * (Φ (1, φ))⁻¹,
    continuous_id.mul (Φ.continuous.comp (continuous_const.prodMk continuous_id)).inv⟩
  have hfac : FactorsThrough g q := by
    intro φ φ' h
    have hs : φ⁻¹ * φ' ∈ S := QuotientGroup.eq.1 h
    have hφ : φ' = φ * (φ⁻¹ * φ') := by group
    change φ * (Φ (1, φ))⁻¹ = φ' * (Φ (1, φ'))⁻¹
    rw [hφ, hΦ 1 φ _ hs]
    group
  refine ⟨hq.lift g hfac, fun x => ?_⟩
  induction x using QuotientGroup.induction_on with
  | H φ =>
    have h := ContinuousMap.congr_fun (hq.lift_comp g hfac) φ
    change hq.lift g hfac (φ : T ⧸ S) = φ * (Φ (1, φ))⁻¹ at h
    rw [h]
    refine QuotientGroup.eq.2 ?_
    rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    exact h1 φ

end Coset

/-! ### Equivariance of the straightening deformation -/

section Equivariance

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H K : Subgroup G} {hHK : H ≤ K}

set_option quotPrecheck false in
local notation "π₀" => (cosetProjection hHK).toContinuousMap
set_option quotPrecheck false in
local notation "Mπ" => TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap

omit [CompactSpace G] in
theorem cylCoord_smul (g : G) {m : Mπ} (hm : (height π₀ m : ℝ) < 1) :
    cylCoord π₀ (g • m) = g • cylCoord π₀ m := by
  conv_lhs => rw [← mkCyl_height_cylCoord hm, MappingCylinder.smul_mkCyl]
  exact cylCoord_mkCyl hm _

omit [CompactSpace G] in
theorem raise_smul (g : G) (w : I) (m : Mπ) : raise π₀ (w, g • m) = g • raise π₀ (w, m) := by
  induction m using ind with
  | cyl q =>
    obtain ⟨u, x⟩ := q
    rw [MappingCylinder.smul_mkCyl, raise_mkCyl, raise_mkCyl, MappingCylinder.smul_mkCyl]
  | base y =>
    rw [MappingCylinder.smul_mkBase, raise_mkBase, raise_mkBase, MappingCylinder.smul_mkBase]

variable (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G)) (D : StraighteningData hHK)
  {g : G}

omit [CompactSpace G] in
theorem pushMap_smul (hF : ∀ t x, D.F (t, g • x) = g • D.F (t, x)) (t : I) (m : Mπ) :
    pushMap hHK D.F (t, g • m) = g • pushMap hHK D.F (t, m) := by
  by_cases h1 : (height π₀ m : ℝ) < 1
  · have h1' : (height π₀ (g • m) : ℝ) < 1 := by rwa [height_smul]
    rw [pushMap_of_lt hHK D.F t h1', pushMap_of_lt hHK D.F t h1, height_smul, cylCoord_smul g h1,
      hF, MappingCylinder.smul_mkCyl]
  · have h1' : ¬ (height π₀ (g • m) : ℝ) < 1 := by rwa [height_smul]
    rw [pushMap_of_not_lt hHK D.F t h1', pushMap_of_not_lt hHK D.F t h1]

omit [CompactSpace G] in
theorem coordDist_smul (hδ : ∀ x, D.δ (g • x) = D.δ x) (m : Mπ) :
    coordDist hHK D.δ (g • m) = coordDist hHK D.δ m := by
  by_cases h1 : (height π₀ m : ℝ) < 1
  · have h1' : (height π₀ (g • m) : ℝ) < 1 := by rwa [height_smul]
    rw [coordDist, ite_eq_left h1', coordDist, ite_eq_left h1, cylCoord_smul g h1, hδ]
  · have h1' : ¬ (height π₀ (g • m) : ℝ) < 1 := by rwa [height_smul]
    rw [coordDist, ite_eq_right h1', coordDist, ite_eq_right h1]

variable {D} (hF : ∀ t x, D.F (t, g • x) = g • D.F (t, x)) (hδ : ∀ x, D.δ (g • x) = D.δ x)
  {τ τ' : straightSections hHK} (hτ : ∀ u, τ'.1 u = g • τ.1 u)

include hF hτ in
theorem pushSections_smul (t u : I) :
    (pushSections hH hK D (t, τ')).1 u = g • (pushSections hH hK D (t, τ)).1 u := by
  rw [pushSections_apply, pushSections_apply, hτ, pushMap_smul D hF]

include hδ hτ in
omit [CompactSpace G] in
theorem sectionBound_eq : sectionBound D τ' = sectionBound D τ := by
  have h : boundFunction D τ' = boundFunction D τ := funext fun u => by
    rw [boundFunction, boundFunction, hτ, coordDist_smul D hδ]
  rw [sectionBound, sectionBound, h]

include hδ hτ in
omit [CompactSpace G] in
theorem cutLevel_eq (s : I) : cutLevel D s τ' = cutLevel D s τ := by
  rw [cutLevel, cutLevel, sectionBound_eq hδ hτ]

include hδ hτ in
omit [CompactSpace G] in
theorem sweepLevel_eq (s : I) : sweepLevel D s τ' = sweepLevel D s τ := by
  rw [sweepLevel, sweepLevel, sectionBound_eq hδ hτ]

include hF hδ hτ in
theorem flattenSections_smul (s u : I) :
    (flattenSections hH hK D (s, τ')).1 u = g • (flattenSections hH hK D (s, τ)).1 u := by
  rw [flattenSections_apply, flattenSections_apply, cutLevel_eq hδ hτ,
    pushSections_smul hH hK hF hτ, raise_smul]

include hF hδ hτ in
theorem sweepSections_smul (s u : I) :
    (sweepSections hH hK D (s, τ')).1 u = g • (sweepSections hH hK D (s, τ)).1 u := by
  have hflat : ∀ v, (flatSection hH hK D τ').1 v = g • (flatSection hH hK D τ).1 v :=
    flattenSections_smul hH hK hF hδ hτ 1
  change sweepValue hH hK D (s, τ') u = g • sweepValue hH hK D (s, τ) u
  rw [sweepValue, sweepValue, sweepLevel_eq hδ hτ]
  split_ifs
  · exact hflat u
  · have hlt : (height π₀ ((flatSection hH hK D τ).1 (sweepLevel D s τ)) : ℝ) < 1 := by
      rw [((flatSection hH hK D τ).2 _).1]
      exact sweepLevel_lt_one hH hK D s τ
    rw [hflat, cylCoord_smul g hlt, MappingCylinder.smul_mkCyl]

include hF hδ hτ in
/-- The deformation of cross sections commutes with left translation by an element `g` for which
`F` is equivariant and `δ` invariant. -/
theorem sectionDeformation_smul (t u : I) :
    (sectionDeformation hH hK D (t, τ')).1 u = g • (sectionDeformation hH hK D (t, τ)).1 u := by
  rw [sectionDeformation]
  simp only [ContinuousMap.HomotopyRel.trans_apply]
  split_ifs
  · exact pushSections_smul hH hK hF hτ _ u
  · exact flattenSections_smul hH hK hF hδ hτ _ u
  · exact sweepSections_smul hH hK hF hδ hτ _ u

end Equivariance

/-! ### The canonical projection -/

section Canonical

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H K : Subgroup G} (hHK : H ≤ K) (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))

set_option quotPrecheck false in
local notation "π₀" => (cosetProjection hHK).toContinuousMap
set_option quotPrecheck false in
local notation "Mπ" => TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap

include hH hK in
/-- **Equivariant straightening data.** For a compact Lie group `G` the data `F`, `δ` of the
Straightening Lemma can be chosen with `F` commuting with the left translations by
`N(H) ∩ N(K)` and `δ` invariant under them. -/
theorem exists_straighteningData_equivariant (hG : IsFiniteDimRealLieGroup G) :
    ∃ D : StraighteningData hHK,
      (∀ n ∈ Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G), ∀ t x,
        D.F (t, n • x) = n • D.F (t, x)) ∧
      ∀ n ∈ Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G), ∀ x,
        D.δ (n • x) = D.δ x := by
  obtain ⟨F, δ, η, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    exists_straighteningDeformation_equivariant hHK hG hH hK
  exact ⟨⟨F, δ, η, h1, h2, h3, h4, h5, h6, h7⟩, h8, h9⟩

/-- **Right multiplication by `S` on cross sections.** The cross section of `φ R_n` is the
translate by `n⁻¹` of the cross section of `φ`. -/
theorem sectionHomeomorph_mul_straighteningHom (φ : straighteningGroup hHK)
    (n : ↥(Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G))) (u : I) :
    (sectionHomeomorph hHK hH hK (φ * straighteningHom hHK n) : C(I, Mπ)) u =
      ((n : G)⁻¹ : G) • (sectionHomeomorph hHK hH hK φ : C(I, Mπ)) u := by
  rw [sectionHomeomorph_apply_apply, sectionHomeomorph_apply_apply, identitySection_apply]
  change φ.1 ((straighteningHom hHK n).1 (mkCyl π₀ (u, ((1 : G) : G ⧸ H)))) = _
  rw [straighteningHom_apply_mkCyl, one_mul, ← φ.2.1, MappingCylinder.smul_mkCyl,
    MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]

include hH hK in
/-- **The Straightening Lemma, equivariantly.** For a compact Lie group `G` and closed subgroups
`H ⊆ K`, there is a strong deformation retraction `Φ` of `T = Homeo_I^G(M_π)` onto the image `S`
of `[N(H) ∩ N(K)]/H` (Bredon, *Introduction to Compact Transformation Groups*, Lemma V.4.1,
p. 238) that commutes with right multiplication by `S`: `Φ(t, φ s) = Φ(t, φ) s`. -/
theorem exists_equivariantDeformation_straighteningGroup (hG : IsFiniteDimRealLieGroup G) :
    ∃ Φ : C(I × straighteningGroup hHK, straighteningGroup hHK),
      (∀ φ, Φ (0, φ) = φ) ∧ (∀ φ, Φ (1, φ) ∈ (straighteningHom hHK).range) ∧
      (∀ t, ∀ φ ∈ (straighteningHom hHK).range, Φ (t, φ) = φ) ∧
      ∀ t φ, ∀ s ∈ (straighteningHom hHK).range, Φ (t, φ * s) = Φ (t, φ) * s := by
  obtain ⟨D, hF, hδ⟩ := exists_straighteningData_equivariant hHK hH hK hG
  set e := sectionHomeomorph hHK hH hK
  set Ψ := sectionDeformation hH hK D
  refine ⟨⟨fun p => e.symm (Ψ (p.1, e p.2)), e.symm.continuous.comp
      (Ψ.continuous.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd)))⟩,
    fun φ => ?_, fun φ => ?_, fun t φ hφ => ?_, fun t φ s hs => ?_⟩
  · change e.symm (Ψ (0, e φ)) = φ
    rw [ContinuousMap.HomotopyWith.apply_zero, ContinuousMap.id_apply, e.symm_apply_apply]
  · change e.symm (Ψ (1, e φ)) ∈ (straighteningHom hHK).range
    rw [ContinuousMap.HomotopyWith.apply_one, ← sectionHomeomorph_mem_constSections_iff hHK hH hK,
      e.apply_symm_apply]
    exact sweepSections_one_mem hH hK D (e φ)
  · change e.symm (Ψ (t, e φ)) = φ
    rw [Ψ.eq_fst t ((sectionHomeomorph_mem_constSections_iff hHK hH hK φ).2 hφ),
      ContinuousMap.id_apply, e.symm_apply_apply]
  · obtain ⟨n, rfl⟩ := hs
    have hn : ((n : G)⁻¹ : G) ∈ Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G) :=
      Subgroup.inv_mem _ n.2
    change e.symm (Ψ (t, e (φ * straighteningHom hHK n))) =
      e.symm (Ψ (t, e φ)) * straighteningHom hHK n
    apply e.injective
    refine Subtype.ext (ContinuousMap.ext fun u => ?_)
    rw [e.apply_symm_apply]
    change (Ψ (t, e (φ * straighteningHom hHK n))).1 u =
      (e (e.symm (Ψ (t, e φ)) * straighteningHom hHK n) : C(I, Mπ)) u
    rw [sectionHomeomorph_mul_straighteningHom hHK hH hK, e.apply_symm_apply]
    exact sectionDeformation_smul hH hK (hF _ hn) (hδ _ hn)
      (fun v => sectionHomeomorph_mul_straighteningHom hHK hH hK φ n v) t u

include hH hK in
/-- **`Homeo_I^G(M_π) ⧸ [N(H) ∩ N(K)]/H` is contractible** for the canonical projection
`π : G/H → G/K`, `G` a compact Lie group and `H ⊆ K` closed (Bredon, *Introduction to Compact
Transformation Groups*, Section V.4: the deformation of Lemma V.4.1 commutes with right
multiplication by `S`). -/
theorem contractibleSpace_straighteningGroup_quotient (hG : IsFiniteDimRealLieGroup G) :
    ContractibleSpace (straighteningGroup hHK ⧸ (straighteningHom hHK).range) := by
  have := isTopologicalGroup_straighteningGroup hHK hH hK
  obtain ⟨Φ, h0, h1, -, hmul⟩ := exists_equivariantDeformation_straighteningGroup hHK hH hK hG
  exact contractibleSpace_quotient_of_deformation Φ hmul h0 h1

include hH hK in
/-- **Cross sections of `Homeo_I^G(M_π) → Homeo_I^G(M_π) ⧸ [N(H) ∩ N(K)]/H`** for the canonical
projection `π : G/H → G/K`, `G` a compact Lie group and `H ⊆ K` closed. -/
theorem exists_section_straighteningGroup_quotient (hG : IsFiniteDimRealLieGroup G) :
    ∃ sec : C(straighteningGroup hHK ⧸ (straighteningHom hHK).range, straighteningGroup hHK),
      ∀ q, (sec q : straighteningGroup hHK ⧸ (straighteningHom hHK).range) = q := by
  have := isTopologicalGroup_straighteningGroup hHK hH hK
  obtain ⟨Φ, -, h1, -, hmul⟩ := exists_equivariantDeformation_straighteningGroup hHK hH hK hG
  exact exists_section_quotient_of_deformation Φ hmul h1

include hH hK in
/-- **Local cross sections of `Homeo_I^G(M_π) → Homeo_I^G(M_π) ⧸ [N(H) ∩ N(K)]/H`**, the
hypothesis of Theorem V.3.1 of Bredon, *Introduction to Compact Transformation Groups* (p. 234),
for the canonical projection `π : G/H → G/K`, `G` a compact Lie group and `H ⊆ K` closed. -/
theorem exists_localSection_straighteningGroup_quotient (hG : IsFiniteDimRealLieGroup G)
    (q : straighteningGroup hHK ⧸ (straighteningHom hHK).range) :
    ∃ U : Set (straighteningGroup hHK ⧸ (straighteningHom hHK).range), IsOpen U ∧ q ∈ U ∧
      ∃ τ : U → straighteningGroup hHK, Continuous τ ∧
        ∀ u, (τ u : straighteningGroup hHK ⧸ (straighteningHom hHK).range) = u := by
  obtain ⟨sec, hsec⟩ := exists_section_straighteningGroup_quotient hHK hH hK hG
  exact ⟨univ, isOpen_univ, mem_univ q, fun u => sec u, sec.continuous.comp continuous_subtype_val,
    fun u => hsec u⟩

end Canonical

/-! ### A general equivariant map `π = R_a` -/

section General

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H K : Subgroup G} (a : G) (ha : ∀ h ∈ H, a * h * a⁻¹ ∈ K)

set_option quotPrecheck false in
local notation "πa" => (homogeneousMap H K a ha).toContinuousMap

omit [CompactSpace G] in
theorem straighteningGroupHomeomorph_mul (φ ψ : straighteningGroup (le_conjSubgroup a ha)) :
    straighteningGroupHomeomorph a ha (φ * ψ) =
      straighteningGroupHomeomorph a ha φ * straighteningGroupHomeomorph a ha ψ :=
  Subtype.ext (map_mul (homeomorphConjEquiv (cylinderConjHomeomorph a ha)) φ.1 ψ.1)

omit [CompactSpace G] in
theorem straighteningGroupHomeomorph_symm_mul (φ ψ : equivariantHomeomorphOver G (height πa)) :
    (straighteningGroupHomeomorph a ha).symm (φ * ψ) =
      (straighteningGroupHomeomorph a ha).symm φ * (straighteningGroupHomeomorph a ha).symm ψ := by
  apply (straighteningGroupHomeomorph a ha).injective
  rw [straighteningGroupHomeomorph_mul, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply,
    Homeomorph.apply_symm_apply]

omit [CompactSpace G] in
theorem mem_straighteningSubgroup_iff (ψ : equivariantHomeomorphOver G (height πa)) :
    ψ ∈ straighteningSubgroup a ha ↔
      (straighteningGroupHomeomorph a ha).symm ψ ∈
        (straighteningHom (le_conjSubgroup a ha)).range := by
  set E := straighteningGroupHomeomorph a ha
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, by rw [straighteningHomOf_apply, E.symm_apply_apply]⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [straighteningHomOf_apply, hn, E.apply_symm_apply]⟩

variable (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))

include hH hK in
/-- **The Straightening Lemma for `S(π)`, equivariantly.** For a compact Lie group `G`, closed
subgroups `H`, `K` and an equivariant map `π = R_a : G/H → G/K`, there is a strong deformation
retraction `Φ` of `T = Homeo_I^G(M_π)` onto `S = S(π)` (Bredon, *Introduction to Compact
Transformation Groups*, p. 242) that commutes with right multiplication by `S`:
`Φ(t, φ s) = Φ(t, φ) s`. -/
theorem exists_equivariantDeformation_straighteningSubgroup (hG : IsFiniteDimRealLieGroup G) :
    ∃ Φ : C(I × equivariantHomeomorphOver G (height πa), equivariantHomeomorphOver G (height πa)),
      (∀ φ, Φ (0, φ) = φ) ∧ (∀ φ, Φ (1, φ) ∈ straighteningSubgroup a ha) ∧
      (∀ t, ∀ φ ∈ straighteningSubgroup a ha, Φ (t, φ) = φ) ∧
      ∀ t φ, ∀ s ∈ straighteningSubgroup a ha, Φ (t, φ * s) = Φ (t, φ) * s := by
  obtain ⟨Φ, h0, h1, hfix, hmul⟩ := exists_equivariantDeformation_straighteningGroup
    (le_conjSubgroup a ha) hH (isClosed_conjSubgroup hK a) hG
  set E := straighteningGroupHomeomorph a ha
  refine ⟨⟨fun p => E (Φ (p.1, E.symm p.2)), E.continuous.comp
      (Φ.continuous.comp (continuous_fst.prodMk (E.symm.continuous.comp continuous_snd)))⟩,
    fun φ => ?_, fun φ => ?_, fun t φ hφ => ?_, fun t φ s hs => ?_⟩
  · change E (Φ (0, E.symm φ)) = φ
    rw [h0, E.apply_symm_apply]
  · change E (Φ (1, E.symm φ)) ∈ straighteningSubgroup a ha
    rw [mem_straighteningSubgroup_iff, E.symm_apply_apply]
    exact h1 _
  · change E (Φ (t, E.symm φ)) = φ
    rw [hfix t _ ((mem_straighteningSubgroup_iff a ha φ).1 hφ), E.apply_symm_apply]
  · change E (Φ (t, E.symm (φ * s))) = E (Φ (t, E.symm φ)) * s
    rw [straighteningGroupHomeomorph_symm_mul,
      hmul t _ _ ((mem_straighteningSubgroup_iff a ha s).1 hs), straighteningGroupHomeomorph_mul,
      E.apply_symm_apply]

include hH hK in
/-- **`Homeo_I^G(M_π) ⧸ S(π)` is contractible.** For a compact Lie group `G`, closed subgroups
`H`, `K` and an equivariant map `π = R_a : G/H → G/K`, the coset space `T ⧸ S` of
`T = Homeo_I^G(M_π)` by `S = S(π)` (the book's `S\T`) is contractible (Bredon, *Introduction to
Compact Transformation Groups*, Section V.4: the deformation of Lemma V.4.1 commutes with right
multiplication by `S`). -/
theorem contractibleSpace_straighteningSubgroup_quotient (hG : IsFiniteDimRealLieGroup G) :
    ContractibleSpace
      (equivariantHomeomorphOver G (height πa) ⧸ straighteningSubgroup a ha) := by
  have := t2Space_cylinder (hHK := le_conjSubgroup a ha) hH (isClosed_conjSubgroup hK a)
  have : T2Space (TauCeti.MappingCylinder πa) :=
    (cylinderConjHomeomorph a ha).symm.isEmbedding.t2Space
  have := MappingCylinder.compactSpace πa
  obtain ⟨Φ, h0, h1, -, hmul⟩ := exists_equivariantDeformation_straighteningSubgroup a ha hH hK hG
  exact contractibleSpace_quotient_of_deformation Φ hmul h0 h1

include hH hK in
/-- **Cross sections of `Homeo_I^G(M_π) → Homeo_I^G(M_π) ⧸ S(π)`.** For a compact Lie group `G`,
closed subgroups `H`, `K` and an equivariant map `π = R_a : G/H → G/K`, the projection
`T → T ⧸ S` of `T = Homeo_I^G(M_π)` onto its coset space by `S = S(π)` has a cross section. -/
theorem exists_section_straighteningSubgroup_quotient (hG : IsFiniteDimRealLieGroup G) :
    ∃ sec : C(equivariantHomeomorphOver G (height πa) ⧸ straighteningSubgroup a ha,
        equivariantHomeomorphOver G (height πa)),
      ∀ q, (sec q : equivariantHomeomorphOver G (height πa) ⧸ straighteningSubgroup a ha) = q := by
  have := t2Space_cylinder (hHK := le_conjSubgroup a ha) hH (isClosed_conjSubgroup hK a)
  have : T2Space (TauCeti.MappingCylinder πa) :=
    (cylinderConjHomeomorph a ha).symm.isEmbedding.t2Space
  have := MappingCylinder.compactSpace πa
  obtain ⟨Φ, -, h1, -, hmul⟩ := exists_equivariantDeformation_straighteningSubgroup a ha hH hK hG
  exact exists_section_quotient_of_deformation Φ hmul h1

include hH hK in
/-- **Local cross sections of `Homeo_I^G(M_π) → Homeo_I^G(M_π) ⧸ S(π)`**, the hypothesis of
Theorem V.3.1 of Bredon, *Introduction to Compact Transformation Groups* (p. 234), for
`T = Homeo_I^G(M_π)` and `S = S(π)`, `π = R_a : G/H → G/K`, `G` a compact Lie group. -/
theorem exists_localSection_straighteningSubgroup_quotient (hG : IsFiniteDimRealLieGroup G)
    (q : equivariantHomeomorphOver G (height πa) ⧸ straighteningSubgroup a ha) :
    ∃ U : Set (equivariantHomeomorphOver G (height πa) ⧸ straighteningSubgroup a ha),
      IsOpen U ∧ q ∈ U ∧ ∃ τ : U → equivariantHomeomorphOver G (height πa), Continuous τ ∧
        ∀ u, (τ u : equivariantHomeomorphOver G (height πa) ⧸ straighteningSubgroup a ha) = u := by
  obtain ⟨sec, hsec⟩ := exists_section_straighteningSubgroup_quotient a ha hH hK hG
  exact ⟨univ, isOpen_univ, mem_univ q, fun u => sec u, sec.continuous.comp continuous_subtype_val,
    fun u => hsec u⟩

end General

end TopComb
