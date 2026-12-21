module

public import TopComb.TransformationGroups.AdmissiblePairs
public import TopComb.TransformationGroups.FamilyExtension
public import TomDieck.ChapterI.Section6

/-!
# Chapter I, Section 7: equivariant maps

Statements of Section 7 of Chapter I of T. tom Dieck, *Transformation Groups* (pp. 50–54). For
`G`-spaces `X` and `Y`, the `G`-subspace `I(X, Y) = {(x, y) | G_x ⊆ G_y}` of `X × Y` is
`TopComb.isotropyPairs G X Y`, its orbit space `M(X, Y)` is
`orbitRel.Quotient G (isotropyPairs G X Y)`, the map `q : M(X, Y) → X/G` is
`TopComb.isotropyPairsProj G X Y`, and the section `s_f` of a `G`-map `f` is
`TopComb.isotropyPairsSection f` (pp. 50–51). The pull-back of the orbit map `X → X/G` along `q` is
`TopComb.Pullback (isotropyPairsProj G X Y)`, the space of pairs `(m, x)` with `q m = G x`, and a
pair `(X, Y)` is admissible ((7.1), `TopComb.IsAdmissible`) when the canonical map
`I(X, Y) → M(X, Y) ×_{X/G} X` is a homeomorphism.

For (7.4), maps on subspaces are functions on the whole space which are continuous and equivariant
on the subspace. With `𝔉' = TopComb.familyAdjoin 𝔉 H = 𝔉 ∪ {K closed | g H g⁻¹ ⊆ K for some g}`,
the smallest closed family containing `𝔉` and `H` (`isClosedFamily_familyAdjoin`,
`familyAdjoin_subset`), the sets `X(𝔉)`, `X(𝔉')` and `X(𝔉')^H` are `familyPart X 𝔉`,
`familyPart X 𝔉'` and `familyPart X 𝔉' ∩ {y | H ⊆ G_y}`.
-/

@[expose] public section

open Set Topology MulAction TopComb

namespace TomDieck

section Maps

variable {G X Y : Type*} [Group G] [TopologicalSpace G] [MulAction G X] [MulAction G Y]
  [TopologicalSpace X] [TopologicalSpace Y]

/-- **Proposition I.(7.2)** (p. 51). Let `(X, Y)` be admissible. Then `f ↦ s_f` is a bijection
from the `G`-maps `X → Y` onto the sections of `q : M(X, Y) → X/G`, and two `G`-maps are
`G`-homotopic exactly when the corresponding sections are homotopic through sections of `q`. -/
theorem proposition_I_7_2 [ContinuousConstSMul G X] (h : IsAdmissible G X Y) :
    Function.Bijective (fun f : EquivariantMap G X Y =>
      (⟨isotropyPairsSection f, isotropyPairsProj_isotropyPairsSection f⟩ :
        {s : C(orbitRel.Quotient G X, orbitRel.Quotient G (isotropyPairs G X Y)) //
          ∀ b, isotropyPairsProj G X Y (s b) = b})) ∧
    ∀ f₀ f₁ : EquivariantMap G X Y, EquivariantHomotopic f₀ f₁ ↔
      ContinuousMap.HomotopicWith (isotropyPairsSection f₀) (isotropyPairsSection f₁)
        fun s => ∀ b, isotropyPairsProj G X Y (s b) = b :=
  ⟨h.bijective_isotropyPairsSection, h.equivariantHomotopic_iff⟩

/-- **Proposition I.(7.3)** (p. 52). For a compact group `G` and Hausdorff `G`-spaces `X` and
`Y`, the pair `(X, Y)` is admissible. -/
theorem proposition_I_7_3 [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G X]
    [ContinuousSMul G Y] [T2Space X] [T2Space Y] : IsAdmissible G X Y :=
  isAdmissible_of_compactSpace

/-- **Exercise I.(7.5).1** (p. 53), the statements left open in the proof of (7.2), for a space
`T` with trivial action in place of `I = [0, 1]`. If `(X, Y)` is admissible, so is `(X × T, Y)`;
and `M(X × T, Y) ≅ M(X, Y) × T`, under which the map `q` of `(X × T, Y)`, followed by
`(X × T)/G → X/G × T`, becomes `q × id`. -/
theorem exercise_I_7_5_1 [ContinuousSMul G X] [ContinuousSMul G Y] (h : IsAdmissible G X Y)
    {T : Type*} [TopologicalSpace T] [MulAction G T] (hT : ∀ (g : G) (t : T), g • t = t) :
    IsAdmissible G (X × T) Y ∧
      ∃ e : orbitRel.Quotient G (isotropyPairs G (X × T) Y) ≃ₜ
          orbitRel.Quotient G (isotropyPairs G X Y) × T,
        ∀ m, orbitFst (isotropyPairsProj G (X × T) Y m) = isotropyPairsProj G X Y (e m).1 ∧
          orbitSnd hT (isotropyPairsProj G (X × T) Y m) = (e m).2 :=
  ⟨h.prod_trivial hT, isotropyPairsQuotientProdHomeomorph hT, isotropyPairsProj_prod hT⟩

/-- **Exercise I.(7.5).3** (p. 53), first part. If `p : X → B` is a principal `G`-bundle, every
pair `(X, Y)` is admissible, and `I(X, Y) = X × Y`, so that `M(X, Y) = (X × Y)/G`. -/
theorem exercise_I_7_5_3 [IsTopologicalGroup G] [ContinuousSMul G Y] {B : Type*}
    [TopologicalSpace B] {p : X → B} (hp : HasEquivariantCharts G p) :
    IsAdmissible G X Y ∧ ∀ z : X × Y, z ∈ isotropyPairs G X Y :=
  hp.isAdmissible

end Maps

/-! ### Induction over orbit types -/

section Induction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- `𝔉'` is a family when `𝔉` is one and `H` is closed. -/
theorem isIsotropyFamily_familyAdjoin {F : Set (Subgroup G)} (hF : IsIsotropyFamily F)
    (H : Subgroup G) : IsIsotropyFamily (familyAdjoin F H) := by
  refine ⟨fun K hK => ?_, fun K hK K' g hK' => ?_⟩
  · rcases hK with hK | hK
    · exact hF.1 K hK
    · exact hK.1
  · rcases hK with hK | ⟨hKc, a, ha⟩
    · exact Or.inl (hF.2 K hK K' g hK')
    · refine Or.inr ⟨?_, g⁻¹ * a, fun h hh => ?_⟩
      · have : (K' : Set G) = (fun k => g * k * g⁻¹) ⁻¹' K := by
          ext k
          exact hK' k
        rw [this]
        exact hKc.preimage (by fun_prop)
      · rw [hK']
        simpa [mul_assoc] using ha h hh

omit [IsTopologicalGroup G] in
/-- `𝔉'` is a closed family when `𝔉` is one. -/
theorem isClosedFamily_familyAdjoin {F : Set (Subgroup G)} (hF : IsClosedFamily F)
    (H : Subgroup G) : IsClosedFamily (familyAdjoin F H) := by
  rintro K (hK | ⟨-, a, ha⟩) K' hKK' hK'c
  · exact Or.inl (hF K hK K' hKK' hK'c)
  · exact Or.inr ⟨hK'c, a, fun h hh => hKK' (ha h hh)⟩

omit [IsTopologicalGroup G] in
/-- `𝔉'` is the smallest closed family containing `𝔉` and `H`. -/
theorem familyAdjoin_subset {F F' : Set (Subgroup G)} (hF' : IsIsotropyFamily F')
    (hF'c : IsClosedFamily F') {H : Subgroup G} (hFF' : F ⊆ F') (hH : H ∈ F') :
    familyAdjoin F H ⊆ F' := by
  rintro K (hK | ⟨hKc, a, ha⟩)
  · exact hFF' hK
  · let L : Subgroup G := H.map (MulAut.conj a).toMonoidHom
    have hL : L ∈ F' := hF'.2 H hH L a⁻¹ fun k => by
      simp only [L, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      constructor
      · rintro ⟨h, hh, rfl⟩
        simpa [mul_assoc] using hh
      · intro hk
        exact ⟨a⁻¹ * k * a⁻¹⁻¹, hk, by simp [mul_assoc]⟩
    refine hF'c L hL K (fun k hk => ?_) hKc
    obtain ⟨h, hh, rfl⟩ := hk
    exact ha h hh

variable [CompactSpace G] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [MulAction G Y] [ContinuousSMul G X] [ContinuousSMul G Y] [T2Space X]
  [T2Space Y]

/-- **Proposition I.(7.4)** (pp. 52–53). Let `G` be compact, `𝔉` a closed family, `X` a strongly
locally trivial Hausdorff `G`-space, `H` maximal among the isotropy groups of `X` not in `𝔉`, and
`𝔉'` the smallest closed family containing `𝔉` and `H`. Let `f : X(𝔉) → Y` be a `G`-map. Then the
`G`-extensions `F : X(𝔉') → Y(𝔉')` of `f` correspond bijectively, by restriction, to the
`N H`-extensions `h : X(𝔉')^H → Y(𝔉')^H` of `f`:
* (restriction) a `G`-extension `F` of `f` maps `X(𝔉')` into `Y(𝔉')` and its restriction to
  `X(𝔉')^H` is an `N H`-extension of `f` with values in `Y(𝔉')^H`;
* (existence) every `N H`-extension `h` of `f` on `X(𝔉')^H` is the restriction of a `G`-extension
  of `f`;
* (uniqueness) two `G`-extensions of `f` which agree on `X(𝔉')^H` agree on `X(𝔉')`. -/
theorem proposition_I_7_4 (hX : IsStronglyLocallyTrivial G X) {F : Set (Subgroup G)}
    (hF : IsIsotropyFamily F) (hFc : IsClosedFamily F) {H : Subgroup G}
    (hmax : ∀ x : X, stabilizer G x ∉ F → H ≤ stabilizer G x → stabilizer G x = H)
    {f : X → Y} (hfc : ContinuousOn f (familyPart X F))
    (hf : ∀ (g : G), ∀ x ∈ familyPart X F, f (g • x) = g • f x) :
    (∀ E : X → Y, ContinuousOn E (familyPart X (familyAdjoin F H)) →
      (∀ (g : G), ∀ x ∈ familyPart X (familyAdjoin F H), E (g • x) = g • E x) →
      EqOn E f (familyPart X F) →
      MapsTo E (familyPart X (familyAdjoin F H)) (familyPart Y (familyAdjoin F H)) ∧
      ContinuousOn E (familyPart X (familyAdjoin F H) ∩ {y | H ≤ stabilizer G y}) ∧
      (∀ n ∈ Subgroup.normalizer (H : Set G),
        ∀ y ∈ familyPart X (familyAdjoin F H) ∩ {y | H ≤ stabilizer G y}, E (n • y) = n • E y) ∧
      MapsTo E (familyPart X (familyAdjoin F H) ∩ {y | H ≤ stabilizer G y})
        (familyPart Y (familyAdjoin F H) ∩ {y | H ≤ stabilizer G y})) ∧
    (∀ h : X → Y, ContinuousOn h (familyPart X (familyAdjoin F H) ∩ {y | H ≤ stabilizer G y}) →
      (∀ n ∈ Subgroup.normalizer (H : Set G),
        ∀ y ∈ familyPart X (familyAdjoin F H) ∩ {y | H ≤ stabilizer G y}, h (n • y) = n • h y) →
      (∀ y ∈ familyPart X (familyAdjoin F H) ∩ {y | H ≤ stabilizer G y},
        y ∈ familyPart X F → h y = f y) →
      ∃ E : X → Y, ContinuousOn E (familyPart X (familyAdjoin F H)) ∧
        (∀ (g : G), ∀ x ∈ familyPart X (familyAdjoin F H), E (g • x) = g • E x) ∧
        EqOn E f (familyPart X F) ∧
        EqOn E h (familyPart X (familyAdjoin F H) ∩ {y | H ≤ stabilizer G y})) ∧
    (∀ E₁ E₂ : X → Y,
      (∀ (g : G), ∀ x ∈ familyPart X (familyAdjoin F H), E₁ (g • x) = g • E₁ x) →
      (∀ (g : G), ∀ x ∈ familyPart X (familyAdjoin F H), E₂ (g • x) = g • E₂ x) →
      EqOn E₁ f (familyPart X F) → EqOn E₂ f (familyPart X F) →
      EqOn E₁ E₂ (familyPart X (familyAdjoin F H) ∩ {y | H ≤ stabilizer G y}) →
      EqOn E₁ E₂ (familyPart X (familyAdjoin F H))) := by
  have hF' := isIsotropyFamily_familyAdjoin hF H
  have hF'c := isClosedFamily_familyAdjoin hFc H
  have hA : IsClosed (familyPart X F) := (proposition_I_6_2 hX hF).1 hFc
  have hA' : IsClosed (familyPart X (familyAdjoin F H)) := (proposition_I_6_2 hX hF').1 hF'c
  -- `G`-maps on `X(𝔊)` enlarge isotropy groups
  have hstab : ∀ (E : X → Y),
      (∀ (g : G), ∀ x ∈ familyPart X (familyAdjoin F H), E (g • x) = g • E x) →
      ∀ x ∈ familyPart X (familyAdjoin F H), stabilizer G x ≤ stabilizer G (E x) :=
    fun E hE x hx k hk => by
      rw [mem_stabilizer_iff] at hk ⊢
      rw [← hE k x hx, hk]
  refine ⟨fun E hEc hE _ => ?_, fun h hhc hh hhf => ?_, fun E₁ E₂ h₁ h₂ hf₁ hf₂ hC => ?_⟩
  · have hmaps : MapsTo E (familyPart X (familyAdjoin F H)) (familyPart Y (familyAdjoin F H)) :=
      fun x hx => hF'c _ hx _ (hstab E hE x hx) (isClosed_stabilizer_of_t2 _)
    exact ⟨hmaps, hEc.mono inter_subset_left, fun n _ y hy => hE n y hy.1,
      fun y hy => ⟨hmaps hy.1, hy.2.trans (hstab E hE y hy.1)⟩⟩
  · obtain ⟨E, hEc, hE, hEf, hEh, -⟩ := exists_extension_of_fixedPoints hF.2 hmax hFc hA hA'
      hfc hf hhc hh hhf
    exact ⟨E, hEc, hE, hEf, hEh⟩
  · exact eqOn_of_eqOn_fixedPoints h₁ h₂ (hf₁.trans hf₂.symm) hC

end Induction

end TomDieck
