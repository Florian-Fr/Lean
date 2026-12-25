module

public import TopComb.EquivariantHopf.ExtensionClasses.RelativeOrbitTypes

/-!
# Homotopies of equivariant maps with a prescribed restriction to a subcomplex

Let `(X, A)` be a relative `G`-complex for a compact Lie group `G` and let `Y` be a `G`-space which
satisfy the assumptions of the relative form of the equivariant Hopf theorem
(`TopComb.RelativeExtensionAssumptions`). Two `G`-maps `f₁, f₂ : X → Y` with `G`-homotopic
restrictions to `A` have the classes `(f₁^H)^* O_H, (f₂^H)^* O_H ∈ H^{n(H)}(X^H; ℤ)`, for the
isotropy groups `H` in `Φ(G, X ∖ A, Y)`. For closed connected oriented manifolds `X^H` and `Y^H` of
dimension `n(H)` these are the degrees of `f₁^H` and `f₂^H`. The classes determine whether a
`G`-homotopy on `A` extends to `X` if the homomorphism
`𝔥^{n(H)}_{W(H)}(X^H, X^{>H} ∪ A^H; π_{n(H)} Y^H) → H^{n(H)}(X^H; ℤ)` is injective for all these
`H`. This condition is stronger than `TopComb.RelativeOrbitInjective`, in which
`H^{n(H)}(X^H, A^H; ℤ)` takes the place of `H^{n(H)}(X^H; ℤ)`.

The statements combine Remark 5.5 with the setting of Theorems 3.2′ and 5.5 in A. Kushkuley and
Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*, Lecture Notes in Math. 1632,
Springer, 1996, pp. 54 and 106–108, where maps with homotopic restrictions to `A` are compared by
their degrees.

* `TopComb.RelativeOrbitDegreeInjective`: the condition for one subgroup;
  `TopComb.RelativeOrbitDegreeInjective.relativeOrbitInjective`: it implies the relative form of
  (5.25); `TopComb.relativeOrbitDegreeInjective_empty_iff`: for `A = ∅` the two agree.
* `TopComb.RelativeExtensionAssumptions.exists_homotopy_extension_iff`: a `G`-homotopy on `A`
  extends to `X` if and only if the classes agree.
* `TopComb.RelativeExtensionAssumptions.equivariantHomotopicRel_iff_integralPullback`: the case of
  maps that agree on `A` and homotopies relative to `A`.
* `TopComb.RelativeExtensionAssumptions.relativeOrbitDegreeInjective_iff`: the equivalence for each
  `H`.
* `TopComb.RelativeExtensionAssumptions.exists_integralPullback_sub_eq`: realization of classes.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Set Topology unitInterval

namespace TopComb

open RelGCWComplex (isotropyIn)

variable {G : Type} [Group G] {X Y : Type} [MulAction G X] [MulAction G Y]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [FiniteFixedOrbits G]
  [TopologicalSpace X] [T2Space X] [ContinuousSMul G X]
  [TopologicalSpace Y] [ContinuousSMul G Y] {A : Set X}

section Orbit

variable (K : RelGCWComplex.{0, 0} G (univ : Set X) A) {H : Subgroup G} {q : ℕ}

/-- **The condition for the classification by the classes on `X^H`**, for a subgroup `H` with finite
`W(H)`, `n(H) = q + 1` and a generator of `H^{n(H)}(Y^H; ℤ) ≅ ℤ`: the map
`𝔥^{n(H)}_{W(H)}(X^H, X^{>H} ∪ A^H; H_{n(H)}(Y^H)) → H^{n(H)}(X^H; ℤ)` is injective. -/
def RelativeOrbitDegreeInjective (hHc : IsClosed (H : Set G)) (hW : Finite (NormalizerQuotient H))
    (hdim : MulAction.fixedPoints H X ⊆ A ∪ fixedAbove H X ∪ K.skeletonLT (q + 2))
    (o : CohomologyOrientation (MulAction.fixedPoints H Y) (q + 1)) : Prop :=
  haveI := discreteTopology_normalizerQuotient hHc
  Function.Injective ((relativeOrbitComplex K hHc).absoluteForgetClass
    (univ_subset_relativeOrbitComplex K hHc hdim) o)

variable {K}

/-- The condition for the classes on `X^H` implies the relative form of (5.25). -/
theorem RelativeOrbitDegreeInjective.relativeOrbitInjective {hHc : IsClosed (H : Set G)}
    {hW : Finite (NormalizerQuotient H)}
    {hdim : MulAction.fixedPoints H X ⊆ A ∪ fixedAbove H X ∪ K.skeletonLT (q + 2)}
    {o : CohomologyOrientation (MulAction.fixedPoints H Y) (q + 1)}
    (h : RelativeOrbitDegreeInjective K hHc hW hdim o) : RelativeOrbitInjective K hHc hW hdim o :=
  haveI := discreteTopology_normalizerQuotient hHc
  (relativeOrbitComplex K hHc).tripleForgetClass_injective_of_absolute _ _ _ h

/-- For `A = ∅` the condition for the classes on `X^H` is the relative form of (5.25), and so by
`TopComb.relativeOrbitInjective_empty_iff` the condition (5.25). -/
theorem relativeOrbitDegreeInjective_empty_iff {K : RelGCWComplex.{0, 0} G (univ : Set X) ∅}
    {hHc : IsClosed (H : Set G)} {hW : Finite (NormalizerQuotient H)}
    {hdim : MulAction.fixedPoints H X ⊆ ∅ ∪ fixedAbove H X ∪ K.skeletonLT (q + 2)}
    {o : CohomologyOrientation (MulAction.fixedPoints H Y) (q + 1)} :
    RelativeOrbitDegreeInjective K hHc hW hdim o ↔ RelativeOrbitInjective K hHc hW hdim o := by
  have := discreteTopology_normalizerQuotient hHc
  refine ⟨fun h ↦ h.relativeOrbitInjective, fun h ↦ ?_⟩
  have h1 : Function.Injective (pairToSpace (fixedTrace (∅ : Set X) H) (q + 1)) :=
    (pairToSpace_empty_bijective (U := MulAction.fixedPoints H X) (q + 1)).1
  intro a b hab
  have hc := (relativeOrbitComplex K hHc).pairToSpace_tripleForgetClass
    (univ_subset_relativeOrbitComplex K hHc hdim) (fixedTrace_subset ∅ H) o
  exact h (h1 ((hc a).trans (hab.trans (hc b).symm)))

end Orbit

namespace RelativeExtensionAssumptions

variable {K : RelGCWComplex.{0, 0} G (univ : Set X) A} {m : Subgroup G → ℕ}
  (P : RelativeExtensionAssumptions K Y m) (O : RelativeOrientations A Y m)

include P

/-- The step of the classification by the classes on the sets `X^H`: a `G`-homotopy on `A ∪ X(𝔉)`
extends to one on `A ∪ X(𝔉 ∪ (H))` if `(f₁^H)^* O_H = (f₂^H)^* O_H`. -/
theorem exists_isGHomotopyOnSet_addClass_of_integralPullback
    (H : relativeWeylSupport A Y (fun H ↦ m H + 1))
    (hinj : RelativeOrbitDegreeInjective K (isClosed_of_mem_isotropyTypesOff H.2.1) H.2.2.2
      (P.dim_le H H.2.1 H.2.2.2) (O H))
    {𝔉 : Set (Subgroup G)} (h𝔉 : IsClosedFamily 𝔉) (hH : H.1 ∉ 𝔉) (hH' : ∀ L, H.1 < L → L ∈ 𝔉)
    {f₁ f₂ : GMap G X Y} (hd : integralPullback (f₁.fixed H.1) (m H + 1) (O H).generator =
      integralPullback (f₂.fixed H.1) (m H + 1) (O H).generator) {h : I × X → Y}
    (hh : IsGHomotopyOnSet f₁ f₂ (A ∪ isotropyIn 𝔉) h) :
    ∃ h', IsGHomotopyOnSet f₁ f₂ (A ∪ isotropyIn (addClass 𝔉 H.1)) h' ∧
      ∀ t, ∀ x ∈ A ∪ isotropyIn (X := X) 𝔉, h' (t, x) = h (t, x) := by
  have hHc := isClosed_of_mem_isotropyTypesOff H.2.1
  have := H.2.2.2
  have := discreteTopology_normalizerQuotient hHc
  have := P.nonempty H H.2.1
  have hS := K.isSubcomplex_union_isotropyIn h𝔉
  rw [union_isotropyIn_addClass h𝔉 hH']
  refine hh.exists_union_fixedPoints hS.isClosed hS.smul_mem
    (fun x hx h ↦ stabilizer_eq_of_notMem hH' hx fun h' ↦ h (.inr h'))
    (isClosed_fixedPoints_of_subgroup H.1) ?_
  rw [preimage_union_isotropyIn hH hH' A]
  exact fun h' hc' hG h0 h1 _ ↦
    (relativeOrbitComplex K hHc).exists_equivariant_homotopy_of_absolute
      (univ_subset_relativeOrbitComplex K hHc (P.dim_le H H.2.1 H.2.2.2))
      (P.cyclicTarget H) (O H) (stabilizer_relativeOrbit H.1) hinj (fixedPointsMap_smul f₁.1 f₁.2 H)
      (fixedPointsMap_smul f₂.1 f₂.2 H) hd h' hc' hG h0 h1

/-- **Extension of `G`-homotopies from `A`.** Let `X ∖ A` have finitely many orbit types, and let
`𝔥^{n(H)}_{W(H)}(X^H, X^{>H} ∪ A^H; H_{n(H)}(Y^H)) → H^{n(H)}(X^H; ℤ)` be injective for all `H` in
`Φ(G, X ∖ A, Y)`. Let `h` be a `G`-homotopy between the restrictions of the `G`-maps
`f₁, f₂ : X → Y` to `A`. It extends to a `G`-homotopy between `f₁` and `f₂` if and only if
`(f₁^H)^* O_H = (f₂^H)^* O_H` in `H^{n(H)}(X^H; ℤ)` for all `H` in `Φ(G, X ∖ A, Y)`. -/
theorem exists_homotopy_extension_iff
    (hfin : (orbitTypeOf G '' Aᶜ : Set (OrbitType G)).Finite)
    (hinj : ∀ H : relativeWeylSupport A Y (fun H ↦ m H + 1),
      RelativeOrbitDegreeInjective K (isClosed_of_mem_isotropyTypesOff H.2.1) H.2.2.2
        (P.dim_le H H.2.1 H.2.2.2) (O H))
    {f₁ f₂ : GMap G X Y} {h : I × X → Y} (hh : IsGHomotopyOnSet f₁ f₂ A h) :
    (∃ F : f₁.1.Homotopy f₂.1, (∀ (g : G) t x, F (t, g • x) = g • F (t, x)) ∧
      ∀ t, ∀ x ∈ A, F (t, x) = h (t, x)) ↔
      ∀ H : relativeWeylSupport A Y (fun H ↦ m H + 1),
        integralPullback (f₁.fixed H.1) (m H + 1) (O H).generator =
          integralPullback (f₂.fixed H.1) (m H + 1) (O H).generator := by
  constructor
  · rintro ⟨F, hF, -⟩ H
    refine LinearMap.congr_fun (integralPullback_eq_of_homotopic ⟨?_⟩ _) _
    exact
      { toFun := fun p ↦ ⟨F (p.1, p.2), fun l ↦ (hF l p.1 p.2).symm.trans
          (congrArg (fun x ↦ F (p.1, x)) (p.2.2 l))⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun x ↦ Subtype.ext (F.map_zero_left x)
        map_one_left := fun x ↦ Subtype.ext (F.map_one_left x) }
  intro hd
  let R : Set X → Prop := fun S ↦ ∃ h' : I × X → Y, IsGHomotopyOnSet f₁ f₂ S h' ∧
    ∀ t, ∀ x ∈ A, h' (t, x) = h (t, x)
  suffices hP : R univ by
    obtain ⟨h', hh', hA⟩ := hP
    have hc : Continuous h' := by
      rw [← continuousOn_univ, ← univ_prod_univ]
      exact hh'.continuousOn
    exact ⟨{ toFun := h'
             continuous_toFun := hc
             map_zero_left := fun x ↦ hh'.map_zero x (mem_univ x)
             map_one_left := fun x ↦ hh'.map_one x (mem_univ x) },
      fun g t x ↦ hh'.map_smul g t x (mem_univ x), hA⟩
  refine isotropyTypesOff_induction (fun g _ hx ↦ K.smul_mem_base g hx)
    (fun H hH ↦ isClosed_of_mem_isotropyTypesOff hH) hfin ⟨h, hh, fun _ _ _ ↦ rfl⟩ ?_
  rintro 𝔉 H h𝔉 hi hH hH' ⟨h₁, hh₁, hA⟩
  suffices h' : ∃ h', IsGHomotopyOnSet f₁ f₂ (A ∪ isotropyIn (addClass 𝔉 H)) h' ∧
      ∀ t, ∀ x ∈ A ∪ isotropyIn (X := X) 𝔉, h' (t, x) = h₁ (t, x) by
    obtain ⟨h', h1, h2⟩ := h'
    exact ⟨h', h1, fun t x hx ↦ (h2 t x (.inl hx)).trans (hA t x hx)⟩
  by_cases hs : H ∈ relativeWeylSupport A Y (fun H ↦ m H + 1)
  · exact P.exists_isGHomotopyOnSet_addClass_of_integralPullback O ⟨H, hs⟩ (hinj ⟨H, hs⟩) h𝔉 hH hH'
      (hd ⟨H, hs⟩) hh₁
  · exact P.exists_isGHomotopyOnSet_addClass_of_notMem hi hs h𝔉 hH' hh₁

/-- **Classification of the extensions by the classes on `X^H`.** Let `X ∖ A` have finitely many
orbit types, and let
`𝔥^{n(H)}_{W(H)}(X^H, X^{>H} ∪ A^H; H_{n(H)}(Y^H)) → H^{n(H)}(X^H; ℤ)` be injective for all `H` in
`Φ(G, X ∖ A, Y)`. Two `G`-maps `f₁, f₂ : X → Y` which agree on `A` are `G`-homotopic relative to `A`
if and only if `(f₁^H)^* O_H = (f₂^H)^* O_H` for all `H` in `Φ(G, X ∖ A, Y)`. -/
theorem equivariantHomotopicRel_iff_integralPullback
    (hfin : (orbitTypeOf G '' Aᶜ : Set (OrbitType G)).Finite)
    (hinj : ∀ H : relativeWeylSupport A Y (fun H ↦ m H + 1),
      RelativeOrbitDegreeInjective K (isClosed_of_mem_isotropyTypesOff H.2.1) H.2.2.2
        (P.dim_le H H.2.1 H.2.2.2) (O H))
    {f₁ f₂ : GMap G X Y} (he : EqOn f₁.1 f₂.1 A) :
    EquivariantHomotopicRel G f₁.1 f₂.1 A ↔
      ∀ H : relativeWeylSupport A Y (fun H ↦ m H + 1),
        integralPullback (f₁.fixed H.1) (m H + 1) (O H).generator =
          integralPullback (f₂.fixed H.1) (m H + 1) (O H).generator :=
  P.exists_homotopy_extension_iff O hfin hinj (h := fun p ↦ f₁.1 p.2)
    ⟨by fun_prop, fun g _ x _ ↦ f₁.2 g x, fun _ _ ↦ rfl, fun _ h ↦ he h⟩

/-- **The equivalence for one subgroup.** Suppose that there is a `G`-map `X → Y`. For `H` in
`Φ(G, X ∖ A, Y)` the map
`𝔥^{n(H)}_{W(H)}(X^H, X^{>H} ∪ A^H; H_{n(H)}(Y^H)) → H^{n(H)}(X^H; ℤ)` is injective if and only if
any two `W(H)`-maps `f₁, f₂ : X^H → Y^H` which agree on `X^{>H} ∪ A^H` and satisfy
`f₁^* O_H = f₂^* O_H` are `W(H)`-homotopic relative to `X^{>H} ∪ A^H`. -/
theorem relativeOrbitDegreeInjective_iff (f : GMap G X Y)
    (H : relativeWeylSupport A Y (fun H ↦ m H + 1)) :
    RelativeOrbitDegreeInjective K (isClosed_of_mem_isotropyTypesOff H.2.1) H.2.2.2
        (P.dim_le H H.2.1 H.2.2.2) (O H) ↔
      ∀ f₁ f₂ : C(MulAction.fixedPoints H.1 X, MulAction.fixedPoints H.1 Y),
        (∀ (w : NormalizerQuotient H.1) x, f₁ (w • x) = w • f₁ x) →
        (∀ (w : NormalizerQuotient H.1) x, f₂ (w • x) = w • f₂ x) →
        EqOn f₁ f₂ (fixedTrace (A ∪ fixedAbove H.1 X) H.1) →
        integralPullback f₁ (m H + 1) (O H).generator =
          integralPullback f₂ (m H + 1) (O H).generator →
        EquivariantHomotopicRel (NormalizerQuotient H.1) f₁ f₂
          (fixedTrace (A ∪ fixedAbove H.1 X) H.1) := by
  have hHc := isClosed_of_mem_isotropyTypesOff H.2.1
  have := H.2.2.2
  have := discreteTopology_normalizerQuotient hHc
  have := P.nonempty H H.2.1
  exact (relativeOrbitComplex K hHc).absoluteForgetClass_injective_iff_homotopicRel
    (univ_subset_relativeOrbitComplex K hHc (P.dim_le H H.2.1 H.2.2.2)) (P.cyclicTarget H) (O H)
    (stabilizer_relativeOrbit H.1) ⟨f.fixed H.1, fixedPointsMap_smul f.1 f.2 H.1⟩

/-- **Realization.** Let `H` be in `Φ(G, X ∖ A, Y)`, let `f₂ : X → Y` be a `G`-map and
`u ∈ H^{n(H)}(X^H, X^{>H} ∪ A^H; ℤ)`. There is a `G`-map `f₁ : X → Y` which agrees with `f₂` on `A`
and on `X^{>H}` and satisfies `(f₁^H)^* O_H - (f₂^H)^* O_H = ω_H · j^* u`. -/
theorem exists_integralPullback_sub_eq (H : relativeWeylSupport A Y (fun H ↦ m H + 1))
    [Fintype (NormalizerQuotient H.1)] (f₂ : GMap G X Y)
    (u : integralPairCohomology (fixedTrace (A ∪ fixedAbove H.1 X) H.1) (m H + 1)) :
    ∃ f₁ : GMap G X Y, EqOn f₁.1 f₂.1 A ∧ EqOn f₁.1 f₂.1 (fixedAbove H.1 X) ∧
      integralPullback (f₁.fixed H.1) (m H + 1) (O H).generator -
          integralPullback (f₂.fixed H.1) (m H + 1) (O H).generator =
        absoluteWeightedNorm (MulAction.fixedPoints H.1 X)
          (orientationSign (G := NormalizerQuotient H.1) (O H)) (m H + 1)
            (pairToSpace _ (m H + 1) u) := by
  obtain ⟨f₁, h, h', hu⟩ := P.exists_fixedDifference_eq O H
    (mapsTo_translation_fixedTrace (fun g _ hx ↦ K.smul_mem_base g hx) H.1) f₂ u
  refine ⟨f₁, h, h', ?_⟩
  rw [← pairToSpace_fixedDifference h, hu, pairToSpace_weightedNorm, pairToSpace_pairToPair]

end RelativeExtensionAssumptions

end TopComb
