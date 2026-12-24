module

public import TopComb.Manifold.OrientationCover
public import TopComb.Cohomology.AlexanderDuality.Duality
public import TopComb.TransformationGroups.OrientableOrbitsSingular
public import TopComb.Cech.OrientationCoeff
public import TopComb.Cech.TopDegreeComponents
public import TopComb.Cech.UnitSpheres
public import TopComb.Cech.DoubleCoverCohomology
public import Mathlib.Logic.Small.Basic

/-!
# One end and compact sets in surfaces without first cohomology

Let `M` be a connected surface without boundary, not compact, with `Ȟ¹(M; ℤ₂) = 0`.

* `TopComb.Surface.exists_section_of_trivialDoubleCovers`: a two-sheeted covering of a space
  without nontrivial double covers has a section, so `M` is orientable
  (`TopComb.Surface.nonempty_homologicalOrientation`).
* `TopComb.Surface.subsingleton_cohomology_onePoint`: by Poincaré duality
  `Ȟ¹(M⁺, ∞; ℤ₂) ≅ H₁(M; ℤ₂) = 0` for the one-point compactification `M⁺`.
* `TopComb.Surface.exists_isCompact_of_trivialDoubleCovers_onePoint`: if `M⁺` has only trivial
  double covers, then the complement of a compact subset of `M` is not the union of two disjoint
  open sets neither of which is contained in a compact set: `M` has one end.
* `TopComb.Surface.trivialDoubleCoversOn_of_isPreconnected_compl`: a compact subset of `M` with
  connected complement has only trivial double covers.
-/

@[expose] public section

open Set Topology Function Filter CategoryTheory Limits TauCeti

noncomputable section

universe u

namespace TopComb.Surface

/-- **Sections of two-sheeted coverings.** Let `p : Q → X` be a surjective local homeomorphism whose
fibres are the orbits `{q, δ q}` of a fixed point free map `δ`. If `X` has only trivial double
covers, then `p` has a continuous section. -/
theorem exists_section_of_trivialDoubleCovers {X Q : Type*} [TopologicalSpace X]
    [TopologicalSpace Q] (hX : Cech.TrivialDoubleCoversOn (univ : Set X)) {p : Q → X}
    (hp : IsLocalHomeomorph p) (hs : Surjective p) {δ : Q → Q} (hδ : Continuous δ)
    (hpδ : ∀ q, p (δ q) = p q) (hne : ∀ q, δ q ≠ q) (hδδ : ∀ q, δ (δ q) = q)
    (hfib : ∀ q q', p q' = p q → q' = q ∨ q' = δ q) :
    ∃ s : X → Q, Continuous s ∧ ∀ x, p (s x) = x := by
  classical
  choose q hq using hs
  choose e he hpe using fun x => hp (q x)
  let σ : X → X → Q := fun x => (e x).symm
  have hmem : ∀ x, x ∈ (e x).target := fun x => by
    have := (e x).map_source (he x); rwa [← hpe x, hq x] at this
  have hpσ : ∀ x, ∀ y ∈ (e x).target, p (σ x y) = y := fun x y hy => by
    rw [hpe x]; exact (e x).right_inv hy
  have hσx : ∀ x, σ x x = q x := fun x => by
    have := (e x).left_inv (he x)
    rwa [← hpe x, hq x] at this
  have hσc : ∀ x, ∀ y ∈ (e x).target, ContinuousAt (σ x) y := fun x y hy =>
    (e x).symm.continuousAt hy
  -- two sections through the same point agree near it
  have key : ∀ (y : X) (f g : X → Q), ContinuousAt f y → ContinuousAt g y →
      (∀ᶠ z in 𝓝 y, p (f z) = p (g z)) → f y = g y → ∀ᶠ z in 𝓝 y, f z = g z := by
    intro y f g hf hg hfg h
    obtain ⟨c, hc, hpc⟩ := hp (f y)
    filter_upwards [hf.eventually_mem (c.open_source.mem_nhds hc),
      hg.eventually_mem (c.open_source.mem_nhds (h ▸ hc)), hfg] with z h1 h2 h3
    rw [hpc] at h3
    exact c.injOn h1 h2 h3
  let t : X → X → ZMod 2 := fun x y => if σ x y = q y then 0 else 1
  have htself : ∀ x, t x x = 0 := fun x => ite_eq_left (hσx x)
  have hcase : ∀ x, ∀ y ∈ (e x).target, σ x y = q y ∨ σ x y = δ (q y) := fun x y hy =>
    hfib _ _ (by rw [hpσ x y hy, hq])
  obtain ⟨m, hm⟩ := hX t fun x _ => by
    filter_upwards [(e x).open_target.mem_nhds (hmem x)] with y hy
    have hy' := (e x).open_target.mem_nhds hy
    have hy'' := (e y).open_target.mem_nhds (hmem y)
    have hpp : ∀ᶠ z in 𝓝 y, p (σ x z) = p (σ y z) := by
      filter_upwards [hy', hy''] with z h1 h2
      rw [hpσ x z h1, hpσ y z h2]
    rcases hcase x y hy with h | h
    · filter_upwards [key y _ _ (hσc x y hy) (hσc y y (hmem y)) hpp (h.trans (hσx y).symm)]
        with z hz
      simp only [t, hz, h, htself, sub_self, ite_true]
    · have h1 := key y (σ x) (fun z => δ (σ y z)) (hσc x y hy)
        (hδ.continuousAt.comp (hσc y y (hmem y))) (hpp.mono fun z hz => by rw [hpδ, hz])
        (by rw [h, hσx])
      filter_upwards [h1, hy''] with z hz hzy
      have h2 : ¬ σ x y = q y := by rw [h]; exact hne _
      rw [htself, sub_zero]
      simp only [t, ite_eq_right h2]
      rcases hcase y z hzy with h3 | h3
      · rw [hz, h3, ite_eq_right (hne _), ite_eq_left rfl, sub_zero]
      · rw [hz, h3, hδδ, ite_eq_left rfl, ite_eq_right (hne _)]; decide
  refine ⟨fun y => if m y = 0 then q y else δ (q y), ?_, fun x => ?_⟩
  · refine continuous_iff_continuousAt.2 fun x => ?_
    have h1 : ∀ᶠ y in 𝓝 x, (if m y = 0 then q y else δ (q y)) =
        if m x = 0 then σ x y else δ (σ x y) := by
      filter_upwards [hm x (mem_univ x), (e x).open_target.mem_nhds (hmem x)] with y hy hyt
      rw [htself, zero_add] at hy
      have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases hcase x y hyt with h | h
      · simp only [t, h, ite_true, zero_add] at hy
        rw [hy, h]
      · have h2 : ¬ σ x y = q y := by rw [h]; exact hne _
        simp only [t, ite_eq_right h2] at hy
        rcases h01 (m x) with h3 | h3 <;> rcases h01 (m y) with h4 | h4 <;>
          rw [h3, h4] at hy ⊢ <;> simp [h, hδδ] at hy ⊢
    refine ContinuousAt.congr ?_ (h1.mono fun y hy => hy.symm)
    split_ifs
    · exact hσc x x (hmem x)
    · exact hδ.continuousAt.comp (hσc x x (hmem x))
  · dsimp only
    split_ifs
    · exact hq x
    · rw [hpδ, hq]

/-- **Orientability.** A manifold with only trivial double covers has a homological orientation. -/
theorem nonempty_homologicalOrientation {M E : Type u} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {d : ℕ}
    (hd : Module.finrank ℝ E = d) (hM : Cech.TrivialDoubleCoversOn (univ : Set M)) :
    Nonempty (HomologicalOrientation M E d) := by
  obtain ⟨s, hs, hps⟩ := exists_section_of_trivialDoubleCovers hM
    (OrientationCover.isCoveringMap_proj (M := M) (E := E) (d := d)).isLocalHomeomorph
    (OrientationCover.surjective_proj hd) OrientationCover.deck.continuous
    OrientationCover.proj_deck (OrientationCover.deck_ne_self hd) OrientationCover.deck_deck
    fun q q' h => OrientationCover.eq_or_eq_deck hd h
  have h1 : ∀ x, ∃ z : LocalOrientation M x d, s x = ⟨x, z⟩ := fun x => by
    have h := hps x
    generalize s x = p at h
    obtain ⟨y, o⟩ := p
    obtain rfl : y = x := h
    exact ⟨o, rfl⟩
  choose z hz using h1
  exact ⟨OrientationCover.homologicalOrientationOfContinuous z (by simpa only [← hz] using hs)⟩

/-- **Cohomology with compact supports in degree one.** Let `M` be a Hausdorff second countable
surface without boundary with `Ȟ¹(M; ℤ₂) = 0`. Then `Ȟ¹(M⁺, ∞; ℤ₂) = 0` by Poincaré duality. -/
theorem subsingleton_cohomology_onePoint {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    (hT : Cech.TrivialDoubleCoversOn (univ : Set M)) :
    Subsingleton (Cech.cohomology PUnit.{1} (OnePoint M) {OnePoint.infty}
      (Smith.fieldCoeff.{0, 0} (ZMod 2)) 1) := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hX : Cech.IsLocallyEuclidean 2 M := Cech.isLocallyEuclidean_of_chartedSpace
  have := hX.locallyCompactSpace
  obtain ⟨o⟩ := nonempty_homologicalOrientation hE hT
  have h1 := (Cech.subsingleton_cohomology_one_iff_isZero_singularHomology hX).1
    hT.subsingleton_cohomology_one
  have h2 := (TopCat.isZero_singularHomology_modTwo_iff (TopCat.of M) 1).2
    (h1.of_iso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).mapIso
      (ULift.moduleEquiv : ULift.{0} (ZMod 2) ≃ₗ[ZMod 2] ZMod 2).toModuleIso).app _))
  rw [ModuleCat.isZero_iff_subsingleton] at h2
  have h3 := AlexanderDuality.bijective_duality o hE (Cech.modCoeff.{0} 2)
    (Z := TopCat.of (OnePoint M)) (j := TopCat.ofHom ⟨OnePoint.some, OnePoint.continuous_coe⟩)
    OnePoint.isOpenEmbedding_coe (C := {OnePoint.infty}) (OnePoint.compl_range_coe) 1 1 rfl
  have h4 : Subsingleton (Cech.cohomology PUnit.{1} (OnePoint M) {OnePoint.infty}
      (Cech.modCoeff.{0} 2) 1) := ⟨fun a b => h3.1 (@Subsingleton.elim _ h2 _ _)⟩
  exact (Cech.modCohomologyIso (G := PUnit.{1}) 2 .rel
    ({OnePoint.infty} : Set (OnePoint M)) 1).toLinearEquiv.toEquiv.subsingleton

/-- **One end.** Let the one-point compactification of the connected space `M` have only trivial
double covers. If the complement of a compact set is the union of two disjoint open sets `V`, `R`,
then one of them lies in a compact set. -/
theorem exists_isCompact_of_trivialDoubleCovers_onePoint {M : Type*} [TopologicalSpace M]
    [PreconnectedSpace M] (hT : Cech.TrivialDoubleCoversOn (univ : Set (OnePoint M)))
    {K V R : Set M} (hK : IsCompact K) (hKc : IsClosed K) (hV : IsOpen V) (hR : IsOpen R)
    (hVR : Disjoint V R) (hu : V ∪ R = Kᶜ) : ∃ L, IsCompact L ∧ (V ⊆ L ∨ R ⊆ L) := by
  classical
  let f : OnePoint M → ZMod 2 := fun y => if y ∈ ((↑) : M → OnePoint M) '' V then 1 else 0
  let t : OnePoint M → OnePoint M → ZMod 2 := fun x y => if x = OnePoint.infty then f y else 0
  have hcoe : ∀ {S : Set M} (y : M), (y : OnePoint M) ∈ ((↑) : M → OnePoint M) '' S ↔ y ∈ S :=
    fun y => OnePoint.coe_injective.mem_set_image
  obtain ⟨m, hm⟩ := hT t fun x _ => by
    induction x using OnePoint.rec with
    | infty =>
      have h1 : (((↑) : M → OnePoint M) '' K)ᶜ ∈ 𝓝 (OnePoint.infty : OnePoint M) :=
        ((OnePoint.isOpen_compl_image_coe).2 ⟨hKc, hK⟩).mem_nhds (by simp)
      filter_upwards [h1] with y hy
      induction y using OnePoint.rec with
      | infty => simp [t]
      | coe y =>
        rw [mem_compl_iff, hcoe] at hy
        have ht : ∀ z, t y z = 0 := fun z => ite_eq_right (OnePoint.coe_ne_infty y)
        have hy' : y ∈ V ∪ R := hu ▸ hy
        have h2 : ∀ S : Set M, IsOpen S → y ∈ S →
            ((↑) : M → OnePoint M) '' S ∈ 𝓝 (y : OnePoint M) :=
          fun S hS h => (OnePoint.isOpenEmbedding_coe.isOpenMap S hS).mem_nhds ⟨y, h, rfl⟩
        have hinf : ∀ z, t OnePoint.infty z = f z := fun z => ite_eq_left rfl
        rcases hy' with h | h
        · filter_upwards [h2 V hV h] with z hz
          rw [ht, ht, hinf, hinf]
          simp only [f, ite_eq_left hz, ite_eq_left ((hcoe y).2 h)]
        · filter_upwards [h2 R hR h] with z hz
          obtain ⟨z, hz, rfl⟩ := hz
          rw [ht, ht, hinf, hinf]
          simp only [f, hcoe, ite_eq_right (disjoint_right.1 hVR hz),
            ite_eq_right (disjoint_right.1 hVR h)]
    | coe x =>
      filter_upwards [OnePoint.isOpenEmbedding_coe.isOpen_range.mem_nhds ⟨x, rfl⟩] with y hy
      obtain ⟨y, rfl⟩ := hy
      simp [t]
  -- the section is constant on `M`
  rcases isEmpty_or_nonempty M with _ | ⟨⟨x₀⟩⟩
  · exact ⟨∅, isCompact_empty, .inl fun x => isEmptyElim x⟩
  have hc : ∀ y : M, m y = m x₀ := fun y =>
    Cech.eq_of_eventually_eq (isPreconnected_univ (α := M)) (f := fun y => m y) (fun x _ => by
      rw [nhdsWithin_univ]
      have h := (OnePoint.continuous_coe (X := M)).continuousAt.eventually (hm x (mem_univ _))
      filter_upwards [h] with y hy
      simpa [t] using hy) (mem_univ x₀) (mem_univ y)
  have h1 := (OnePoint.tendsto_coe_infty (X := M)).eventually (hm OnePoint.infty (mem_univ _))
  obtain ⟨L, ⟨-, hL⟩, hL'⟩ := hasBasis_coclosedCompact.eventually_iff.1 h1
  by_cases hV' : V ⊆ L
  · exact ⟨L, hL, .inl hV'⟩
  · obtain ⟨v, hv, hvL⟩ := not_subset.1 hV'
    refine ⟨L, hL, .inr fun r hr => by_contra fun hrL => ?_⟩
    have h2 := (hL' hvL).trans (hL' hrL).symm
    simp only [t, f, ite_true, hc, hcoe, ite_eq_left hv,
      ite_eq_right (disjoint_right.1 hVR hr)] at h2
    exact absurd (add_right_cancel h2) (by decide)

section Surface

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]

/-- The one-point compactification of a surface with only trivial double covers has only trivial
double covers. -/
theorem trivialDoubleCoversOn_onePoint (hT : Cech.TrivialDoubleCoversOn (univ : Set M)) :
    Cech.TrivialDoubleCoversOn (univ : Set (OnePoint M)) := by
  have := (Cech.isLocallyEuclidean_of_chartedSpace (n := 2) (X := M)).locallyCompactSpace
  have := subsingleton_cohomology_onePoint hT
  exact Cech.trivialDoubleCoversOn_of_subsingleton_cohomology_one
    (Cech.bijective_restrictMap_singleton (Smith.fieldCoeff.{0, 0} (ZMod 2))
      (OnePoint.infty : OnePoint M) 0).2.subsingleton

/-- **Compact sets with connected complement.** In a connected surface with only trivial double
covers, a compact set with connected complement has only trivial double covers. -/
theorem trivialDoubleCoversOn_of_isPreconnected_compl [PreconnectedSpace M]
    (hT : Cech.TrivialDoubleCoversOn (univ : Set M)) {K : Set M} (hK : IsCompact K)
    (hKc : IsPreconnected Kᶜ) : Cech.TrivialDoubleCoversOn (univ : Set K) := by
  have hX : Cech.IsLocallyEuclidean (1 + 1) M := Cech.isLocallyEuclidean_of_chartedSpace
  have := hX.locallyCompactSpace
  have := isCompact_iff_compactSpace.1 hK
  have := subsingleton_cohomology_onePoint hT
  have h1 : Surjective (Cech.onePointRestriction (Smith.fieldCoeff.{0, 0} (ZMod 2)) 1
      hK.isClosed).hom := by
    by_contra h
    exact Cech.not_isPreconnected_compl_of_not_surjective hX hK.isClosed h hKc
  have := h1.subsingleton
  exact Cech.trivialDoubleCoversOn_of_subsingleton_cohomology_one
    (Cech.bijective_cohomologyMap_coe_onePoint (X := K) (Smith.fieldCoeff.{0, 0} (ZMod 2))
      1).2.subsingleton

end Surface

end TopComb.Surface
