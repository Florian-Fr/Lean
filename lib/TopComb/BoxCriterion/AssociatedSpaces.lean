module

public import TopComb.BorelCech.Definition
public import TopComb.BoxCriterion.HemisphereClasses
public import TopComb.HomologicalConnectivity.PointCohomology

/-!
# Fibres of the Borel construction for a free compact space

Let a finite group `G` act freely on a compact Hausdorff space `E` and act on a compact Hausdorff
space `X`. The fibres of maps from closed subsets of `E ×_G X` to spaces over `E/G` are closed
subsets of `X`: over the orbit of `e` a point of the fibre is `[e, x]` for exactly one `x`. The
theorem of Vietoris and Begle then gives the equivariant statement, Lemma 3.4 of arXiv:2610.32086.

## Main results

* `TopComb.BoxCriterion.isIso_pointCohomologyMap_fibre`: the fibres.
* `TopComb.BoxCriterion.bijective_baseMap_of_fibres`: the cohomology of closed subsets of `E ×_G X`
  with acyclic fibres over `E/G`.
* `TopComb.BoxCriterion.bijective_borelPullback_of_fibres`: Lemma 3.4 of arXiv:2610.32086.
* `TopComb.BoxCriterion.bijective_basePullback`: the cohomology of `E ×_G X` for an acyclic space
  `X`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech
open TopComb.BorelCech hiding cohomology

namespace TopComb.BoxCriterion

variable {G : Type} [Group G] {E X Z : Type} [TopologicalSpace E] [MulAction G E]
  [TopologicalSpace X] [MulAction G X] [TopologicalSpace Z] [MulAction G Z]
  {R : Type} [CommRing R] {M : ModuleCat.{0} R} {n N : ℕ}

variable (G E X) in
/-- The projection `E ×_G X → E/G`. -/
def toBase : C(AssocSpace G E X, orbitRel.Quotient G E) where
  toFun := Quotient.map Prod.fst (by
    rintro x y ⟨g, rfl⟩
    exact ⟨g, rfl⟩)
  continuous_toFun := isQuotientMap_quotient_mk'.continuous_iff.mpr
    (continuous_quotient_mk'.comp continuous_fst)

@[simp] theorem toBase_mk (p : E × X) :
    toBase G E X (Quotient.mk _ p) = Quotient.mk (orbitRel G E) p.1 := rfl

variable [Finite G] [CompactSpace E] [T2Space E] [ContinuousConstSMul G E] [CompactSpace X]
  [T2Space X] [ContinuousConstSMul G X] [CompactSpace Z] [T2Space Z] [ContinuousConstSMul G Z]
  (hfree : ∀ (g : G) (e : E), g • e = e → g = 1)

omit [Finite G] [CompactSpace E] [T2Space E] [ContinuousConstSMul G E] [CompactSpace X]
  [T2Space X] [ContinuousConstSMul G X] [TopologicalSpace E] [TopologicalSpace X] in
include hfree in
/-- The map `x ↦ [e, x]` is injective. -/
theorem mk_injective (e : E) :
    Function.Injective fun x : X => (Quotient.mk _ (e, x) : AssocSpace G E X) := by
  intro x y h
  obtain ⟨g, hg⟩ := Quotient.exact h
  have h₁ := hfree g e (congrArg Prod.fst hg)
  have h₂ : g • y = x := congrArg Prod.snd hg
  rw [← h₂, h₁, one_smul]

omit [CompactSpace E] in
include hfree in
/-- **Fibres in the Borel construction.** Let `C ⊆ E ×_G X` and `F ⊆ X` be closed. If the points of
`C` over `w` are the points `[e, x]` with `x ∈ F`, then the fibre of `C` over `w` has the cohomology
of a point in the degree `n` if `F` does. -/
theorem isIso_pointCohomologyMap_fibre {W : Type} {ψ : AssocSpace G E X → W}
    {C : Set (AssocSpace G E X)} {w : W} (e : E) {F : Set X} (hF : IsClosed F)
    (h₁ : ∀ x ∈ F, (Quotient.mk _ (e, x) : AssocSpace G E X) ∈ C ∧ ψ (Quotient.mk _ (e, x)) = w)
    (h₂ : ∀ y ∈ C, ψ y = w → ∃ x ∈ F, Quotient.mk _ (e, x) = y)
    (h : IsIso (pointCohomologyMap F M n)) :
    IsIso (pointCohomologyMap ↥((fun y : C => ψ y) ⁻¹' {w}) M n) := by
  have : T2Space (AssocSpace G E X) := t2Space_orbitRel_quotient_of_finite
  have : CompactSpace F := isCompact_iff_compactSpace.1 hF.isCompact
  let f : F → ↥((fun y : C => ψ y) ⁻¹' {w}) := fun x =>
    ⟨⟨Quotient.mk _ (e, x), (h₁ x x.2).1⟩, (h₁ x x.2).2⟩
  have hf : Continuous f :=
    ((continuous_quotient_mk'.comp
      (by fun_prop : Continuous fun x : F => (e, (x : X)))).subtype_mk _).subtype_mk _
  have hinj : Function.Injective f := fun x y hxy => Subtype.ext
    (mk_injective hfree e (congrArg (fun z => z.1.1) hxy))
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨y, hy⟩, hyw⟩
    obtain ⟨x, hx, rfl⟩ := h₂ y hy hyw
    exact ⟨⟨x, hx⟩, rfl⟩
  let e' : F ≃ₜ ↥((fun y : C => ψ y) ⁻¹' {w}) :=
    hf.isClosedEmbedding hinj |>.isEmbedding.toHomeomorphOfSurjective hsurj
  rw [ConcreteCategory.isIso_iff_bijective] at h ⊢
  exact bijective_cohomologyMap_of_comp M n e'.symm.continuous continuous_const continuous_const
    (fun _ => rfl) (empty_subset _) (empty_subset _) (empty_subset _)
    (Cech.bijective_cohomologyMap_homeomorph M n e'.symm (B := ∅) rfl) h

include hfree in
/-- Let `C` be a closed subset of `E ×_G X`. If the sets `{x | [e, x] ∈ C}` have the cohomology of a
point in the degrees below `N`, then `C` has the cohomology of `E/G` in the degrees below `N`, and
the classes of `E/G` in the degree `N` are not zero on `C`. -/
theorem bijective_baseMap_of_fibres {C : Set (AssocSpace G E X)} (hC : IsClosed C)
    (H : ∀ e, ∀ n < N, IsIso (pointCohomologyMap
      ↥{x : X | (Quotient.mk _ (e, x) : AssocSpace G E X) ∈ C} M n)) :
    (∀ n < N, Function.Bijective (baseMap M (toBase G E X).continuous C n)) ∧
      (0 < N → Function.Injective (baseMap M (toBase G E X).continuous C N)) := by
  have : T2Space (AssocSpace G E X) := t2Space_orbitRel_quotient_of_finite
  have : T2Space (orbitRel.Quotient G E) := t2Space_orbitRel_quotient_of_finite
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC.isCompact
  have hc : Continuous fun y : C => toBase G E X y :=
    (toBase G E X).continuous.comp continuous_subtype_val
  refine vietorisBegle_of_acyclic (M := M) hc hc.isClosedMap isClosed_empty fun b n hn => ?_
  induction b using Quotient.inductionOn with | h e
  refine isIso_pointCohomologyMap_fibre hfree e
    (hC.preimage (continuous_quotient_mk'.comp (by fun_prop : Continuous fun x : X => (e, x))))
    (fun x hx => ⟨hx, rfl⟩) (fun y hy hyw => ?_) (H e n hn)
  induction y using Quotient.inductionOn with | h p
  obtain ⟨g, hg⟩ := Quotient.exact hyw
  have he : (Quotient.mk _ (e, g⁻¹ • p.2) : AssocSpace G E X) = Quotient.mk _ p :=
    Quotient.sound ⟨g⁻¹, Prod.ext (by
      change g⁻¹ • p.1 = e
      rw [← show g • e = p.1 from hg, inv_smul_smul]) rfl⟩
  exact ⟨g⁻¹ • p.2, show Quotient.mk _ (e, g⁻¹ • p.2) ∈ C from mem_of_eq_of_mem he hy, he⟩

variable (φ : C(X, Z)) (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x)

variable (E) in
/-- The map `E ×_G X → E ×_G Z` of an equivariant map `X → Z`. -/
abbrev borelMap : C(AssocSpace G E X, AssocSpace G E Z) :=
  assocMap (MonoidHom.id G) (.id E) φ (fun _ _ => rfl) hφ

variable (M) in
/-- The map in cohomology of an equivariant map. -/
abbrev borelPullback (n : ℕ) : cohomology PUnit.{1} (AssocSpace G E Z) ∅ M n →ₗ[R]
    cohomology PUnit.{1} (AssocSpace G E X) ∅ M n :=
  (cohomologyMap .rel M n (borelMap E φ hφ).continuous (punit_equivariant _) (empty_subset _)).hom

include hfree in
/-- **The equivariant theorem of Vietoris and Begle**, Lemma 3.4 of arXiv:2610.32086: if the fibres
of the equivariant map `φ : X → Z` have the cohomology of a point in the degrees below `N`, then
`E ×_G X → E ×_G Z` induces isomorphisms in the degrees below `N`, and an injective map in the
degree `N`. -/
theorem bijective_borelPullback_of_fibres
    (H : ∀ z, ∀ n < N, IsIso (pointCohomologyMap ↥(φ ⁻¹' {z}) M n)) :
    (∀ n < N, Function.Bijective (borelPullback (E := E) M φ hφ n)) ∧
      (0 < N → Function.Injective (borelPullback (E := E) M φ hφ N)) := by
  have : T2Space (AssocSpace G E X) := t2Space_orbitRel_quotient_of_finite
  have : T2Space (AssocSpace G E Z) := t2Space_orbitRel_quotient_of_finite
  refine vietorisBegle_of_acyclic (M := M) (borelMap E φ hφ).continuous
    (borelMap E φ hφ).continuous.isClosedMap isClosed_empty fun b n hn => ?_
  induction b using Quotient.inductionOn with | h p
  have h := isIso_pointCohomologyMap_fibre (M := M) (n := n) (C := univ) (ψ := borelMap E φ hφ)
    (w := Quotient.mk _ p) hfree p.1 (F := φ ⁻¹' {p.2}) (isClosed_singleton.preimage φ.continuous)
    (fun x hx => ⟨trivial, congrArg (Quotient.mk _) (Prod.ext rfl hx)⟩) (fun y _ hyw => ?_)
    (H p.2 n hn)
  · let e : ↥((fun y : (univ : Set (AssocSpace G E X)) => borelMap E φ hφ y) ⁻¹'
        {Quotient.mk _ p}) ≃ₜ ↥(borelMap E φ hφ ⁻¹' {Quotient.mk _ p}) :=
      (Homeomorph.Set.univ _).subtype fun _ => Iff.rfl
    rw [ConcreteCategory.isIso_iff_bijective] at h ⊢
    exact bijective_cohomologyMap_of_comp M n e.symm.continuous continuous_const continuous_const
      (fun _ => rfl) (empty_subset _) (empty_subset _) (empty_subset _)
      (Cech.bijective_cohomologyMap_homeomorph M n e.symm (B := ∅) rfl) h
  · induction y using Quotient.inductionOn with | h q
    obtain ⟨g, hg⟩ := Quotient.exact hyw
    have h1 : g • p.1 = q.1 := congrArg Prod.fst hg
    have h2 : g • p.2 = φ q.2 := congrArg Prod.snd hg
    refine ⟨g⁻¹ • q.2, ?_, Quotient.sound ⟨g⁻¹, Prod.ext ?_ rfl⟩⟩
    · rw [mem_preimage, hφ, ← h2, inv_smul_smul]; rfl
    · change g⁻¹ • q.1 = p.1
      rw [← h1, inv_smul_smul]

/-! ### Classes of the base -/

variable (E X M) in
/-- The map in cohomology of the projection `E ×_G X → E/G`. -/
abbrev basePullback (n : ℕ) : cohomology PUnit.{1} (orbitRel.Quotient G E) ∅ M n →ₗ[R]
    cohomology PUnit.{1} (AssocSpace G E X) ∅ M n :=
  (cohomologyMap .rel M n (toBase G E X).continuous (punit_equivariant _) (empty_subset _)).hom

omit [Finite G] [CompactSpace E] [T2Space E] [ContinuousConstSMul G E] [CompactSpace X]
  [T2Space X] [ContinuousConstSMul G X] [CompactSpace Z] [T2Space Z] [ContinuousConstSMul G Z] in
/-- Equivariant maps are compatible with the projections to `E/G`. -/
theorem toBase_borelMap (y : AssocSpace G E X) :
    toBase G E Z (borelMap E φ hφ y) = toBase G E X y := by
  induction y using Quotient.inductionOn with | h p
  rfl

omit [Finite G] [CompactSpace E] [T2Space E] [ContinuousConstSMul G E] [CompactSpace X]
  [T2Space X] [ContinuousConstSMul G X] [CompactSpace Z] [T2Space Z] [ContinuousConstSMul G Z] in
/-- The maps in cohomology of equivariant maps preserve the classes of `E/G`. -/
theorem borelPullback_basePullback (b : cohomology PUnit.{1} (orbitRel.Quotient G E) ∅ M n) :
    borelPullback M φ hφ n (basePullback E Z M n b) = basePullback E X M n b :=
  cohomologyMap_apply_comp (borelMap E φ hφ).continuous (toBase G E Z).continuous
    (toBase G E X).continuous (toBase_borelMap φ hφ) _ _ _ b

include hfree in
/-- If `X` has the cohomology of a point in the degrees below `N`, then `E ×_G X → E/G` induces
isomorphisms in the degrees below `N`, and an injective map in the degree `N`. -/
theorem bijective_basePullback (H : ∀ n < N, IsIso (pointCohomologyMap X M n)) :
    (∀ n < N, Function.Bijective (basePullback (G := G) E X M n)) ∧
      (0 < N → Function.Injective (basePullback (G := G) E X M N)) := by
  have : T2Space (AssocSpace G E X) := t2Space_orbitRel_quotient_of_finite
  have : T2Space (orbitRel.Quotient G E) := t2Space_orbitRel_quotient_of_finite
  let u : AssocSpace G E X ≃ₜ (univ : Set (AssocSpace G E X)) := (Homeomorph.Set.univ _).symm
  have hu (n : ℕ) (b : cohomology PUnit.{1} (orbitRel.Quotient G E) ∅ M n) :
      (cohomologyMap .rel M n u.continuous (punit_equivariant _) (empty_subset _)).hom
        (baseMap M (toBase G E X).continuous univ n b) = basePullback E X M n b :=
    cohomologyMap_apply_comp u.continuous _ (toBase G E X).continuous (fun _ => rfl) _ _ _ b
  have hbij (n : ℕ) := Cech.bijective_cohomologyMap_homeomorph M n u (B := ∅) rfl
  obtain ⟨h₁, h₂⟩ := bijective_baseMap_of_fibres (M := M) hfree
    (isClosed_univ (X := AssocSpace G E X)) fun e n hn => by
      let v : X ≃ₜ ↥{x : X | (Quotient.mk _ (e, x) : AssocSpace G E X) ∈ univ} :=
        (Homeomorph.Set.univ _).symm
      exact isIso_pointCohomologyMap_of_homeo M v (H n hn)
  refine ⟨fun n hn => ?_, fun hN => ?_⟩
  · exact (funext (hu n) : _ ∘ _ = _) ▸ (hbij n).comp (h₁ n hn)
  · exact (funext (hu N) : _ ∘ _ = _) ▸ (hbij N).1.comp (h₂ hN)

end TopComb.BoxCriterion
