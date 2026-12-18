module

public import TopComb.Cech.TopDegreeBasic
public import TopComb.Cech.SemifreeThom

@[expose] public section

/-!
# Balls in the one-point compactification of an open set

Tools for the top-degree Čech cohomology of open subsets of `ℝⁿ` (Bredon, *Introduction to
Compact Transformation Groups*, Section III.9, pp. 154–158). Let `Z` be a proper metric space,
`W ⊆ Z` open and `W⁺ = OnePoint W`.

* `Cech.bijective_cohomologyMap_of_isClosedEmbedding`: closed excision along a closed embedding
  `ι : T → X` with `ι(T) ∪ A = X`: `ι^* : Ȟⁿ(X, A) → Ȟⁿ(T, ι⁻¹A)` is bijective;
  `Cech.bijective_cohomologyMap_of_isClosedEmbedding_comp`: a map `f : X → Y` of pairs that is
  compatible with two such embeddings of the same `T` induces a bijection.
* `Cech.onePointTrace W S`: the points of `W⁺` lying in `S ⊆ Z`.
* `Cech.onePointRestrict W : Z⁺ → W⁺`: the identity on `W` and `∞` elsewhere; it is continuous
  (`Cech.continuous_onePointRestrict`).
* `Cech.bijective_cohomologyMap_onePointRestrict`: for a closed ball `B = B̄(c, r) ⊆ W`, the map
  `Ȟⁿ(W⁺, W⁺ − B(c, r); M) → Ȟⁿ(Z⁺, Z⁺ − B(c, r); M)` of `Cech.onePointRestrict W` is bijective:
  both groups are `Ȟⁿ(B, B − B(c, r); M)` by closed excision.
-/

noncomputable section

open Set CategoryTheory Limits Metric Topology
open scoped OnePoint

namespace TopComb.Cech

universe u v

open GCovering

section ClosedEmbedding

variable {X Y T : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]
  {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **Closed excision along a closed embedding**: for a closed embedding `ι : T → X` into a
paracompact Hausdorff space and a closed set `A ⊆ X` with `ι(T) ∪ A = X`, the map
`ι^* : Ȟⁿ(X, A; M) → Ȟⁿ(T, ι⁻¹A; M)` is bijective. -/
theorem bijective_cohomologyMap_of_isClosedEmbedding [ParacompactSpace X] [T2Space X]
    {ι : T → X} (hι : IsClosedEmbedding ι) {A : Set X} (hA : IsClosed A)
    (hcov : range ι ∪ A = univ) {S : Set T} (hS : ι ⁻¹' A = S) :
    Function.Bijective (cohomologyMap .rel M n hι.continuous (punit_equivariant ι)
      hS.ge).hom := by
  let e := hι.isEmbedding.toHomeomorph
  have hS' : e ⁻¹' (Subtype.val ⁻¹' A) = S := hS
  refine bijective_cohomologyMap_of_comp M n (f := e) (g := Subtype.val) e.continuous
    continuous_subtype_val hι.continuous (fun _ => rfl) hS'.ge (fun _ h => h) hS.ge
    (bijective_cohomologyMap_homeomorph M n e hS') ?_
  exact ⟨injective_cohomologyMap_excision hA hι.isClosed_range hA hcov subset_rfl M n,
    surjective_cohomologyMap_excision hA hι.isClosed_range hA hcov subset_rfl M n⟩

/-- **Maps of pairs compatible with closed excisions**: let `ι : T → X`, `ι' : T → Y` be closed
embeddings into paracompact Hausdorff spaces and `A ⊆ X`, `B ⊆ Y` closed with `ι(T) ∪ A = X`,
`ι'(T) ∪ B = Y` and `ι⁻¹A = ι'⁻¹B`. A map `f : (X, A) → (Y, B)` with `f ∘ ι = ι'` induces a
bijection `Ȟⁿ(Y, B; M) → Ȟⁿ(X, A; M)`. -/
theorem bijective_cohomologyMap_of_isClosedEmbedding_comp [ParacompactSpace X] [T2Space X]
    [ParacompactSpace Y] [T2Space Y] {f : X → Y} (hf : Continuous f) {A : Set X} {B : Set Y}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : A ⊆ f ⁻¹' B) {ι : T → X} {ι' : T → Y}
    (hι : IsClosedEmbedding ι) (hι' : IsClosedEmbedding ι') (hfι : ∀ t, f (ι t) = ι' t)
    (hcovA : range ι ∪ A = univ) (hcovB : range ι' ∪ B = univ) {S : Set T}
    (hSA : ι ⁻¹' A = S) (hSB : ι' ⁻¹' B = S) :
    Function.Bijective (cohomologyMap .rel M n hf (punit_equivariant f) hAB).hom := by
  have h₁ := bijective_cohomologyMap_of_isClosedEmbedding M n hι hA hcovA hSA
  have h₂ := bijective_cohomologyMap_of_isClosedEmbedding M n hι' hB hcovB hSB
  have e : ⇑(cohomologyMap .rel M n hι.continuous (punit_equivariant ι) hSA.ge).hom ∘
      ⇑(cohomologyMap .rel M n hf (punit_equivariant f) hAB).hom =
        ⇑(cohomologyMap .rel M n hι'.continuous (punit_equivariant ι') hSB.ge).hom :=
    funext fun a => cohomologyMap_cohomologyMap_apply M n hι.continuous hf hι'.continuous hfι
      hSA.ge hAB hSB.ge a
  rw [← e] at h₂
  exact (Function.Bijective.of_comp_iff' h₁ _).1 h₂

end ClosedEmbedding

section OnePoint

variable {Z : Type u}

/-- **The trace of a set on `W⁺`**: the points of `W` lying in `S`, as a subset of the one-point
compactification `W⁺` of `W ⊆ Z`. -/
def onePointTrace (W S : Set Z) : Set (OnePoint W) :=
  (↑) '' ((↑) ⁻¹' S : Set W)

theorem mem_onePointTrace {W S : Set Z} {w : W} :
    (w : OnePoint W) ∈ onePointTrace W S ↔ (w : Z) ∈ S := by
  simp only [onePointTrace, mem_image, mem_preimage, OnePoint.coe_eq_coe]
  exact ⟨fun ⟨_, h, he⟩ => he ▸ h, fun h => ⟨w, h, rfl⟩⟩

theorem infty_notMem_onePointTrace {W S : Set Z} : (∞ : OnePoint W) ∉ onePointTrace W S :=
  OnePoint.infty_notMem_image_coe

theorem isOpen_onePointTrace [TopologicalSpace Z] {W S : Set Z} (hS : IsOpen S) :
    IsOpen (onePointTrace W S) :=
  OnePoint.isOpen_image_coe.2 (hS.preimage continuous_subtype_val)

open scoped Classical in
/-- **The map `Z⁺ → W⁺` collapsing the complement of `W`**: the identity on `W ⊆ Z` and `∞`
on the other points. -/
def onePointRestrict (W : Set Z) (z : OnePoint Z) : OnePoint W :=
  z.elim ∞ fun x => if h : x ∈ W then ((⟨x, h⟩ : W) : OnePoint W) else ∞

@[simp]
theorem onePointRestrict_infty (W : Set Z) : onePointRestrict W ∞ = ∞ :=
  rfl

theorem onePointRestrict_coe_of_mem {W : Set Z} {x : Z} (hx : x ∈ W) :
    onePointRestrict W x = ((⟨x, hx⟩ : W) : OnePoint W) := by
  simp [onePointRestrict, hx]

theorem onePointRestrict_coe_of_notMem {W : Set Z} {x : Z} (hx : x ∉ W) :
    onePointRestrict W x = ∞ := by
  simp [onePointRestrict, hx]

/-- `Cech.onePointRestrict W` is a map of pairs `(Z⁺, ∞) → (W⁺, ∞)`. -/
theorem singleton_infty_subset_preimage_onePointRestrict (W : Set Z) :
    ({∞} : Set (OnePoint Z)) ⊆ onePointRestrict W ⁻¹' {∞} := by
  rintro _ rfl
  rfl

/-- `Cech.onePointRestrict W` is a map of pairs `(Z⁺, Z⁺ − S) → (W⁺, W⁺ − S)`. -/
theorem compl_image_subset_preimage_onePointRestrict (W S : Set Z) :
    ((↑) '' S : Set (OnePoint Z))ᶜ ⊆ onePointRestrict W ⁻¹' (onePointTrace W S)ᶜ := by
  intro z hz
  induction z using OnePoint.rec with
  | infty => exact infty_notMem_onePointTrace
  | coe x =>
    have hxS : x ∉ S := fun h => hz ⟨x, h, rfl⟩
    by_cases hx : x ∈ W
    · rw [mem_preimage, onePointRestrict_coe_of_mem hx]
      exact fun h => hxS (mem_onePointTrace.1 h)
    · rw [mem_preimage, onePointRestrict_coe_of_notMem hx]
      exact infty_notMem_onePointTrace

variable [TopologicalSpace Z]

/-- **The collapse `Z⁺ → W⁺` is continuous** for an open subset `W` of a Hausdorff space `Z`. -/
theorem continuous_onePointRestrict [T2Space Z] {W : Set Z} (hW : IsOpen W) :
    Continuous (onePointRestrict W) := by
  refine continuous_def.2 fun V hV => ?_
  by_cases h : (∞ : OnePoint W) ∈ V
  · obtain ⟨hKc, hKk⟩ := (OnePoint.isOpen_iff_of_mem h).1 hV
    set K : Set W := ((↑) ⁻¹' V)ᶜ
    have hK' : IsCompact (((↑) : W → Z) '' K) := hKk.image continuous_subtype_val
    suffices e : onePointRestrict W ⁻¹' V = ((↑) '' (((↑) : W → Z) '' K))ᶜ by
      rw [e]
      exact OnePoint.isOpen_compl_image_coe.2 ⟨hK'.isClosed, hK'⟩
    ext z
    induction z using OnePoint.rec with
    | infty => simpa using h
    | coe x =>
      simp only [mem_preimage, mem_compl_iff, mem_image, OnePoint.coe_eq_coe,
        exists_eq_right]
      by_cases hx : x ∈ W
      · rw [onePointRestrict_coe_of_mem hx]
        constructor
        · rintro hxV ⟨w, hwK, rfl⟩
          exact hwK (by simpa using hxV)
        · intro hxK
          by_contra hxV
          exact hxK ⟨⟨x, hx⟩, hxV, rfl⟩
      · rw [onePointRestrict_coe_of_notMem hx]
        exact ⟨fun _ ⟨w, _, hw⟩ => hx (hw ▸ w.2), fun _ => h⟩
  · have hU := (OnePoint.isOpen_iff_of_notMem h).1 hV
    suffices e : onePointRestrict W ⁻¹' V = (↑) '' (((↑) : W → Z) '' ((↑) ⁻¹' V)) by
      rw [e]
      exact OnePoint.isOpen_image_coe.2 (hW.isOpenMap_subtype_val _ hU)
    ext z
    induction z using OnePoint.rec with
    | infty => simpa using h
    | coe x =>
      simp only [mem_preimage, mem_image, OnePoint.coe_eq_coe, exists_eq_right]
      by_cases hx : x ∈ W
      · rw [onePointRestrict_coe_of_mem hx]
        exact ⟨fun hxV => ⟨⟨x, hx⟩, hxV, rfl⟩, fun ⟨w, hw, he⟩ => by
          obtain rfl : w = ⟨x, hx⟩ := Subtype.ext he
          exact hw⟩
      · rw [onePointRestrict_coe_of_notMem hx]
        exact ⟨fun h' => (h h').elim, fun ⟨w, _, hw⟩ => (hx (hw ▸ w.2)).elim⟩

end OnePoint

section Balls

variable {Z : Type u} [MetricSpace Z] [ProperSpace Z] {W : Set Z} {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **Balls in `W⁺` and in `Z⁺`** (Bredon, p. 156, proof of Theorem III.9.4): for an open set
`W` of a proper metric space `Z` and a closed ball `B = B̄(c, r) ⊆ W`, the map
`Ȟⁿ(W⁺, W⁺ − B(c, r); M) → Ȟⁿ(Z⁺, Z⁺ − B(c, r); M)` of the collapse `Z⁺ → W⁺` is bijective:
both groups are `Ȟⁿ(B, B − B(c, r); M)` by closed excision. -/
theorem bijective_cohomologyMap_onePointRestrict (hW : IsOpen W) {c : Z} {r : ℝ}
    (hB : closedBall c r ⊆ W) :
    Function.Bijective (cohomologyMap .rel M n (continuous_onePointRestrict hW)
      (punit_equivariant _) (compl_image_subset_preimage_onePointRestrict W (ball c r))).hom := by
  have := hW.locallyCompactSpace
  have : CompactSpace (closedBall c r) := isCompact_iff_compactSpace.1 (isCompact_closedBall c r)
  let ι : closedBall c r → OnePoint Z := fun t => ((t : Z) : OnePoint Z)
  let ι' : closedBall c r → OnePoint W := fun t => ((⟨t, hB t.2⟩ : W) : OnePoint W)
  have hι : IsClosedEmbedding ι :=
    (OnePoint.continuous_coe.comp continuous_subtype_val).isClosedEmbedding
      fun s t h => Subtype.ext (OnePoint.coe_injective h)
  have hι' : IsClosedEmbedding ι' :=
    (OnePoint.continuous_coe.comp (continuous_subtype_val.subtype_mk _)).isClosedEmbedding
      fun s t h => by
        have h' := congrArg Subtype.val (OnePoint.coe_injective (X := W) h)
        exact Subtype.ext h'
  refine bijective_cohomologyMap_of_isClosedEmbedding_comp M n (continuous_onePointRestrict hW)
    (OnePoint.isOpen_image_coe.2 isOpen_ball).isClosed_compl
    (isOpen_onePointTrace isOpen_ball).isClosed_compl _ hι hι'
    (fun t => onePointRestrict_coe_of_mem (hB t.2)) ?_ ?_ (S := {t | (t : Z) ∉ ball c r}) ?_ ?_
  · refine eq_univ_of_forall fun z => ?_
    by_contra hz
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hz
    obtain ⟨x, hx, rfl⟩ := hz.2
    exact hz.1 ⟨⟨x, ball_subset_closedBall hx⟩, rfl⟩
  · refine eq_univ_of_forall fun z => ?_
    by_contra hz
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hz
    obtain ⟨w, hw, rfl⟩ := hz.2
    exact hz.1 ⟨⟨w, ball_subset_closedBall hw⟩, rfl⟩
  · ext t
    simp only [ι, mem_preimage, mem_compl_iff, mem_image, OnePoint.coe_eq_coe, exists_eq_right,
      mem_ofPred_eq]
  · ext t
    simp only [ι', mem_preimage, mem_compl_iff, mem_onePointTrace, mem_ofPred_eq]

end Balls

end TopComb.Cech
