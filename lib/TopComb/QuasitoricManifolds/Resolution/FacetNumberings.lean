module

public import TopComb.Polytopes.FaceTruncations
public import TopComb.QuasitoricManifolds.Resolution.FamilyResolution

/-!
# Numberings of the facets of a simple polytope

A numbering of the facets of a polytope `P` describes `P` by the family of the sets `I(v)` of the
numbers of the facets through a vertex `v`.

Numbers may belong to facets that were removed; the corresponding sets are then empty.

## Main definitions

* `TopComb.QuasitoricManifolds.IsFacetNumbering P A 𝓕 e`: the facets of `P` are the nonempty sets
  `e i` for `i ∈ A`, and sets of facets have a common point if and only if their numbers lie in one
  set of `𝓕`.

## Main results

* `TopComb.QuasitoricManifolds.exists_isFacetNumbering`: every simple polytope has a numbering.
* `TopComb.QuasitoricManifolds.IsFacetNumbering.isSimple`: a polytope with a numbering such that all
  sets of `𝓕` have `dim P` elements is simple.
* `TopComb.QuasitoricManifolds.IsFacetNumbering.affineDim_add_card`: the codimension of a face is
  the number of the facets that contain it.
-/

@[expose] public section

open Set Convex TopComb.Polytopes TopComb.Polytope

namespace TopComb.QuasitoricManifolds

open Classical in
/-- The numbers of the sets `e i`, `i ∈ A`, that contain the point `x`. -/
noncomputable def numbers {E : Type*} (A : Finset ℕ) (e : ℕ → Set E) (x : E) : Finset ℕ :=
  {i ∈ A | x ∈ e i}

@[simp] theorem mem_numbers {E : Type*} {A : Finset ℕ} {e : ℕ → Set E} {x : E} {i : ℕ} :
    i ∈ numbers A e x ↔ i ∈ A ∧ x ∈ e i := by
  simp [numbers]

theorem numbers_subset {E : Type*} {A : Finset ℕ} {e : ℕ → Set E} {x : E} : numbers A e x ⊆ A :=
  fun _ hi => (mem_numbers.1 hi).1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {A : Finset ℕ}
  {𝓕 : Finset (Finset ℕ)} {e : ℕ → Set E}

/-- **A numbering of the facets** of a polytope `P` by the numbers in `A`: the nonempty sets `e i`
are the facets of `P`, different numbers belong to different facets, and the facets with the numbers
in `T` have a common point if and only if `T` is contained in one of the sets of `𝓕`. -/
structure IsFacetNumbering (P : Set E) (A : Finset ℕ) (𝓕 : Finset (Finset ℕ)) (e : ℕ → Set E) :
    Prop where
  /-- The nonempty sets are facets. -/
  isFacet : ∀ i ∈ A, (e i).Nonempty → IsFacet P (e i)
  /-- Every facet has a number. -/
  exists_eq : ∀ F, IsFacet P F → ∃ i ∈ A, e i = F
  /-- Every facet has only one number. -/
  eq_of_eq : ∀ i ∈ A, ∀ j ∈ A, (e i).Nonempty → e i = e j → i = j
  /-- The sets of numbers of facets with a common point. -/
  exists_mem_iff : ∀ T ⊆ A, (∃ x ∈ P, ∀ i ∈ T, x ∈ e i) ↔ ∃ I ∈ 𝓕, T ⊆ I

namespace IsFacetNumbering

/-- The facets through `x` are the facets with the numbers in `numbers A e x`. -/
theorem image_numbers (h : IsFacetNumbering P A 𝓕 e) (x : E) :
    e '' (numbers A e x : Set ℕ) = {F | IsFacet P F ∧ x ∈ F} := by
  ext F
  simp only [mem_image, Finset.mem_coe, mem_numbers, mem_ofPred_eq]
  constructor
  · rintro ⟨i, ⟨hi, hx⟩, rfl⟩
    exact ⟨h.isFacet i hi ⟨x, hx⟩, hx⟩
  · rintro ⟨hF, hx⟩
    obtain ⟨i, hi, rfl⟩ := h.exists_eq F hF
    exact ⟨i, ⟨hi, hx⟩, rfl⟩

theorem injOn_numbers (h : IsFacetNumbering P A 𝓕 e) (x : E) :
    InjOn e (numbers A e x : Set ℕ) := fun i hi j hj hij => by
  rw [Finset.mem_coe, mem_numbers] at hi hj
  exact h.eq_of_eq i hi.1 j hj.1 ⟨x, hi.2⟩ hij

theorem isFacet_of_common_point (h : IsFacetNumbering P A 𝓕 e) {T : Finset ℕ} (hT : T ⊆ A)
    {x : E} (hx : ∀ i ∈ T, x ∈ e i) : ∀ F ∈ e '' (T : Set ℕ), IsFacet P F := by
  rintro _ ⟨i, hi, rfl⟩
  exact h.isFacet i (hT hi) ⟨x, hx i hi⟩

variable [FiniteDimensional ℝ E]

/-- The numbers of the facets through a vertex are one of the sets of `𝓕`, if none of these sets is
contained in another one and they consist of numbers in `A`. -/
theorem numbers_mem (h : IsFacetNumbering P A 𝓕 e) (hP : IsPolytope P) (hA : ∀ I ∈ 𝓕, I ⊆ A)
    {v : E} (hv : v ∈ P.extremePoints ℝ) : numbers A e v ∈ 𝓕 := by
  obtain ⟨I, hI, hvI⟩ := (h.exists_mem_iff (numbers A e v) numbers_subset).1
    ⟨v, hv.1, fun i hi => (mem_numbers.1 hi).2⟩
  obtain ⟨x, hxP, hx⟩ := (h.exists_mem_iff I (hA I hI)).2 ⟨I, hI, subset_rfl⟩
  have h1 : x ∈ ({v} : Set E) := by
    rw [singleton_eq_inter_facets hP hv, ← h.image_numbers v]
    refine ⟨hxP, ?_⟩
    rintro _ ⟨i, hi, rfl⟩
    exact hx i (hvI hi)
  rw [mem_singleton_iff] at h1
  subst h1
  convert hI
  exact hvI.antisymm fun i hi => mem_numbers.2 ⟨hA I hI hi, hx i hi⟩

/-- Every set of `𝓕` consists of the numbers of the facets through a vertex, if all sets of `𝓕` have
the same number of elements. -/
theorem exists_numbers_eq (h : IsFacetNumbering P A 𝓕 e) (hP : IsPolytope P)
    {d : ℕ} (hA : ∀ I ∈ 𝓕, I ⊆ A ∧ I.card = d) {I : Finset ℕ} (hI : I ∈ 𝓕) :
    ∃ v ∈ P.extremePoints ℝ, numbers A e v = I := by
  obtain ⟨x, hxP, hx⟩ := (h.exists_mem_iff I (hA I hI).1).2 ⟨I, hI, subset_rfl⟩
  have h1 : IsFace P (P ∩ ⋂₀ (e '' (I : Set ℕ))) :=
    isFace_sInter hP fun F hF => (h.isFacet_of_common_point (hA I hI).1 hx F hF).1
  obtain ⟨v, hv, hvI⟩ := exists_extremePoint_mem hP h1
    ⟨x, hxP, by rintro _ ⟨i, hi, rfl⟩; exact hx i hi⟩
  refine ⟨v, hv, (Finset.eq_of_subset_of_card_le (fun i hi => mem_numbers.2
    ⟨(hA I hI).1 hi, hvI.2 _ ⟨i, hi, rfl⟩⟩) ?_).symm⟩
  rw [(hA I hI).2, (hA _ (h.numbers_mem hP (fun I hI => (hA I hI).1) hv)).2]

/-- **A polytope of dimension `d` with a numbering by sets of `d` elements is simple.** -/
theorem isSimple (h : IsFacetNumbering P A 𝓕 e) (hP : IsPolytope P)
    (hA : ∀ I ∈ 𝓕, I ⊆ A ∧ I.card = affineDim P) : IsSimple P := by
  refine isSimple_iff_isSimpleVertex.2 fun v hv =>
    (isSimpleVertex_iff_ncard_facets hP hv).2 ?_
  rw [← h.image_numbers v, (h.injOn_numbers v).ncard_image, ncard_coe_finset,
    (hA _ (h.numbers_mem hP (fun I hI => (hA I hI).1) hv)).2]

/-- The facets that contain the intersection of the facets with the numbers in `S` are these facets,
if the polytope is simple. -/
theorem subset_of_common_subset (h : IsFacetNumbering P A 𝓕 e) (hP : IsPolytope P)
    (hs : IsSimple P) {S T : Finset ℕ} (hS : S ⊆ A) (hT : T ⊆ A) {x : E} (hxP : x ∈ P)
    (hx : ∀ i ∈ T, x ∈ e i) (hTS : P ∩ ⋂₀ (e '' (T : Set ℕ)) ⊆ P ∩ ⋂₀ (e '' (S : Set ℕ))) :
    S ⊆ T := by
  intro i hi
  have hxT : x ∈ P ∩ ⋂₀ (e '' (T : Set ℕ)) :=
    ⟨hxP, by rintro _ ⟨j, hj, rfl⟩; exact hx j hj⟩
  have hi' : x ∈ e i := (hTS hxT).2 _ ⟨i, hi, rfl⟩
  obtain ⟨j, hj, hji⟩ := hs.mem_of_sInter_subset hP (h.isFacet_of_common_point hT hx) ⟨x, hxT⟩
    (h.isFacet i (hS hi) ⟨x, hi'⟩) fun y hy => (hTS hy).2 _ ⟨i, hi, rfl⟩
  exact h.eq_of_eq i (hS hi) j (hT hj) ⟨x, hi'⟩ hji.symm ▸ hj

/-- **The codimension of a face** of a simple polytope is the number of the facets that contain
it. -/
theorem affineDim_add_card (h : IsFacetNumbering P A 𝓕 e) (hP : IsPolytope P) (hs : IsSimple P)
    {S : Finset ℕ} (hS : S ⊆ A) {x : E} (hxP : x ∈ P) (hx : ∀ i ∈ S, x ∈ e i) :
    affineDim (P ∩ ⋂₀ (e '' (S : Set ℕ))) + S.card = affineDim P := by
  have hfac := h.isFacet_of_common_point hS hx
  have hface : IsFace P (P ∩ ⋂₀ (e '' (S : Set ℕ))) := isFace_sInter hP fun F hF => (hfac F hF).1
  have hne : (P ∩ ⋂₀ (e '' (S : Set ℕ))).Nonempty :=
    ⟨x, hxP, by rintro _ ⟨j, hj, rfl⟩; exact hx j hj⟩
  have h1 := hs.ncard_facets_superset hP hface hne
  have h2 : {H | IsFacet P H ∧ P ∩ ⋂₀ (e '' (S : Set ℕ)) ⊆ H} = e '' (S : Set ℕ) := by
    ext H
    exact ⟨fun hH => hs.mem_of_sInter_subset hP hfac hne hH.1 hH.2, fun hH =>
      ⟨hfac H hH, fun y hy => hy.2 H hH⟩⟩
  have h3 : InjOn e (S : Set ℕ) := fun i hi j hj hij =>
    h.eq_of_eq i (hS hi) j (hS hj) ⟨x, hx i hi⟩ hij
  rw [h2, h3.ncard_image, ncard_coe_finset] at h1
  have h4 := affineDim_mono hface.subset
  omega

end IsFacetNumbering

/-- **Every simple polytope has a numbering of its facets**, where the sets of `𝓕` have `dim P`
elements. -/
theorem exists_isFacetNumbering [FiniteDimensional ℝ E] (hP : IsPolytope P) (hs : IsSimple P) :
    ∃ (A : Finset ℕ) (𝓕 : Finset (Finset ℕ)) (e : ℕ → Set E), IsFacetNumbering P A 𝓕 e ∧
      (∀ I ∈ 𝓕, I ⊆ A ∧ I.card = affineDim P) ∧ ∀ i ∈ A, IsFacet P (e i) := by
  classical
  have : Finite {F // IsFacet P F} := finite_facets hP
  obtain ⟨n, ⟨g⟩⟩ := Finite.exists_equiv_fin {F // IsFacet P F}
  let e : ℕ → Set E := fun i => if h : i < n then (g.symm ⟨i, h⟩).1 else ∅
  have he (i : ℕ) (hi : i ∈ Finset.range n) : e i = (g.symm ⟨i, Finset.mem_range.1 hi⟩).1 :=
    dite_eq_left _
  have hfac (i : ℕ) (hi : i ∈ Finset.range n) : IsFacet P (e i) := by
    rw [he i hi]
    exact (g.symm _).2
  have hex (F : Set E) (hF : IsFacet P F) : ∃ i ∈ Finset.range n, e i = F :=
    ⟨g ⟨F, hF⟩, Finset.mem_range.2 (g ⟨F, hF⟩).2, by
      rw [he _ (Finset.mem_range.2 (g ⟨F, hF⟩).2), Fin.eta, g.symm_apply_apply]⟩
  have hinj : InjOn e (Finset.range n : Set ℕ) := fun i hi j hj hij => by
    rw [he i hi, he j hj] at hij
    exact congrArg Fin.val (g.symm.injective (Subtype.ext hij))
  have hfin : (P.extremePoints ℝ).Finite := hP.extremePoints_finite
  let 𝓕 := hfin.toFinset.image (numbers (Finset.range n) e)
  have hmem {I : Finset ℕ} :
      I ∈ 𝓕 ↔ ∃ v ∈ P.extremePoints ℝ, numbers (Finset.range n) e v = I := by
    simp [𝓕]
  have hnum (x : E) : e '' (numbers (Finset.range n) e x : Set ℕ) =
      {F | IsFacet P F ∧ x ∈ F} := by
    ext F
    simp only [mem_image, Finset.mem_coe, mem_numbers, mem_ofPred_eq]
    constructor
    · rintro ⟨i, ⟨hi, hx⟩, rfl⟩
      exact ⟨hfac i hi, hx⟩
    · rintro ⟨hF, hx⟩
      obtain ⟨i, hi, rfl⟩ := hex F hF
      exact ⟨i, ⟨hi, hx⟩, rfl⟩
  refine ⟨Finset.range n, 𝓕, e, ⟨fun i hi _ => hfac i hi, hex, fun i hi j hj _ hij =>
    hinj hi hj hij, fun T hT => ⟨?_, ?_⟩⟩, ?_, hfac⟩
  · rintro ⟨x, hxP, hx⟩
    have h1 : IsFace P (P ∩ ⋂₀ (e '' (T : Set ℕ))) := isFace_sInter hP fun F hF => by
      obtain ⟨i, hi, rfl⟩ := hF
      exact (hfac i (hT hi)).1
    obtain ⟨v, hv, hvT⟩ := exists_extremePoint_mem hP h1
      ⟨x, hxP, by rintro _ ⟨i, hi, rfl⟩; exact hx i hi⟩
    exact ⟨_, hmem.2 ⟨v, hv, rfl⟩, fun i hi => mem_numbers.2
      ⟨hT hi, hvT.2 _ ⟨i, hi, rfl⟩⟩⟩
  · rintro ⟨I, hI, hTI⟩
    obtain ⟨v, hv, rfl⟩ := hmem.1 hI
    exact ⟨v, hv.1, fun i hi => (mem_numbers.1 (hTI hi)).2⟩
  · intro I hI
    obtain ⟨v, hv, rfl⟩ := hmem.1 hI
    refine ⟨numbers_subset, ?_⟩
    rw [← (isSimpleVertex_iff_ncard_facets hP hv).1 (hs.isSimpleVertex hv), ← hnum v,
      (hinj.mono (by exact_mod_cast numbers_subset)).ncard_image, ncard_coe_finset]

end TopComb.QuasitoricManifolds
