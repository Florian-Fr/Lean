module

public import TopComb.Cohomology.AlexanderDuality.Complement
public import TopComb.Cech.TripleExcision
public import TopComb.Cech.TopDegreeBasic
public import TopComb.Dimension.PaperLib
public import TopComb.TransformationGroups.OnePointAction

@[expose] public section

/-!
# Complements of closed sets of small dimension in oriented manifolds

Let `Y` be a second countable oriented `n`-manifold without boundary, not necessarily compact, and
let `A ⊆ Y` be a closed set of covering dimension at most `e`. For every abelian group `F` the
homomorphism `H_q(Y ∖ A; F) → H_q(Y; F)` of the inclusion is

* bijective if `q + e + 2 ≤ n` (`ClosedComplements.bijective_homologyMap_compl`),
* surjective if `q + e + 1 ≤ n` (`ClosedComplements.surjective_homologyMap_compl`).

Let `Z = Y ∪ {∞}` be the one-point compactification. By Alexander–Lefschetz duality
(`AlexanderDuality.duality_naturality`) the homomorphism corresponds to the restriction
`Ȟ^p(Z, A ∪ {∞}; F) → Ȟ^p(Z, {∞}; F)`, `p + q = n`. In the exact sequence of the triple the third
term is `Ȟ^p(A ∪ {∞}, {∞}; F)`, which vanishes for `p > e`, because the covering dimension of
`A ∪ {∞}` is at most `e`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Set Topology Module TauCeti

namespace TopComb.Cech

section Restriction

variable {Z : Type} [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z] {R : Type} [CommRing R]
  (M : ModuleCat.{0} R) {C D : Set Z} {e : ℕ}

/-- The group `Ȟ^p_Z(D, C; M)` of closed sets `C ⊆ D` vanishes above the covering dimension
of `D`. -/
theorem subsingleton_cohomologyIn_of_hasCoveringDimLE (hC : IsClosed C) (hD : IsClosed D)
    (hCD : C ⊆ D) (hdim : HasCoveringDimLE D e) {p : ℕ} (hp : e < p) :
    Subsingleton (cohomologyIn PUnit.{1} Z hCD M p) := by
  have : ParacompactSpace D := hD.isClosedEmbedding_subtypeVal.paracompactSpace
  have h₁ := bijective_cohomologyInMap_of_isClosedEmbedding_of_subset M p
    hD.isClosedEmbedding_subtypeVal hC hCD (by rw [Subtype.range_coe])
    (by rw [Subtype.range_coe]; exact subset_union_left) rfl
  have h₂ := subsingleton_cohomology_of_coveringDimLE
    (coveringDimLE_iff_hasCoveringDimLE.2 hdim) (Subtype.val ⁻¹' C : Set D) M hp
  have h₃ := isIso_cohomologyToIn_univ PUnit.{1} .rel M p (Subtype.val ⁻¹' C : Set D)
  have h₄ := (ConcreteCategory.bijective_of_isIso (cohomologyToIn PUnit.{1} .rel
    (subset_univ (Subtype.val ⁻¹' C : Set D)) M p)).2.subsingleton
  exact h₁.1.subsingleton

/-- **Restriction to a pair with a smaller subspace**: for closed sets `C ⊆ D` with `dim D ≤ e` the
restriction `Ȟ^p(Z, D; M) → Ȟ^p(Z, C; M)` is surjective for `p > e`. -/
theorem surjective_restrictMap_of_hasCoveringDimLE (hC : IsClosed C) (hD : IsClosed D)
    (hCD : C ⊆ D) (hdim : HasCoveringDimLE D e) {p : ℕ} (hp : e < p) :
    Function.Surjective (restrictMap M p hCD) := fun y => by
  have := subsingleton_cohomologyIn_of_hasCoveringDimLE M hC hD hCD hdim hp
  exact (exact_cohomologyMapOfSubset_cohomologyToIn PUnit.{1} .rel hCD M p y).1
    (Subsingleton.elim _ _)

/-- **Restriction to a pair with a smaller subspace**: for closed sets `C ⊆ D` with `dim D ≤ e` the
restriction `Ȟ^p(Z, D; M) → Ȟ^p(Z, C; M)` is bijective for `p > e + 1`. -/
theorem bijective_restrictMap_of_hasCoveringDimLE (hC : IsClosed C) (hD : IsClosed D)
    (hCD : C ⊆ D) (hdim : HasCoveringDimLE D e) {p : ℕ} (hp : e + 1 < p) :
    Function.Bijective (restrictMap M p hCD) := by
  refine ⟨?_, surjective_restrictMap_of_hasCoveringDimLE M hC hD hCD hdim (by omega)⟩
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
  have := subsingleton_cohomologyIn_of_hasCoveringDimLE M hC hD hCD hdim (p := r) (by omega)
  refine (injective_iff_map_eq_zero (restrictMap M (r + 1) hCD).hom).2 fun x hx => ?_
  obtain ⟨w, rfl⟩ := (exact_connecting_cohomologyMapOfSubset PUnit.{1} .rel hCD M r x).1 hx
  rw [Subsingleton.elim w 0, map_zero]

end Restriction

end TopComb.Cech

namespace TopComb.ClosedComplements

open Cech AlexanderDuality OnePoint

section Dimension

variable {Y : Type*} [TopologicalSpace Y] {A : Set Y}

/-- The closed set `A ∪ {∞}` of the one-point compactification. -/
abbrev addInfty (A : Set Y) : Set (OnePoint Y) := ((↑) '' Aᶜ)ᶜ

theorem isClosed_addInfty (hA : IsClosed A) : IsClosed (addInfty A) :=
  (isOpenEmbedding_coe.isOpenMap _ hA.isOpen_compl).isClosed_compl

omit [TopologicalSpace Y] in
theorem infty_mem_addInfty (A : Set Y) : ∞ ∈ addInfty A := by
  rintro ⟨y, -, h⟩
  exact coe_ne_infty y h

/-- The covering dimension of `A ∪ {∞}` is at most that of `A`, for a closed subset `A` of a
locally compact Hausdorff space that is metrizable as a space. -/
theorem hasCoveringDimLE_addInfty [T2Space Y] [LocallyCompactSpace Y] [MetrizableSpace A]
    (hA : IsClosed A) {e : ℕ} (hdim : HasCoveringDimLE A e) :
    HasCoveringDimLE (addInfty A) e := by
  have : CompactSpace (addInfty A) := isCompact_iff_compactSpace.1 (isClosed_addInfty hA).isCompact
  let p : addInfty A := ⟨∞, infty_mem_addInfty A⟩
  have hp : IsClosed ({p} : Set (addInfty A)) := by
    have : ({p} : Set (addInfty A)) = Subtype.val ⁻¹' {∞} := by
      ext x
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    rw [this]
    exact isClosed_infty.preimage continuous_subtype_val
  refine hasCoveringDimLE_of_isClosed_of_forall_isClosed_compl hp
    ((hasCoveringDimLE_zero_of_subsingleton _).mono (Nat.zero_le e)) fun F _ hF => ?_
  have hx : ∀ x : F, ∃ a : A, ((a : Y) : OnePoint Y) = x.1.1 := fun x => by
    have h₁ : x.1.1 ≠ ∞ := fun h => hF x.2 (Subtype.ext h)
    obtain ⟨y, hy⟩ := ne_infty_iff_exists.1 h₁
    refine ⟨⟨y, by_contra fun h => x.1.2 ⟨y, h, hy⟩⟩, hy⟩
  choose f hf using hx
  have hc : IsEmbedding (fun a : A => ((a : Y) : OnePoint Y)) :=
    isOpenEmbedding_coe.isEmbedding.comp IsEmbedding.subtypeVal
  refine IsEmbedding.hasCoveringDimLE (e := f) (hc.of_comp_iff.1 ?_) hdim
  have : (fun a : A => ((a : Y) : OnePoint Y)) ∘ f = fun x : F => x.1.1 := funext hf
  rw [this]
  exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal

end Dimension

section Oriented

variable {Y E : Type} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E Y]
  {n : ℕ} (o : HomologicalOrientation Y E n) (hn : finrank ℝ E = n) (F : ModuleCat.{0} ℤ)
  {A : Set Y} (hA : IsClosed A) {e q : ℕ} (hdim : HasCoveringDimLE A e)

include o hn hdim

/-- The homomorphism `H_q(Y ∖ A; F) → H_q(Y; F)` for a closed set `A` is a restriction of Čech
cohomology groups of the one-point compactification, up to isomorphisms. -/
theorem homologyMap_compl_aux {p : ℕ} (h : p + q = n) :
    ((e < p → Function.Surjective (singularHomologyMap F q (complVal hA))) ∧
      (e + 1 < p → Function.Bijective (singularHomologyMap F q (complVal hA)))) := by
  have : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace E Y
  have : MetrizableSpace Y := metrizableSpace_of_t3_secondCountable Y
  have hj : IsOpenEmbedding (TopCat.ofHom ⟨((↑) : Y → OnePoint Y), continuous_coe⟩) :=
    isOpenEmbedding_coe
  let i : C(complOpens hA, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  have hi : IsOpenEmbedding i := (complOpens hA).isOpenEmbedding'
  have hC : (range (TopCat.ofHom ⟨((↑) : Y → OnePoint Y), continuous_coe⟩))ᶜ =
      ({∞} : Set (OnePoint Y)) := compl_range_coe
  have hD : (range (TopCat.ofHom i ≫ TopCat.ofHom ⟨((↑) : Y → OnePoint Y), continuous_coe⟩))ᶜ =
      addInfty A := by
    refine congrArg compl ?_
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.1, y.2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  have hCD : ({∞} : Set (OnePoint Y)) ⊆ addInfty A :=
    singleton_subset_iff.2 (infty_mem_addInfty A)
  have hnat := duality_naturality o hn F (Z := TopCat.of (OnePoint Y)) hj hC p q hi
    (hj.comp hi) hD hCD h
  have hY := bijective_duality o hn F (Z := TopCat.of (OnePoint Y)) hj hC p q h
  have hU := bijective_duality (o.comap hi) hn F (Z := TopCat.of (OnePoint Y)) (hj.comp hi) hD
    p q h
  have hdim' := hasCoveringDimLE_addInfty hA hdim
  have key : ⇑(singularHomologyMap F q (TopCat.ofHom i)) ∘
      ⇑(duality (o.comap hi) hn F (Z := TopCat.of (OnePoint Y)) (hj.comp hi) hD p q h) =
      ⇑(duality o hn F (Z := TopCat.of (OnePoint Y)) hj hC p q h) ∘
        ⇑(restrictMap F p hCD) :=
    funext fun x => (apply_apply_of_comp_eq hnat x).symm
  constructor
  · intro hp
    refine Function.Surjective.of_comp (g := duality (o.comap hi) hn F
      (Z := TopCat.of (OnePoint Y)) (hj.comp hi) hD p q h) ?_
    exact key ▸ hY.2.comp (surjective_restrictMap_of_hasCoveringDimLE F isClosed_infty
      (isClosed_addInfty hA) hCD hdim' hp)
  · intro hp
    refine (Function.Bijective.of_comp_iff _ hU).1 ?_
    exact key ▸ hY.comp (bijective_restrictMap_of_hasCoveringDimLE F isClosed_infty
      (isClosed_addInfty hA) hCD hdim' hp)

/-- **The complement of a closed set of small dimension**: let `Y` be a second countable oriented
`n`-manifold and `A ⊆ Y` a closed set of covering dimension at most `e`. Then
`H_q(Y ∖ A; F) → H_q(Y; F)` is surjective for `q + e + 1 ≤ n`. -/
theorem surjective_homologyMap_compl (hq : q + e + 1 ≤ n) :
    Function.Surjective (singularHomologyMap F q (complVal hA)) :=
  (homologyMap_compl_aux o hn F hA hdim (p := n - q) (by omega)).1 (by omega)

/-- **The complement of a closed set of small dimension**: let `Y` be a second countable oriented
`n`-manifold and `A ⊆ Y` a closed set of covering dimension at most `e`. Then
`H_q(Y ∖ A; F) → H_q(Y; F)` is bijective for `q + e + 2 ≤ n`. -/
theorem bijective_homologyMap_compl (hq : q + e + 2 ≤ n) :
    Function.Bijective (singularHomologyMap F q (complVal hA)) :=
  (homologyMap_compl_aux o hn F hA hdim (p := n - q) (by omega)).2 (by omega)

end Oriented

end TopComb.ClosedComplements
