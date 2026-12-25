module

public import TopComb.Cohomology.BorelDimension.ThomClass

@[expose] public section

/-!
# The pair of `ℝ^ι` and the nonconstant vectors

For a finite nonempty set `ι` with `r + 1` elements the pair `(ℝ^ι, {t | t is not constant})` is
homotopy equivalent to `(ℝʳ, ℝʳ ∖ 0)`: subtract one coordinate from the others. So its cohomology is
one-dimensional and concentrated in the degree `r` (`exists_isGenerator_nonconst`).
-/

noncomputable section

open CategoryTheory Set TopCat Topology TauCeti Module

namespace TopComb.HyperplaneCut

open BorelDimension

variable {k : Type} [Field k] {r : ℕ}

/-- An isomorphism in cohomology carries a generator of the cohomology to a generator. -/
theorem isGenerator_map {P Q : TopPair.{0}} (φ : P ⟶ Q)
    (hφ : ∀ n, IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) φ n))
    {u : Q.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) r}
    (hu : IsGenerator (k := k) u) :
    IsGenerator (k := k) (TopPair.singularCohomologyMap φ r u) := by
  have hb (n : ℕ) := (ConcreteCategory.isIso_iff_bijective _).1 (hφ n)
  refine isGenerator_of (fun h ↦ hu.ne_zero ((hb r).1 (h.trans (map_zero _).symm)))
    (fun v ↦ ?_) fun p hp ↦ ?_
  · obtain ⟨w, rfl⟩ := (hb r).2 v
    have hr : range (oneClass u r) = {u} := by
      ext x
      exact ⟨fun ⟨⟨h⟩, hx⟩ ↦ hx.symm, fun hx ↦ ⟨⟨rfl⟩, hx.symm⟩⟩
    have hw : w ∈ Submodule.span k (range (oneClass u r)) := (hu r).2 Submodule.mem_top
    rw [hr, Submodule.mem_span_singleton] at hw
    obtain ⟨c, rfl⟩ := hw
    exact ⟨c, (map_smul (TopPair.singularCohomologyMap φ r).hom c u).symm⟩
  · have : IsEmpty (PLift (p = r)) := ⟨fun h ↦ hp h.down⟩
    have h0 (w : Q.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p) : w = 0 := by
      have hw : w ∈ Submodule.span k (range (oneClass u p)) := (hu p).2 Submodule.mem_top
      rwa [range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at hw
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨a, rfl⟩ := (hb p).2 a
    obtain ⟨b, rfl⟩ := (hb p).2 b
    rw [h0 a, h0 b]

variable (ι : Type)

/-- The nonconstant vectors of `ℝ^ι`. -/
def nonconst : Set (ι → ℝ) := {t | ∃ i j, t i ≠ t j}

variable {ι} [Fintype ι] [DecidableEq ι]

/-- The differences of the coordinates with one of them. -/
def differences (i₀ : ι) : C(ι → ℝ, {i // i ≠ i₀} → ℝ) :=
  ⟨fun t i ↦ t i - t i₀, by fun_prop⟩

/-- Extension of a vector by the coordinate zero. -/
def extendZero (i₀ : ι) : C({i // i ≠ i₀} → ℝ, ι → ℝ) :=
  ⟨fun v i ↦ if h : i = i₀ then 0 else v ⟨i, h⟩, continuous_pi fun i ↦ by
    by_cases h : i = i₀
    · simpa [h] using continuous_const
    · simpa [h] using continuous_apply _⟩

omit [Fintype ι] in
theorem mapsTo_differences (i₀ : ι) :
    MapsTo (differences i₀) (nonconst ι) ({0}ᶜ : Set ({i // i ≠ i₀} → ℝ)) := by
  rintro t ⟨i, j, hij⟩ h
  have h' (i : ι) : t i = t i₀ := by
    by_cases hi : i = i₀
    · rw [hi]
    · exact sub_eq_zero.1 (congrFun (h : differences i₀ t = 0) ⟨i, hi⟩)
  exact hij ((h' i).trans (h' j).symm)

omit [Fintype ι] in
theorem mapsTo_extendZero (i₀ : ι) :
    MapsTo (extendZero i₀) ({0}ᶜ : Set ({i // i ≠ i₀} → ℝ)) (nonconst ι) := by
  intro v hv
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  exact ⟨i, i₀, by simpa [extendZero, i.2] using hi⟩

/-- **The cohomology of `(ℝ^ι, nonconstant vectors)`** is one-dimensional and concentrated in the
degree `|ι| - 1`. -/
theorem exists_isGenerator_nonconst (i₀ : ι) (hr : Fintype.card ι = r + 1) :
    ∃ g : (TopPair.ofSubset (X := TopCat.of (ι → ℝ)) (nonconst ι)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) r, IsGenerator (k := k) g := by
  let V := {i // i ≠ i₀} → ℝ
  have hV : finrank ℝ V = r := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype_compl, hr,
      Fintype.card_subtype_eq, Nat.add_sub_cancel]
  obtain ⟨g, hg⟩ : ∃ g : (TopPair.ofSubset (X := TopCat.of V) {0}ᶜ).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) r, IsGenerator (k := k) g := by
    subst hV
    let e := singularCohomologyComplSingletonFinrankEquivSelf (k := k) (ModuleCat.of k k)
      (OpenPartialHomeomorph.refl V) (mem_univ (0 : V))
    refine ⟨e.symm (1 : k), basis_oneClass_complZero _ ?_⟩
    refine eq_top_iff.2 fun v _ ↦ Submodule.mem_span_singleton.2 ⟨(e v : k), ?_⟩
    rw [← map_smul]
    exact (congrArg e.symm (mul_one (e v : k))).trans (e.symm_apply_apply v)
  let D : TopCat.of (ι → ℝ) ⟶ TopCat.of V := ofHom (differences i₀)
  let S : TopCat.of V ⟶ TopCat.of (ι → ℝ) := ofHom (extendZero i₀)
  have hD : MapsTo D (nonconst ι) {0}ᶜ := mapsTo_differences i₀
  have hS : MapsTo S {0}ᶜ (nonconst ι) := mapsTo_extendZero i₀
  have hid {X : TopCat.{0}} (B : Set X) : 𝟙 (TopPair.ofSubset B) =
      TopPair.ofSubsetMap (𝟙 X) (B := B) (B' := B) (fun _ hx ↦ hx) :=
    (TopPair.ofSubsetMap_id (B := B) fun _ hx ↦ hx).symm
  refine ⟨_, isGenerator_map (TopPair.ofSubsetMap D hD) (fun n ↦ ?_) hg⟩
  refine TopPair.isIso_singularCohomologyMap _ (TopPair.ofSubsetMap S hS) ?_ ?_ _ k _ n
  · rw [← TopPair.ofSubsetMap_comp _ _ hD hS (hS.comp hD), hid]
    refine TopPair.ofSubsetHomotopy (g₀ := D ≫ S) (g₁ := 𝟙 _)
      { toFun z := fun i ↦ z.2 i - (1 - (z.1 : ℝ)) * z.2 i₀
        continuous_toFun := by fun_prop
        map_zero_left t := ?_
        map_one_left t := ?_ } ?_
    · funext i
      by_cases hi : i = i₀
      · subst hi
        simp [D, S, extendZero]
      · simp [D, S, extendZero, differences, hi]
    · funext i
      simp
    · rintro τ t ⟨i, j, hij⟩
      exact ⟨i, j, fun h ↦ hij (sub_left_injective h)⟩
  · have h : S ≫ D = 𝟙 _ := TopCat.ext fun v ↦ funext fun i ↦ by
      simp [D, S, extendZero, differences, i.2]
    have h' : TopPair.ofSubsetMap S hS ≫ TopPair.ofSubsetMap D hD = 𝟙 _ :=
      (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq hS hD (fun _ hx ↦ hx) h).trans (hid _).symm
    rw [h']
    exact TopPair.Homotopy.refl _

end TopComb.HyperplaneCut
