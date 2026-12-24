module

public import TopComb.ClassifyingSpaces.Circle.NumerableThom
public import TopComb.Cohomology.BorelDimension.BorelThom

/-!
# The Leray–Hirsch map over a base with a numeration

Let `f ≥ 0` be a continuous function on the base `Y` such that the Leray–Hirsch map is bijective
over every open subset on which `f` is bounded. Then it is bijective over `Y`, for coefficients in
an arbitrary commutative ring (`TopComb.bijective_pairLerayHirsch_of_numeration`). As in Dold's
treatment of numerable coverings, `Y` is the union of two open sets each of which, together with
their intersection, is a disjoint union of open sets of this kind.

For a discrete group `G` the classifying space `BG` in Milnor's model has the function
`∑ i · tᵢ`, where `tᵢ` is the `i`-th join coordinate (`TopComb.columnMeanTotal`); the set where it
is less than `N` is covered by the first `N` sets over which `EG → BG` is a product.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Set TopCat TauCeti AlgebraicTopology

universe w

namespace TopComb

section Map

variable {K : Type w} [CommRing K] {M : ModuleCat.{w} K} {ι : ℕ → Type w} [∀ p, Fintype (ι p)]
  {X Y : TopCat.{w}} (π : X ⟶ Y) (Z : Set X)
  (c : ∀ p, ι p → (TopPair.ofSubset Z).singularCohomology (ModuleCat.of K K) K
    (ModuleCat.of K K) p)

/-- The Leray–Hirsch map over the union of pairwise disjoint open sets is bijective if it is
bijective over each of them. -/
theorem bijective_lerayHirschRestrict_iUnion_disjoint {κ : Type w} {W : κ → Set Y}
    (hW : ∀ i, IsOpen (W i)) (hd : Pairwise (Function.onFun Disjoint W)) (m : ℕ)
    (hb : ∀ i, Function.Bijective (lerayHirschRestrict M π Z (W i) c m)) :
    Function.Bijective (lerayHirschRestrict M π Z (⋃ i, W i) c m) := by
  have h₂ := bijective_restrict_pair_iUnion_disjoint M π Z hW hd m
  have h₃ : Function.Bijective (fun a : ∀ i, LHSource M (ι := ι) (of ↥(W i)) m ↦
      fun i ↦ lerayHirschRestrict M π Z (W i) c m (a i)) := Function.Bijective.piMap hb
  have h₁ : Function.Bijective fun (a : LHSource M (ι := ι) (of ↥(⋃ i, W i)) m) (i : κ) ↦
      lhSourceMap M (coverBaseMap (subset_iUnion W i)) m a := by
    have h (q : ℕ) := bijective_restrict_iUnion_disjoint M hW hd q
    refine ⟨fun a b hab ↦ funext fun j ↦ (h _).1 (funext fun i ↦
      congrFun (congrFun hab i) j), fun b ↦ ?_⟩
    choose a ha using fun j : LHIndex ι m ↦ (h j.1.1.2).2 fun i ↦ b i j
    exact ⟨a, funext fun i ↦ funext fun j ↦ congrFun (ha j) i⟩
  refine (Function.Bijective.of_comp_iff' h₂ _).1 ?_
  convert h₃.comp h₁ using 1
  funext a i
  exact (lerayHirschRestrict_naturality π Z (subset_iUnion W i) c m a).symm

/-- The preimages of the intervals `(j - 1, j + 1)`. -/
def numerationBand (f : Y → ℝ) (j : ℕ) : Set Y := f ⁻¹' Ioo ((j : ℝ) - 1) (j + 1)

theorem disjoint_numerationBand (f : Y → ℝ) {i j : ℕ} (h : i + 2 ≤ j ∨ j + 2 ≤ i) :
    Disjoint (numerationBand f i) (numerationBand f j) := by
  refine disjoint_left.2 fun y hy hy' ↦ ?_
  have h₁ := hy.1
  have h₂ := hy.2
  have h₃ := hy'.1
  have h₄ := hy'.2
  rcases h with h | h
  · have : (i : ℝ) + 2 ≤ j := by exact_mod_cast h
    linarith
  · have : (j : ℝ) + 2 ≤ i := by exact_mod_cast h
    linarith

/-- **The Leray–Hirsch map over a base with a numeration.** Let `f ≥ 0` be a continuous function on
the base `Y`, and let the Leray–Hirsch map be bijective in all degrees over every open set on which
`f` is bounded. Then it is bijective over `Y`. -/
theorem bijective_pairLerayHirsch_of_numeration {f : Y → ℝ} (hf : Continuous f)
    (hf₀ : ∀ y, 0 ≤ f y) (hb : ∀ (N : ℕ) (U : Set Y), IsOpen U → (∀ y ∈ U, f y < N) → ∀ q,
      Function.Bijective (lerayHirschRestrict M π Z U c q)) (m : ℕ) :
    Function.Bijective (pairLerayHirsch M (TopPair.ofSubset Z) π c m) := by
  let e : ULift.{w} ℕ → Set Y := fun j ↦ numerationBand f (2 * j.down)
  let o : ULift.{w} ℕ → Set Y := fun j ↦ numerationBand f (2 * j.down + 1)
  let g : ULift.{w} ℕ × ULift.{w} ℕ → Set Y := fun j ↦ e j.1 ∩ o j.2
  have ho (j : ℕ) : IsOpen (numerationBand f j) := isOpen_Ioo.preimage hf
  have hN (j : ℕ) (y) (hy : y ∈ numerationBand f j) : f y < (j + 1 : ℕ) := by
    push_cast
    exact hy.2
  have hed : Pairwise (Function.onFun Disjoint e) := fun i j hij ↦ by
    have hij' : i.down ≠ j.down := fun h ↦ hij (ULift.ext h)
    exact disjoint_numerationBand f (by omega)
  have hod : Pairwise (Function.onFun Disjoint o) := fun i j hij ↦ by
    have hij' : i.down ≠ j.down := fun h ↦ hij (ULift.ext h)
    exact disjoint_numerationBand f (by omega)
  have hgd : Pairwise (Function.onFun Disjoint g) := fun i j hij ↦ by
    by_cases h : i.1 = j.1
    · exact (hod fun h' ↦ hij (Prod.ext h h')).mono inter_subset_right inter_subset_right
    · exact (hed h).mono inter_subset_left inter_subset_left
  have hcov : (⋃ i, e i) ∪ ⋃ i, o i = univ := eq_univ_of_forall fun y ↦ by
    have h₁ := Nat.floor_le (hf₀ y)
    have h₂ := Nat.lt_floor_add_one (f y)
    have hy : y ∈ numerationBand f ⌊f y⌋₊ := ⟨by linarith, h₂⟩
    rcases Nat.even_or_odd' ⌊f y⌋₊ with ⟨j, hj | hj⟩
    · exact Or.inl (mem_iUnion.2 ⟨⟨j⟩, show y ∈ numerationBand f (2 * j) by rwa [← hj]⟩)
    · exact Or.inr (mem_iUnion.2 ⟨⟨j⟩, show y ∈ numerationBand f (2 * j + 1) by rwa [← hj]⟩)
  have hint : (⋃ i, e i) ∩ ⋃ i, o i = ⋃ j, g j := by
    rw [iUnion_inter_iUnion, iUnion_prod']
  have := isIso_restrictPreimagePairMap π Z (S := univ) fun _ ↦ mem_univ _
  refine (bijective_pairLerayHirsch_iff_of_isIso (restrictPreimagePairMap π Z univ)
    (isoOfHomeo (Homeomorph.Set.univ Y)).hom (g := restrictPreimageHom π Z univ)
    (TopCat.ext fun x ↦ congrArg π (restrictPreimagePairMap_fst_apply π Z univ x)) c m).1 ?_
  suffices h : ∀ U : Set Y, U = univ →
      Function.Bijective (lerayHirschRestrict M π Z U c m) from h _ rfl
  rintro U hU
  rw [← hcov] at hU
  subst hU
  refine bijective_lerayHirschRestrict_union π Z (isOpen_iUnion fun _ ↦ ho _)
    (isOpen_iUnion fun _ ↦ ho _) c
    (fun q ↦ bijective_lerayHirschRestrict_iUnion_disjoint π Z c (fun _ ↦ ho _) hed q
      fun j ↦ hb _ _ (ho _) (hN _) q)
    (fun q ↦ bijective_lerayHirschRestrict_iUnion_disjoint π Z c (fun _ ↦ ho _) hod q
      fun j ↦ hb _ _ (ho _) (hN _) q) (fun q ↦ ?_) m
  rw [hint]
  exact bijective_lerayHirschRestrict_iUnion_disjoint π Z c (fun _ ↦ (ho _).inter (ho _)) hgd q
    fun j ↦ hb _ _ ((ho _).inter (ho _)) (fun y hy ↦ hN _ y hy.1) q

/-- The Leray–Hirsch map is bijective over a base `Y` with a continuous function `f ≥ 0` and open
sets `D 0, D 1, …` such that the set `f < N` lies in `D 0 ∪ … ∪ D (N - 1)`, if it is bijective over
the open subsets of the sets `D i`. -/
theorem bijective_pairLerayHirsch_of_numerationCover {f : Y → ℝ} (hf : Continuous f)
    (hf₀ : ∀ y, 0 ≤ f y) {D : ℕ → Set Y} (hD : ∀ i, IsOpen (D i))
    (hfD : ∀ (N : ℕ) (y : Y), f y < N → ∃ i < N, y ∈ D i)
    (hb : ∀ S, IsOpen S → (∃ i, S ⊆ D i) → ∀ q,
      Function.Bijective (lerayHirschRestrict M π Z S c q)) (m : ℕ) :
    Function.Bijective (pairLerayHirsch M (TopPair.ofSubset Z) π c m) := by
  refine bijective_pairLerayHirsch_of_numeration π Z c hf hf₀ (fun N U hU hUN q ↦ ?_) m
  have h : U = ⋃ i ∈ Finset.range N, U ∩ D i := by
    ext y
    simp only [mem_iUnion, mem_inter_iff, Finset.mem_range, exists_prop]
    exact ⟨fun hy ↦ (hfD N y (hUN y hy)).imp fun i hi ↦ ⟨hi.1, hy, hi.2⟩, fun ⟨_, _, hy, _⟩ ↦ hy⟩
  rw [h]
  exact bijective_lerayHirschRestrict_biUnion π Z (fun i ↦ hU.inter (hD i)) c
    (fun S hS ⟨i, hi⟩ ↦ hb S hS ⟨i, hi.trans inter_subset_right⟩) _ q

end Map

/-! ### The function on `BG` -/

section Classifying

variable (G : Type) [Group G]

open BorelDimension

/-- The function `e ↦ ∑ i · tᵢ(e)` on `EG`, where `tᵢ` is the `i`-th join coordinate. -/
def columnMeanTotal (e : universalGSpace G) : ℝ := e.1.sum fun v r ↦ r * v.1

omit [Group G] in
theorem continuous_columnMeanTotal : Continuous (columnMeanTotal G) := by
  refine AbstractSimplicialComplex.continuous_iff_faceInclusion.2 fun τ ↦ ?_
  have hc : Continuous fun y : AbstractSimplicialComplex.StandardSimplex τ.1 ↦
      (y.1 : (Σ _ : ℕ, G) → ℝ) := continuous_induced_dom
  have hs : Continuous fun y : AbstractSimplicialComplex.StandardSimplex τ.1 ↦
      ∑ v ∈ τ.1, y.1 v * (v.1 : ℝ) := by
    have h (v : Σ _ : ℕ, G) : Continuous fun y : AbstractSimplicialComplex.StandardSimplex τ.1 ↦
        y.1 v * (v.1 : ℝ) := ((continuous_apply v).comp hc).mul continuous_const
    fun_prop
  refine hs.congr fun y ↦ ?_
  change _ = (AbstractSimplicialComplex.faceInclusion _ τ y).1.sum fun v r ↦ r * (v.1 : ℝ)
  rw [AbstractSimplicialComplex.faceInclusion_val]
  exact (Finsupp.sum_of_support_subset _
    (AbstractSimplicialComplex.StandardSimplex.support_subset y)
    (fun v r ↦ r * (v.1 : ℝ)) fun _ _ ↦ zero_mul _).symm

theorem columnMeanTotal_smul (g : G) (e : universalGSpace G) :
    columnMeanTotal G (g • e) = columnMeanTotal G e := by
  let σ : (Σ _ : ℕ, G) ≃ Σ _ : ℕ, G := Equiv.sigmaCongrRight fun _ ↦ Equiv.mulLeft g
  have h (e : universalGSpace G) : columnMeanTotal G e = ∑ᶠ v, e.1 v * (v.1 : ℝ) :=
    (finsum_eq_sum_of_support_subset (fun v : Σ _ : ℕ, G ↦ e.1 v * (v.1 : ℝ)) fun _ hv ↦
      Finsupp.mem_support_iff.2 (left_ne_zero_of_mul hv)).symm
  rw [h, h, ← finsum_comp_equiv σ]
  refine finsum_congr fun v ↦ ?_
  change (g • e : universalGSpace G).1 ⟨v.1, g * v.2⟩ * _ = _
  rw [universalGSpace_smul_apply, inv_mul_cancel_left]
  rfl

omit [Group G] in
theorem columnMeanTotal_nonneg (e : universalGSpace G) : 0 ≤ columnMeanTotal G e :=
  Finsupp.sum_nonneg fun v _ ↦ mul_nonneg (coord_nonneg e v) v.1.cast_nonneg

theorem exists_of_columnMeanTotal_lt {e : universalGSpace G} {N : ℕ}
    (h : columnMeanTotal G e < N) : ∃ i < N, classifyingSpaceProj G e ∈ columnSet G i := by
  by_contra! hc
  refine absurd h (not_lt.2 ?_)
  have h1 : ∑ v ∈ e.1.support, e.1 v = 1 := AbstractSimplicialComplex.Realization.sum_eq_one _ e
  calc (N : ℝ) = ∑ v ∈ e.1.support, e.1 v * N := by rw [← Finset.sum_mul, h1, one_mul]
    _ ≤ ∑ v ∈ e.1.support, e.1 v * v.1 := Finset.sum_le_sum fun v hv ↦
      mul_le_mul_of_nonneg_left (Nat.cast_le.2 (not_lt.1 fun hN ↦
        hc v.1 hN (mem_columnSet_iff.2 ⟨v.2, (coord_pos_iff e v).2 hv⟩))) (coord_nonneg e v)

/-- **The numeration of `BG`.** There is a continuous function `f ≥ 0` on `BG` such that the set
`f < N` is contained in the union of the first `N` sets over which `EG → BG` is a product. -/
theorem exists_classifyingSpace_numeration : ∃ f : classifyingSpace G → ℝ, Continuous f ∧
    (∀ b, 0 ≤ f b) ∧ ∀ (N : ℕ) (b : classifyingSpace G), f b < N → ∃ i < N, b ∈ columnSet G i := by
  let f : C(classifyingSpace G, ℝ) := classifyingSpaceLift
    ⟨columnMeanTotal G, continuous_columnMeanTotal G⟩ (columnMeanTotal_smul G)
  have hf (e : universalGSpace G) : f (classifyingSpaceProj G e) = columnMeanTotal G e :=
    classifyingSpaceLift_apply _ _ e
  have hs := (isQuotientCoveringMap_classifyingSpaceProj G).surjective
  refine ⟨f, f.continuous, hs.forall.2 fun e ↦ ?_, fun N ↦ hs.forall.2 fun e h ↦ ?_⟩
  · rw [hf]
    exact columnMeanTotal_nonneg G e
  · rw [hf] at h
    exact exists_of_columnMeanTotal_lt G h

end Classifying

end TopComb
