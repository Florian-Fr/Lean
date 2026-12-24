module

public import TauCeti.AlgebraicTopology.Cohomology.Additivity.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Additivity.Relative
public import TopComb.Cohomology.ThomArbitraryBase
public import Mathlib.Topology.PartitionOfUnity

/-!
# The Thom isomorphism over a numerable base

Let `E → B` be a real vector bundle of rank `r ≥ 2` with a Thom class `u ∈ Hʳ(E, E₀; K)`, where
`K` is any commutative ring. The Thom map `a ↦ π^*a ⌣ u` is bijective over finite unions of
trivializing open sets. Over an infinite base a passage to the limit over such unions works for
field coefficients, but in general a `lim¹` term may occur. This file avoids it for bases with a
countable partition of unity subordinate to trivializing sets, with all coefficients.

The argument is that of A. Dold for numerable covers. From the partition of unity `ρ` one gets the
continuous function `f = ∑ n ρₙ`, and the set `f < n` lies in the union of the first `n`
trivializing sets. The open sets `Wⱼ = f⁻¹(j - 1, j + 1)` for even `j` are pairwise disjoint, so are
those for odd `j`, and so are the sets `f⁻¹(j, j + 1)`, whose union is the intersection of the
two unions. Cohomology of a disjoint union of open sets is a product, hence the Thom map is
bijective over these three unions, and one Mayer–Vietoris step gives the result over `B`.

* `TopComb.bijective_pullbackCupRestrict_iUnion_disjoint`: `a ↦ q^*a ⌣ u` is bijective over a
  disjoint union of open sets if it is over each of them.
* `TopComb.bijective_pullbackCup_of_numeration`: the same over the whole base, for a base
  with a function `f` as above.
* `TopComb.IsThomClass.bijective_thomMap_of_partition`: the Thom isomorphism over a base with a
  countable partition of unity subordinate to trivializing sets.

This is used for the Gysin sequence of the universal circle bundle with integral coefficients,
T. tom Dieck, *Transformation Groups* (de Gruyter 1987), III.2, p. 184.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Topology Set Bundle Module TauCeti

universe w

namespace TopComb

/-- The projections of a product of modules jointly identify it with the module of families. -/
theorem bijective_of_isLimit_fan {K : Type w} [CommRing K] {ι : Type w} {P : ModuleCat.{w} K}
    {A : ι → ModuleCat.{w} K} (f : ∀ i, P ⟶ A i) (h : IsLimit (Fan.mk P f)) :
    Function.Bijective (fun (x : P) (i : ι) ↦ f i x) := by
  constructor
  · intro x y hxy
    have key : ModuleCat.ofHom (LinearMap.toSpanSingleton K P x) =
        ModuleCat.ofHom (LinearMap.toSpanSingleton K P y) := by
      refine Fan.IsLimit.hom_ext h _ _ fun i ↦ ?_
      ext
      simpa using congrFun hxy i
    simpa using ConcreteCategory.congr_hom key (1 : K)
  · intro y
    let g : ModuleCat.of K K ⟶ P :=
      Fan.IsLimit.lift h fun i ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton K (A i) (y i))
    refine ⟨g (1 : K), funext fun i ↦ ?_⟩
    have := ConcreteCategory.congr_hom (Fan.IsLimit.fac h
      (fun i ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton K (A i) (y i))) i) (1 : K)
    simpa using this

section Disjoint

variable {K : Type w} [CommRing K] (M : ModuleCat.{w} K) {X Y : TopCat.{w}} (q : X ⟶ Y) (Z : Set X)
  {ι : Type w} {W : ι → Set Y}

/-- The canonical map from the disjoint union of subsets to their union. -/
private def sigmaToUnion (W : ι → Set Y) : TopCat.of (Σ i, W i) ⟶ TopCat.of ↥(⋃ i, W i) :=
  TopCat.ofHom ⟨fun x ↦ ⟨x.2.1, mem_iUnion.2 ⟨x.1, x.2.2⟩⟩,
    continuous_sigma fun i ↦ continuous_inclusion (subset_iUnion W i)⟩

private theorem isIso_sigmaToUnion (hW : ∀ i, IsOpen (W i))
    (hd : Pairwise (Function.onFun Disjoint W)) : IsIso (sigmaToUnion W) := by
  refine TopCat.isIso_of_bijective_of_isOpenMap _ ⟨?_, ?_⟩ ?_
  · rintro ⟨i, x, hx⟩ ⟨j, y, hy⟩ hxy
    obtain rfl : x = y := congrArg Subtype.val hxy
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hd hij) hx hy
    rfl
  · rintro ⟨y, hy⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    exact ⟨⟨i, y, hi⟩, rfl⟩
  · exact isOpenMap_sigma.2 fun i ↦ (hW i).isOpenMap_inclusion (subset_iUnion W i)

/-- The cohomology of a disjoint union of open sets is the product of their cohomologies. -/
theorem bijective_restrict_iUnion_disjoint (hW : ∀ i, IsOpen (W i))
    (hd : Pairwise (Function.onFun Disjoint W)) (p : ℕ) :
    Function.Bijective
      (fun (a : (TopCat.of ↥(⋃ i, W i)).singularCohomology (ModuleCat.of K K) K M p) (i : ι) ↦
        TopCat.singularCohomologyMap (coverBaseMap (subset_iUnion W i)) p a) := by
  have := isIso_sigmaToUnion hW hd
  have h₁ : Function.Bijective (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := M) (sigmaToUnion W) p) :=
    ((TauCeti.singularCohomologyFunctor (ModuleCat.of K K) K M p).mapIso
      (asIso (sigmaToUnion W)).op).toLinearEquiv.bijective
  have h₂ := bijective_of_isLimit_fan _ (isLimitFanSingularCohomology
    (fun i ↦ TopCat.of (W i)) (ModuleCat.{w} K) (ModuleCat.of K K) K M p)
  convert h₂.comp h₁ using 1
  funext a i
  exact ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp
    (TopCat.sigmaι (fun i ↦ TopCat.of (W i)) i) (sigmaToUnion W) p) a

/-- The canonical map from the disjoint union of the pairs over the sets `W i` to the pair over
their union. -/
private def sigmaToPair (W : ι → Set Y) :
    TopPair.sigma (fun i ↦ TopPair.ofInclusion
      (inter_subset_left : q ⁻¹' W i ∩ Z ⊆ q ⁻¹' W i)) ⟶
      TopPair.ofInclusion (inter_subset_left : q ⁻¹' (⋃ i, W i) ∩ Z ⊆ q ⁻¹' (⋃ i, W i)) :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun x ↦ ⟨x.2.1, mem_iUnion.2 ⟨x.1, x.2.2⟩⟩,
      continuous_sigma fun i ↦ continuous_inclusion (preimage_mono (subset_iUnion W i))⟩)
    (TopCat.ofHom ⟨fun x ↦ ⟨x.2.1, mem_iUnion.2 ⟨x.1, x.2.2.1⟩, x.2.2.2⟩,
      continuous_sigma fun i ↦ continuous_inclusion
        (inter_subset_inter_left Z (preimage_mono (subset_iUnion W i)))⟩)
    (by ext; rfl)

private theorem isIso_sigmaToPair (hW : ∀ i, IsOpen (W i))
    (hd : Pairwise (Function.onFun Disjoint W)) : IsIso (sigmaToPair q Z W) := by
  have : IsIso (TopPair.Hom.fst (sigmaToPair q Z W)) := by
    refine TopCat.isIso_of_bijective_of_isOpenMap _ ⟨?_, ?_⟩ ?_
    · rintro ⟨i, x, hx⟩ ⟨j, y, hy⟩ hxy
      obtain rfl : x = y := congrArg Subtype.val hxy
      obtain rfl : i = j := by
        by_contra hij
        exact disjoint_left.1 (hd hij) hx hy
      rfl
    · rintro ⟨y, hy⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      exact ⟨⟨i, y, hi⟩, rfl⟩
    · exact isOpenMap_sigma.2 fun i ↦ ((hW i).preimage q.hom.continuous).isOpenMap_inclusion
        (preimage_mono (subset_iUnion W i))
  refine TopPair.isIso_of_isIso_fst_of_surjective_snd _ ?_
  rintro ⟨y, hy, hz⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hy
  exact ⟨⟨i, y, hi, hz⟩, rfl⟩

/-- The relative cohomology of the pair over a disjoint union of open sets is the product of the
relative cohomologies over these sets. -/
theorem bijective_restrict_pair_iUnion_disjoint (hW : ∀ i, IsOpen (W i))
    (hd : Pairwise (Function.onFun Disjoint W)) (m : ℕ) :
    Function.Bijective
      (fun (a : (TopPair.ofInclusion (inter_subset_left :
          q ⁻¹' (⋃ i, W i) ∩ Z ⊆ q ⁻¹' (⋃ i, W i))).singularCohomology (ModuleCat.of K K) K M m)
          (i : ι) ↦
        TopPair.singularCohomologyMap (coverPairMap q Z (subset_iUnion W i)) m a) := by
  have := isIso_sigmaToPair q Z hW hd
  have h₁ : Function.Bijective (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := M) (sigmaToPair q Z W) m) :=
    ((TopPair.singularCohomologyFunctor (ModuleCat.of K K) K M m).mapIso
      (asIso (sigmaToPair q Z W)).op).toLinearEquiv.bijective
  have h₂ := bijective_of_isLimit_fan _ (TauCeti.TopPair.isLimitFanSingularCohomology
    (fun i ↦ TopPair.ofInclusion (inter_subset_left : q ⁻¹' W i ∩ Z ⊆ q ⁻¹' W i))
    (ModuleCat.{w} K) (ModuleCat.of K K) K M m)
  convert h₂.comp h₁ using 1
  funext a i
  refine Eq.trans ?_ (TopPair.singularCohomologyMap_comp_apply (TopPair.sigmaι _ i)
    (sigmaToPair q Z W) m a)
  exact congrArg (fun f ↦ TopPair.singularCohomologyMap f m a)
    (TopPair.hom_ext_of_fst _ (coverPairMap_fst q Z (subset_iUnion W i)))

/-- **The map `a ↦ q^*a ⌣ u` over a disjoint union.** If it is bijective over each member of a
family of pairwise disjoint open sets, it is bijective over their union. -/
theorem bijective_pullbackCupRestrict_iUnion_disjoint (hW : ∀ i, IsOpen (W i))
    (hd : Pairwise (Function.onFun Disjoint W)) {n p m : ℕ} (h : p + n = m)
    (u : (TopPair.ofSubset Z).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (hb : ∀ i, Function.Bijective (TopCat.pullbackCupRestrict q Z M (W i) n p m h u)) :
    Function.Bijective (TopCat.pullbackCupRestrict q Z M (⋃ i, W i) n p m h u) := by
  have h₁ := bijective_restrict_iUnion_disjoint M hW hd p
  have h₂ := bijective_restrict_pair_iUnion_disjoint M q Z hW hd m
  have h₃ : Function.Bijective (fun a : ∀ i, (TopCat.of (W i)).singularCohomology
      (ModuleCat.of K K) K M p ↦ fun i ↦ TopCat.pullbackCupRestrict q Z M (W i) n p m h u (a i)) :=
    Function.Bijective.piMap hb
  refine (Function.Bijective.of_comp_iff' h₂ _).1 ?_
  convert h₃.comp h₁ using 1
  funext a i
  exact (TopCat.pullbackCupRestrict_naturality q Z M (subset_iUnion W i) h u a).symm

/-- Vanishing of relative cohomology over each member of a family of pairwise disjoint open sets
gives vanishing over the union. -/
theorem isZero_pair_iUnion_disjoint (hW : ∀ i, IsOpen (W i))
    (hd : Pairwise (Function.onFun Disjoint W)) (m : ℕ)
    (hz : ∀ i, IsZero ((TopPair.ofInclusion (inter_subset_left :
      q ⁻¹' W i ∩ Z ⊆ q ⁻¹' W i)).singularCohomology (ModuleCat.of K K) K M m)) :
    IsZero ((TopPair.ofInclusion (inter_subset_left :
      q ⁻¹' (⋃ i, W i) ∩ Z ⊆ q ⁻¹' (⋃ i, W i))).singularCohomology (ModuleCat.of K K) K M m) := by
  have := fun i ↦ ModuleCat.subsingleton_of_isZero (hz i)
  have h := (bijective_restrict_pair_iUnion_disjoint M q Z hW hd m).1.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

end Disjoint

section Numeration

variable {K : Type w} [CommRing K] (M : ModuleCat.{w} K) {X Y : TopCat.{w}} (q : X ⟶ Y) (Z : Set X)

/-- The preimages of the intervals `(j - 1, j + 1)`. -/
private def band (f : Y → ℝ) (j : ℕ) : Set Y := f ⁻¹' Ioo ((j : ℝ) - 1) (j + 1)

/-- The preimages of the intervals `(j, j + 1)`. -/
private def gap (f : Y → ℝ) (j : ℕ) : Set Y := f ⁻¹' Ioo (j : ℝ) (j + 1)

/-- **The map `a ↦ q^*a ⌣ u` over a base with a numeration.** Let `f ≥ 0` be a continuous function
on the base `Y`, and suppose that `a ↦ q^*a ⌣ u` is bijective in all degrees over every open set on
which `f` is bounded, with vanishing relative cohomology one degree below that of `u`. Then
`a ↦ q^*a ⌣ u` is bijective over `Y`. -/
theorem bijective_pullbackCup_of_numeration {f : Y → ℝ} (hf : Continuous f) (hf₀ : ∀ y, 0 ≤ f y)
    {n p m : ℕ} (h : p + n = m)
    (u : (TopPair.ofSubset Z).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (hb : ∀ (N : ℕ) (U : Set Y), IsOpen U → (∀ y ∈ U, f y < N) → ∀ i,
      Function.Bijective (TopCat.pullbackCupRestrict q Z M U n i (i + n) rfl u))
    (hz : ∀ (N : ℕ) (U : Set Y), IsOpen U → (∀ y ∈ U, f y < N) → ∀ j, j + 1 = n →
      IsZero ((TopPair.ofInclusion (inter_subset_left :
        q ⁻¹' U ∩ Z ⊆ q ⁻¹' U)).singularCohomology (ModuleCat.of K K) K M j)) :
    Function.Bijective ((TopPair.ofSubset Z).pullbackCup M q n p m h u) := by
  let e : ULift.{w} ℕ → Set Y := fun j ↦ band f (2 * j.down)
  let o : ULift.{w} ℕ → Set Y := fun j ↦ band f (2 * j.down + 1)
  let g : ULift.{w} ℕ → Set Y := fun j ↦ gap f j.down
  have hbo (j : ℕ) : IsOpen (band f j) := isOpen_Ioo.preimage hf
  have hgo (j : ℕ) : IsOpen (gap f j) := isOpen_Ioo.preimage hf
  have hbN (j : ℕ) (y) (hy : y ∈ band f j) : f y < (j + 1 : ℕ) := by push_cast; exact hy.2
  have hgN (j : ℕ) (y) (hy : y ∈ gap f j) : f y < (j + 1 : ℕ) := by push_cast; exact hy.2
  -- Bands with the same parity are disjoint, and so are gaps.
  have hbd {i j : ℕ} (hij : i + 2 ≤ j) : Disjoint (band f i) (band f j) :=
    disjoint_left.2 fun y hy hy' ↦ by
      have : (i : ℝ) + 2 ≤ j := by exact_mod_cast hij
      have h₁ := hy.2
      have h₂ := hy'.1
      linarith
  have hgd {i j : ℕ} (hij : i < j) : Disjoint (gap f i) (gap f j) :=
    disjoint_left.2 fun y hy hy' ↦ by
      have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      have h₁ := hy.2
      have h₂ := hy'.1
      linarith
  have hed : Pairwise (Function.onFun Disjoint e) := fun i j hij ↦ by
    have hij' : i.down ≠ j.down := fun h ↦ hij (ULift.ext h)
    rcases Nat.lt_or_gt_of_ne hij' with h | h
    · exact hbd (by omega)
    · exact (hbd (by omega)).symm
  have hod : Pairwise (Function.onFun Disjoint o) := fun i j hij ↦ by
    have hij' : i.down ≠ j.down := fun h ↦ hij (ULift.ext h)
    rcases Nat.lt_or_gt_of_ne hij' with h | h
    · exact hbd (by omega)
    · exact (hbd (by omega)).symm
  have hgd' : Pairwise (Function.onFun Disjoint g) := fun i j hij ↦ by
    have hij' : i.down ≠ j.down := fun h ↦ hij (ULift.ext h)
    rcases Nat.lt_or_gt_of_ne hij' with h | h
    · exact hgd h
    · exact (hgd h).symm
  -- The two unions cover the base and meet in the gaps.
  have hcov : (⋃ i, e i) ∪ ⋃ i, o i = univ := eq_univ_of_forall fun y ↦ by
    have h₁ := Nat.floor_le (hf₀ y)
    have h₂ := Nat.lt_floor_add_one (f y)
    have hy : y ∈ band f ⌊f y⌋₊ := ⟨by linarith, h₂⟩
    rcases Nat.even_or_odd' ⌊f y⌋₊ with ⟨j, hj | hj⟩
    · exact Or.inl (mem_iUnion.2 ⟨⟨j⟩, show y ∈ band f (2 * j) by rwa [← hj]⟩)
    · exact Or.inr (mem_iUnion.2 ⟨⟨j⟩, show y ∈ band f (2 * j + 1) by rwa [← hj]⟩)
  have hint : (⋃ i, e i) ∩ ⋃ i, o i = ⋃ i, g i := by
    ext y
    simp only [mem_inter_iff, mem_iUnion, ULift.exists]
    constructor
    · rintro ⟨⟨i, hi⟩, j, hj⟩
      have hi₁ : ((2 * i : ℕ) : ℝ) - 1 < f y := hi.1
      have hi₂ : f y < ((2 * i : ℕ) : ℝ) + 1 := hi.2
      have hj₁ : ((2 * j + 1 : ℕ) : ℝ) - 1 < f y := hj.1
      have hj₂ : f y < ((2 * j + 1 : ℕ) : ℝ) + 1 := hj.2
      push_cast at hi₁ hi₂ hj₁ hj₂
      have h₁ : (j : ℝ) < i + 1 := by linarith
      have h₂ : (i : ℝ) < j + 2 := by linarith
      have h₁' : j < i + 1 := by exact_mod_cast h₁
      have h₂' : i < j + 2 := by exact_mod_cast h₂
      obtain rfl | rfl : i = j ∨ i = j + 1 := by omega
      · exact ⟨2 * i, by push_cast; linarith, by push_cast; linarith⟩
      · push_cast at hi₁ hi₂
        exact ⟨2 * j + 1, by push_cast; linarith, by push_cast; linarith⟩
    · rintro ⟨j, hj₁, hj₂⟩
      rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
      · push_cast at hj₁ hj₂
        exact ⟨⟨i, by push_cast; linarith, by push_cast; linarith⟩,
          ⟨i, by push_cast; linarith, by push_cast; linarith⟩⟩
      · push_cast at hj₁ hj₂
        exact ⟨⟨i + 1, by push_cast; linarith, by push_cast; linarith⟩,
          ⟨i, by push_cast; linarith, by push_cast; linarith⟩⟩
  refine (TopCat.bijective_pullbackCupRestrict_univ_iff q Z M h u).1 ?_
  rw [← hcov]
  refine TopCat.bijective_pullbackCupRestrict_union q Z M (isOpen_iUnion fun _ ↦ hbo _)
    (isOpen_iUnion fun _ ↦ hbo _) u
    (fun i _ ↦ bijective_pullbackCupRestrict_iUnion_disjoint M q Z (fun _ ↦ hbo _) hed rfl u
      fun j ↦ hb _ _ (hbo _) (hbN _) i)
    (fun i _ ↦ bijective_pullbackCupRestrict_iUnion_disjoint M q Z (fun _ ↦ hbo _) hod rfl u
      fun j ↦ hb _ _ (hbo _) (hbN _) i)
    (fun i _ ↦ ?_) (fun j hj ↦ ?_) h
  · rw [hint]
    exact bijective_pullbackCupRestrict_iUnion_disjoint M q Z (fun _ ↦ hgo _) hgd' rfl u
      fun j ↦ hb _ _ (hgo _) (hgN _) i
  · rw [hint]
    exact isZero_pair_iUnion_disjoint M q Z (fun _ ↦ hgo _) hgd' j
      fun i ↦ hz _ _ (hgo _) (hgN _) j hj

end Numeration

/-- **The numeration of a countable partition of unity.** There is a continuous function `f ≥ 0`
such that every point with `f y < N` lies in one of the first `N` positive sets. -/
theorem exists_numeration {Y : Type*} [TopologicalSpace Y] (ρ : PartitionOfUnity ℕ Y) :
    ∃ f : Y → ℝ, Continuous f ∧ (∀ y, 0 ≤ f y) ∧
      ∀ (N : ℕ) (y : Y), f y < N → ∃ i < N, 0 < ρ i y := by
  refine ⟨fun y ↦ ∑ᶠ i, ρ i y * i, ?_, fun y ↦ finsum_nonneg fun i ↦
    mul_nonneg (ρ.nonneg i y) i.cast_nonneg, fun N y hy ↦ ?_⟩
  · refine continuous_finsum (fun i ↦ (ρ i).continuous.mul continuous_const)
      (ρ.locallyFinite.subset fun i y hy ↦ ?_)
    exact left_ne_zero_of_mul hy
  · by_contra! hN
    have hfin : (Function.support fun i ↦ ρ i y).Finite := ρ.locallyFinite.point_finite y
    have h₁ : (N : ℝ) = ∑ᶠ i, ρ i y * N := by
      rw [← finsum_mul, ρ.sum_eq_one (mem_univ y), one_mul]
    refine absurd hy (not_lt.2 (h₁.le.trans ?_))
    refine finsum_le_finsum (hfin.subset fun i hi ↦ left_ne_zero_of_mul hi)
      (hfin.subset fun i hi ↦ left_ne_zero_of_mul hi) fun i ↦ ?_
    by_cases hi : i < N
    · have : ρ i y = 0 := le_antisymm (hN i hi) (ρ.nonneg i y)
      simp [this]
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast not_lt.1 hi) (ρ.nonneg i y)

section Thom

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E : B → Type w} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [VectorBundle ℝ F E] {K : Type w} [CommRing K] (M : ModuleCat.{w} K)

/-- A vector bundle is **countably numerable** if there is a countable partition of unity on the
base whose members are positive only over base sets of linear trivializations. -/
def IsCountablyNumerable (F : Type w) [NormedAddCommGroup F] [NormedSpace ℝ F] (E : B → Type w)
    [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] : Prop :=
  ∃ ρ : PartitionOfUnity ℕ B, ∀ i,
    ∃ (e : Trivialization F (π F E)) (_ : e.IsLinear ℝ), {b | 0 < ρ i b} ⊆ e.baseSet

omit [VectorBundle ℝ F E] in
/-- **The Thom isomorphism over a numerable base, arbitrary coefficients.** Let `E → B` be a real
vector bundle of rank `r ≥ 2` with a countable partition of unity subordinate to trivializing
sets, let `K` be a commutative ring and `u ∈ Hʳ(E, E₀; K)` a Thom class. Then the Thom map
`a ↦ π^*a ⌣ u` is bijective from `Hᵖ(B; M)` onto `Hᵖ⁺ʳ(E, E₀; M)`, for every degree `p` and every
`K`-module `M`. -/
theorem IsThomClass.bijective_thomMap_of_partition (hE : IsCountablyNumerable F E)
    (hF : 2 ≤ finrank ℝ F)
    {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ F)}
    (hu : IsThomClass F E u) {p m : ℕ} (h : p + finrank ℝ F = m) :
    Function.Bijective (thomMap F E M (finrank ℝ F) p m h u) := by
  obtain ⟨ρ, hρ⟩ := hE
  obtain ⟨f, hf, hf₀, hfN⟩ := exists_numeration ρ
  have hcov (N : ℕ) (U : Set B) (hU : ∀ y ∈ U, f y < N) :
      U = ⋃ i ∈ Finset.range N, U ∩ {b | 0 < ρ i b} := by
    ext y
    simp only [mem_iUnion, mem_inter_iff, Finset.mem_range, exists_prop]
    exact ⟨fun hy ↦ (hfN N y (hU y hy)).imp fun i hi ↦ ⟨hi.1, hy, hi.2⟩, fun ⟨_, _, hy, _⟩ ↦ hy⟩
  have ho (U : Set B) (hUo : IsOpen U) (i : ℕ) : IsOpen (U ∩ {b | 0 < ρ i b}) :=
    hUo.inter (isOpen_lt continuous_const (ρ i).continuous)
  have ht (U : Set B) (i : ℕ) : ∃ (e : Trivialization F (π F E)) (_ : e.IsLinear ℝ),
      U ∩ {b | 0 < ρ i b} ⊆ e.baseSet :=
    let ⟨e, he, hs⟩ := hρ i
    ⟨e, he, inter_subset_right.trans hs⟩
  rw [thomMap_def, thomPairProj_def]
  refine bijective_pullbackCup_of_numeration M (Y := TopCat.of B)
    (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩) (zeroSectionCompl F E) hf hf₀ h u
    (fun N U hUo hU i ↦ ?_) (fun N U hUo hU j hj ↦ ?_)
  · rw [hcov N U hU]
    exact hu.bijective_pullbackCupRestrict_biUnion M hF (Finset.range N) (fun i _ ↦ ho U hUo i)
      (fun i _ ↦ ht U i) rfl
  · have := isZero_singularCohomology_thomPairOver_biUnion (F := F) (E := E) (k := K)
      (ModuleCat.of K K) M (Finset.range N) (W := fun i ↦ U ∩ {b | 0 < ρ i b})
      (fun i _ ↦ ho U hUo i) (fun i _ ↦ ht U i) (n := j) (by omega)
    rwa [← hcov N U hU] at this

end Thom

end TopComb
