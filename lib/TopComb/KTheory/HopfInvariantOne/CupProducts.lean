module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative
public import TauCeti.AlgebraicTopology.Cohomology.Excision
public import TauCeti.AlgebraicTopology.Cohomology.Point
public import TopComb.ClassifyingSpaces.Circle.CohomologyRing
public import TopComb.KTheory.HopfInvariantOne.Diagonal

/-!
# Cup products in a sphere with one cell attached

Let `T` be the space which is obtained from the sphere `S^V` by attaching a cell, and let
`F : T → S^V ∧ S^V` be a map which describes the reduced diagonal of `T`.

* `TopComb.bijective_singularCohomologyMap_of_isOpenEmbedding`: excision for open embeddings.
* `TopComb.KTheory.TwoCellSpace.Diagonal.exists_cup_eq`: the cup product of two classes of positive
  degree of `T` is the pullback under `F` of a class of `S^V ∧ S^V`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Module Topology Set
open scoped OnePoint unitInterval

namespace TopComb

section Excision

universe w v u

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) {X Y : TopCat.{w}}

/-- **Excision for open embeddings.** An open embedding `f : X → Y` and an open set `B` with
`f(X) ∪ B = Y` give isomorphisms `Hⁿ(Y, B) → Hⁿ(X, f⁻¹(B))`. -/
theorem bijective_singularCohomologyMap_of_isOpenEmbedding (f : X ⟶ Y) (hf : IsOpenEmbedding f)
    {B : Set Y} (hB : IsOpen B) (h : range f ∪ B = univ) (n : ℕ) :
    Function.Bijective (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopPair.ofSubsetMap f (mapsTo_preimage f B)) n) := by
  let φ := TopPair.ofSubsetMap f (mapsTo_preimage f B)
  have hφ : TopPair.Hom.fst φ = f := TopPair.ofSubsetMap_fst _ _
  refine (ConcreteCategory.isIso_iff_bijective _).1 ?_
  refine TopPair.isIso_singularCohomologyMap_of_open_cover φ (by rw [hφ]; exact hf.isEmbedding)
    (fun y hy ↦ ?_) (fun b : Bool ↦ cond b (range f) B)
    (Bool.forall_bool.2 ⟨hB, hf.isOpen_range⟩) (Set.union_eq_iUnion.symm.trans h)
    (Bool.forall_bool.2 ⟨.inl ?_, .inr ?_⟩) n
  · rw [TopPair.range_ofSubset_map, hφ] at hy
    rw [TopPair.range_ofSubset_map]
    exact hy
  · rw [TopPair.range_ofSubset_map]
    exact subset_rfl
  · rw [hφ]
    exact subset_rfl

end Excision

namespace KTheory.TwoCellSpace.Diagonal

variable {V E T W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace T] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [FiniteDimensional ℝ V] [T2Space T] {X : TwoCellSpace V E T}
  {φ : (V × V) ≃ₗ[ℝ] W} (D : X.Diagonal φ)

include D in
/-- The point at infinity of `S^V` has an open neighbourhood in `T` whose inclusion is homotopic to
a constant map. -/
theorem exists_isOpen_nullhomotopic [Nontrivial V] : ∃ B : Set T, IsOpen B ∧ X.base ∞ ∈ B ∧
    (⟨Subtype.val, continuous_subtype_val⟩ : C(B, T)).Nullhomotopic := by
  have : ProperSpace V := FiniteDimensional.proper ℝ _
  obtain ⟨H, h₀, h₁, h₁'⟩ := exists_expansion V
  let A : Set (OnePoint V) := (↑) '' Metric.closedBall (0 : V) 1
  have hA : IsClosed (X.base '' A) := (((isCompact_closedBall (0 : V) 1).image
    OnePoint.continuous_coe).image X.base.continuous).isClosed
  let B : Set T := D.carrier ∩ (D.fst ⁻¹' (X.base '' A))ᶜ
  have he : IsClosedEmbedding X.base := X.base.continuous.isClosedEmbedding X.base_injective
  choose v v' hv _ _ using D.of_mem
  let w : B → OnePoint V := fun t ↦ v t.1 t.2.1
  have hw : Continuous w := by
    rw [he.isEmbedding.continuous_iff]
    exact (D.fst.continuous.comp continuous_subtype_val).congr fun t ↦ hv t.1 t.2.1
  have hw1 (t : B) : H (1, w t) = ∞ := by
    rcases hwt : w t with _ | c
    · exact h₁
    · refine h₁' c ?_
      by_contra h
      exact t.2.2 ⟨w t, ⟨c, mem_closedBall_zero_iff.2 (not_le.1 h).le, hwt.symm⟩, (hv _ _).symm⟩
  refine ⟨B, D.isOpen_carrier.inter (hA.preimage D.fst.continuous).isOpen_compl,
    ⟨D.base_mem _, ?_⟩, X.base ∞, ?_⟩
  · rintro ⟨u, ⟨c, -, rfl⟩, hu⟩
    exact OnePoint.coe_ne_infty c (X.base_injective (hu.trans (D.fst_base _)))
  · refine ((D.fst_homotopic.symm.comp (.refl (⟨Subtype.val, continuous_subtype_val⟩ :
      C(B, T))))).trans ⟨⟨⟨fun p ↦ X.base (H (p.1, w p.2)), by fun_prop⟩, fun t ↦ ?_, fun t ↦ ?_⟩⟩
    · exact (congrArg X.base (h₀ (w t))).trans (hv t.1 t.2.1).symm
    · exact congrArg X.base (hw1 t)

variable {K : Type} [CommRing K]

/-- **Cup products are pulled back from `S^V ∧ S^V`.** For classes `x` and `y` of positive degrees
in the cohomology of `T` there is a class `s` of `S^W = S^V ∧ S^V` with `x ⌣ y = F^* s`. -/
theorem exists_cup_eq [Nontrivial V] {p q n : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) (hn : p + q = n)
    (x : CohomologyGroup K (TopCat.of T) p) (y : CohomologyGroup K (TopCat.of T) q) :
    ∃ s : CohomologyGroup K (TopCat.of (OnePoint W)) n,
      cohomologyCup hn x y = cohomologyMap (TopCat.ofHom D.toSmash) n s := by
  have : ProperSpace V := FiniteDimensional.proper ℝ _
  have : FiniteDimensional ℝ W := φ.finiteDimensional
  have : ProperSpace W := FiniteDimensional.proper ℝ _
  obtain ⟨B, hB, hB', hnull⟩ := D.exists_isOpen_nullhomotopic
  -- relative classes
  have hepi (m : ℕ) (hm : m ≠ 0) (z : CohomologyGroup K (TopCat.of T) m) :
      ∃ z', (TopPair.ofSubset (X := TopCat.of T) B).singularCohomologyπ (ModuleCat.of K K) K
        (ModuleCat.of K K) m z' = z := by
    have := TopPair.epi_singularCohomologyπ_of_nullhomotopic (R := ModuleCat.of K K) (k := K)
      (M := ModuleCat.of K K) (TopPair.ofSubset (X := TopCat.of T) B) hnull hm
    exact (ModuleCat.epi_iff_surjective _).1 this z
  obtain ⟨x', rfl⟩ := hepi p hp x
  obtain ⟨y', rfl⟩ := hepi q hq y
  -- the open set of the smash product
  let j : TopCat.of (OnePoint V) ⟶ TopCat.of T := TopCat.ofHom X.base
  let Q := TopCat.of (OnePoint V × OnePoint V)
  let pr₁ : Q ⟶ TopCat.of (OnePoint V) := TopCat.ofHom ContinuousMap.fst
  let pr₂ : Q ⟶ TopCat.of (OnePoint V) := TopCat.ofHom ContinuousMap.snd
  let m : Q ⟶ TopCat.of (OnePoint W) := TopCat.ofHom ⟨_, continuous_sphereAdd φ⟩
  let A : Set (OnePoint V) := X.base ⁻¹' Bᶜ
  have hA : IsClosed A := hB.isClosed_compl.preimage X.base.continuous
  let O : Set (TopCat.of (OnePoint W)) := (sphereAdd φ '' (A ×ˢ A))ᶜ
  have hO : IsOpen O :=
    ((hA.isCompact.prod hA.isCompact).image (continuous_sphereAdd φ)).isClosed.isOpen_compl
  have hO' : (∞ : OnePoint W) ∈ O := by
    rintro ⟨r, ⟨hr₁, hr₂⟩, hr⟩
    rcases (sphereAdd_eq_infty_iff φ r).1 hr with h | h
    · exact hr₁ (h ▸ hB')
    · exact hr₂ (h ▸ hB')
  have hOB (r : OnePoint V × OnePoint V) (hr : sphereAdd φ r ∈ O) :
      X.base r.1 ∈ B ∨ X.base r.2 ∈ B := by
    by_contra h
    rw [not_or] at h
    exact hr ⟨r, h, rfl⟩
  let F : TopCat.of T ⟶ TopCat.of (OnePoint W) := TopCat.ofHom D.toSmash
  let u₁ : TopCat.of T ⟶ TopCat.of T := TopCat.ofHom D.fst
  let u₂ : TopCat.of T ⟶ TopCat.of T := TopCat.ofHom D.snd
  let i : TopCat.of D.carrier ⟶ TopCat.of T :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have hi : IsOpenEmbedding i := D.isOpen_carrier.isOpenEmbedding_subtypeVal
  have he : IsClosedEmbedding X.base := X.base.continuous.isClosedEmbedding X.base_injective
  choose v₁ v₂ hv₁ hv₂ hv using D.of_mem
  have hc₁ : Continuous fun t : D.carrier ↦ v₁ t.1 t.2 := by
    rw [he.isEmbedding.continuous_iff]
    exact (D.fst.continuous.comp continuous_subtype_val).congr fun t ↦ hv₁ t.1 t.2
  have hc₂ : Continuous fun t : D.carrier ↦ v₂ t.1 t.2 := by
    rw [he.isEmbedding.continuous_iff]
    exact (D.snd.continuous.comp continuous_subtype_val).congr fun t ↦ hv₂ t.1 t.2
  let v : TopCat.of D.carrier ⟶ Q :=
    TopCat.ofHom ⟨fun t ↦ (v₁ t.1 t.2, v₂ t.1 t.2), hc₁.prodMk hc₂⟩
  have e₁ : v ≫ pr₁ ≫ j = i ≫ u₁ := TopCat.ext fun t ↦ (hv₁ t.1 t.2).symm
  have e₂ : v ≫ pr₂ ≫ j = i ≫ u₂ := TopCat.ext fun t ↦ (hv₂ t.1 t.2).symm
  have e₃ : v ≫ m = i ≫ F := TopCat.ext fun t ↦ (hv t.1 t.2).symm
  have hZ : F ⁻¹' O ⊆ u₁ ⁻¹' B ∪ u₂ ⁻¹' B := by
    intro t ht
    by_cases h : t ∈ D.carrier
    · have h1 := hOB (v₁ t h, v₂ t h) (by rw [← hv t h]; exact ht)
      exact h1.imp (fun h2 ↦ by change D.fst t ∈ B; rwa [hv₁ t h])
        fun h2 ↦ by change D.snd t ∈ B; rwa [hv₂ t h]
    · exact (D.of_notMem t h).2.imp (fun h2 ↦ by change D.fst t ∈ B; rwa [h2])
        fun h2 ↦ by change D.snd t ∈ B; rwa [h2]
  have hZ' : m ⁻¹' O ⊆ (pr₁ ≫ j) ⁻¹' B ∪ (pr₂ ≫ j) ⁻¹' B := fun r hr ↦ hOB r hr
  -- the products of the relative classes
  let ν := (λ_ (𝟙_ (ModuleCat.{0} K))).inv
  let ν' := (λ_ (𝟙_ (ModuleCat.{0} K))).hom
  let a := TopCat.singularRelativeCupPullback K ν ν' u₁ u₂ hB hB hZ p q n hn x' y'
  let b := TopCat.singularRelativeCupPullback K ν ν' (pr₁ ≫ j) (pr₂ ≫ j) hB hB hZ' p q n hn x' y'
  have ha : (TopPair.ofSubset (F ⁻¹' O)).singularCohomologyπ (ModuleCat.of K K) K
      (ModuleCat.of K K) n a = cohomologyCup hn
        ((TopPair.ofSubset (X := TopCat.of T) B).singularCohomologyπ (ModuleCat.of K K) K
          (ModuleCat.of K K) p x')
        ((TopPair.ofSubset (X := TopCat.of T) B).singularCohomologyπ (ModuleCat.of K K) K
          (ModuleCat.of K K) q y') := by
    refine (TopCat.singularCohomologyπ_singularRelativeCupPullback K ν ν' u₁ u₂ hB hB hZ p q n hn
      x' y').trans ?_
    obtain ⟨H₁⟩ := D.fst_homotopic
    obtain ⟨H₂⟩ := D.snd_homotopic
    have H₁' : TopCat.Homotopy u₁ (𝟙 _) := H₁
    have H₂' : TopCat.Homotopy u₂ (𝟙 _) := H₂
    rw [H₁'.congr_singularCohomologyMap, H₂'.congr_singularCohomologyMap,
      TopCat.singularCohomologyMap_id, TopCat.singularCohomologyMap_id]
    rfl
  -- the class of the smash product
  obtain ⟨s, hs⟩ : ∃ s : (TopPair.ofSubset O).singularCohomology (ModuleCat.of K K) K
      (ModuleCat.of K K) n, TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap m (mapsTo_preimage m O)) n s = b := by
    let c : TopCat.of (V × V) ⟶ Q := TopCat.ofHom ⟨Prod.map (↑) (↑), by fun_prop⟩
    have hc : IsOpenEmbedding c :=
      OnePoint.isOpenEmbedding_coe.prodMap OnePoint.isOpenEmbedding_coe
    have hcm : IsOpenEmbedding (c ≫ m) := OnePoint.isOpenEmbedding_coe.comp
      φ.toContinuousLinearEquiv.toHomeomorph.isOpenEmbedding
    have hcr : range c ∪ m ⁻¹' O = univ := by
      refine eq_univ_of_forall fun r ↦ ?_
      obtain ⟨r₁, r₂⟩ := r
      induction r₁ using OnePoint.rec with
      | infty => exact .inr hO'
      | coe r₁ =>
        induction r₂ using OnePoint.rec with
        | infty => exact .inr hO'
        | coe r₂ => exact .inl ⟨(r₁, r₂), rfl⟩
    have hcr' : range (c ≫ m) ∪ O = univ := by
      refine eq_univ_of_forall fun r ↦ ?_
      induction r using OnePoint.rec with
      | infty => exact .inr hO'
      | coe r => exact .inl ⟨φ.symm r, congrArg OnePoint.some (φ.apply_symm_apply r)⟩
    have h1 := bijective_singularCohomologyMap_of_isOpenEmbedding (ModuleCat.of K K) K
      (ModuleCat.of K K) c hc (hO.preimage m.hom.continuous) hcr n
    have h2 := bijective_singularCohomologyMap_of_isOpenEmbedding (ModuleCat.of K K) K
      (ModuleCat.of K K) (c ≫ m) hcm hO hcr' n
    obtain ⟨s, hs⟩ := h2.2
      (TopPair.singularCohomologyMap (TopPair.ofSubsetMap c (mapsTo_preimage c (m ⁻¹' O))) n b)
    refine ⟨s, h1.1 ?_⟩
    rw [← hs, ← TopPair.singularCohomologyMap_comp_apply]
    exact congrArg (fun g ↦ TopPair.singularCohomologyMap g n s)
      (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ rfl)
  have key : TopPair.singularCohomologyMap (TopPair.ofSubsetMap F (mapsTo_preimage F O)) n s =
      a := by
    have h1 := bijective_singularCohomologyMap_of_isOpenEmbedding (ModuleCat.of K K) K
      (ModuleCat.of K K) i hi (hO.preimage F.hom.continuous) (eq_univ_of_forall fun t ↦ by
        by_cases h : t ∈ D.carrier
        · exact .inl ⟨⟨t, h⟩, rfl⟩
        · refine .inr ?_
          change D.toSmash t ∈ O
          rw [(D.of_notMem t h).1]
          exact hO') n
    refine h1.1 ?_
    have hvO : MapsTo v (i ⁻¹' (F ⁻¹' O)) (m ⁻¹' O) := fun t ht ↦ by
      change (v ≫ m) t ∈ O
      rw [e₃]
      exact ht
    have h2 : i ⁻¹' (F ⁻¹' O) ⊆ (v ≫ pr₁ ≫ j) ⁻¹' B ∪ (v ≫ pr₂ ≫ j) ⁻¹' B :=
      fun t ht ↦ hZ' (hvO ht)
    have h3 : i ⁻¹' (F ⁻¹' O) ⊆ (i ≫ u₁) ⁻¹' B ∪ (i ≫ u₂) ⁻¹' B := fun t ht ↦ hZ ht
    have h4 := TopCat.singularCohomologyMap_singularRelativeCupPullback K ν ν' u₁ u₂ hB hB hZ i
      (mapsTo_preimage i (F ⁻¹' O)) h3 p q n hn x' y'
    have h5 := TopCat.singularCohomologyMap_singularRelativeCupPullback K ν ν' (pr₁ ≫ j)
      (pr₂ ≫ j) hB hB hZ' v hvO h2 p q n hn x' y'
    rw [TopCat.singularRelativeCupPullback_congr K ν ν' e₁ e₂ hB hB h2 h3] at h5
    have hiF : MapsTo (i ≫ F) (i ⁻¹' (F ⁻¹' O)) O := fun t ht ↦ ht
    refine Eq.trans ?_ (h5.trans h4.symm)
    change _ = TopPair.singularCohomologyMap (TopPair.ofSubsetMap v hvO) n b
    rw [← hs, ← TopPair.singularCohomologyMap_comp_apply,
      ← TopPair.singularCohomologyMap_comp_apply]
    exact congrArg (fun g ↦ TopPair.singularCohomologyMap g n s)
      ((TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ hiF rfl).trans
        (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ hiF e₃).symm)
  exact ⟨(TopPair.ofSubset O).singularCohomologyπ (ModuleCat.of K K) K (ModuleCat.of K K) n s,
    ha.symm.trans ((congrArg _ key.symm).trans
      (TopPair.singularCohomologyπ_singularCohomologyMap_ofSubsetMap F _ n s))⟩

end KTheory.TwoCellSpace.Diagonal

end TopComb
