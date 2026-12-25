module

public import TauCeti.AlgebraicTopology.Cohomology.Additivity.Relative
public import TauCeti.AlgebraicTopology.Cohomology.Excision
public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
public import TauCeti.AlgebraicTopology.Cohomology.Local.Basic

@[expose] public section

/-!
# The cohomology of pairs of spaces along continuous maps

For a space `X`, a subset `A` and a commutative ring `k` we write `PairH k X A n` for the singular
cohomology group `Hⁿ(X, A; k)` and `pairPull` for the homomorphism induced by a map of pairs. The
file contains the forms of functoriality, homotopy invariance, excision and additivity that are
used for the classes of framed submanifolds:

* `TopComb.FramedManifolds.pairPull_eq_of_homotopy`: homotopic maps of pairs;
* `TopComb.FramedManifolds.pairPull_eq_zero`: a map with values in the subspace induces zero;
* `TopComb.FramedManifolds.bijective_pairPull_of_isOpenEmbedding`: excision for an open embedding;
* `TopComb.FramedManifolds.pairPull_family_ext`: a class of `(X, X ∖ K)`, where `K` is covered by
  the images of finitely many disjoint open embeddings, is determined by its restrictions along
  these embeddings;
* `TopComb.FramedManifolds.bijective_pairPull_starConvex`: the pairs `(X, X ∖ Q)` for bounded
  star-convex sets `Q` of a normed space.
-/

noncomputable section

open CategoryTheory Limits Set Topology TauCeti

namespace TopComb.FramedManifolds

/-- The singular cohomology group `Hⁿ(X, A; k)`. -/
abbrev PairH (k : Type) [CommRing k] (X : Type) [TopologicalSpace X] (A : Set X) (n : ℕ) : Type :=
  (TopPair.ofSubset (X := TopCat.of X) A).singularCohomology (ModuleCat.of k k) k
    (ModuleCat.of k k) n

variable {k : Type} [CommRing k] {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace W] {A A' : Set X} {B B' : Set Y} {C : Set W}

/-- The homomorphism `Hⁿ(Y, B; k) → Hⁿ(X, A; k)` of a map `f : X → Y` with `f(A) ⊆ B`. -/
def pairPull (f : C(X, Y)) (hf : MapsTo f A B) (n : ℕ) : PairH k Y B n →ₗ[k] PairH k X A n :=
  (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (TopCat.ofHom f) hf) n).hom

theorem pairPull_pairPull (f : C(X, Y)) (hf : MapsTo f A B) (g : C(Y, W)) (hg : MapsTo g B C)
    (n : ℕ) (a : PairH k W C n) :
    pairPull f hf n (pairPull g hg n a) = pairPull (g.comp f) (hg.comp hf) n a := by
  have h := TopPair.ofSubsetMap_comp (TopCat.ofHom f) (TopCat.ofHom g) hf hg (hg.comp hf)
  exact (ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_comp (R := ModuleCat.of k k)
    (k := k) (M := ModuleCat.of k k) _ _ n) a).symm.trans
    (congrArg (fun φ => TopPair.singularCohomologyMap φ n a) h.symm)

theorem mapsTo_id_compl {K Q : Set X} (h : K ⊆ Q) : MapsTo (ContinuousMap.id X) Qᶜ Kᶜ :=
  compl_subset_compl.2 h

theorem pairPull_id (h : MapsTo (ContinuousMap.id X) A A) (n : ℕ) (a : PairH k X A n) :
    pairPull (ContinuousMap.id X) h n a = a := by
  have h' := TopPair.ofSubsetMap_id (X := TopCat.of X) (B := A) h
  exact (congrArg (fun φ => TopPair.singularCohomologyMap φ n a) h').trans
    (ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_id (R := ModuleCat.of k k)
      (k := k) (M := ModuleCat.of k k) _ n) a)

theorem pairPull_congr {f g : C(X, Y)} (h : f = g) (hf : MapsTo f A B) (hg : MapsTo g A B)
    (n : ℕ) : pairPull (k := k) f hf n = pairPull g hg n := by
  subst h
  rfl

/-- **Homotopy invariance**: two maps that are homotopic through maps of pairs induce the same
homomorphism. -/
theorem pairPull_eq_of_homotopy {f g : C(X, Y)} (hf : MapsTo f A B) (hg : MapsTo g A B)
    (H : f.Homotopy g) (hH : ∀ t, ∀ x ∈ A, H (t, x) ∈ B) (n : ℕ) :
    pairPull (k := k) f hf n = pairPull g hg n :=
  congrArg ModuleCat.Hom.hom
    ((TopPair.ofSubsetHomotopy (g₀ := TopCat.ofHom f) (g₁ := TopCat.ofHom g) H
      hH).congr_singularCohomologyMap (ModuleCat.of k k) k (ModuleCat.of k k) n)

theorem subsingleton_pairH_univ (n : ℕ) : Subsingleton (PairH k X (univ : Set X) n) :=
  ModuleCat.subsingleton_of_isZero <|
    TopPair.isZero_singularCohomology_of_isZero_singularHomology _ _ _ n fun j _ =>
      TopPair.isZero_singularHomology_of_surjective_map _ _
        (fun x => ⟨(⟨x, mem_univ x⟩ : (univ : Set X)), rfl⟩) j

/-- **Maps into the subspace** induce zero on the cohomology of the pair. -/
theorem pairPull_eq_zero {f : C(X, Y)} (hf : MapsTo f A B) (h : ∀ x, f x ∈ B) (n : ℕ) :
    pairPull (k := k) f hf n = 0 := by
  ext a
  have h' : MapsTo f univ B := fun x _ => h x
  have h₁ := pairPull_pairPull (ContinuousMap.id X) (mapsTo_univ _ A) f h' n a
  have := subsingleton_pairH_univ (k := k) (X := X) n
  exact h₁.symm.trans ((congrArg _ (Subsingleton.elim (pairPull f h' n a) 0)).trans (map_zero _))

/-- **Excision for open embeddings**: for an open embedding `e : X → Y` and a closed set `K` in the
image, `Hⁿ(Y, Y ∖ K) → Hⁿ(X, X ∖ e⁻¹(K))` is bijective. -/
theorem bijective_pairPull_of_isOpenEmbedding {e : C(X, Y)} (he : IsOpenEmbedding e)
    {K : Set Y} (hK : IsClosed K) (hKe : K ⊆ range e) (h : MapsTo e A Kᶜ)
    (hA : ∀ x, e x ∉ K → x ∈ A) (n : ℕ) : Function.Bijective (pairPull (k := k) e h n) := by
  let φ := TopPair.ofSubsetMap (TopCat.ofHom e) h
  refine (ConcreteCategory.isIso_iff_bijective (TopPair.singularCohomologyMap φ n)).1 ?_
  have hφ : TopPair.Hom.fst φ = TopCat.ofHom e := TopPair.ofSubsetMap_fst _ _
  refine TopPair.isIso_singularCohomologyMap_of_open_cover φ (by rw [hφ]; exact he.isEmbedding)
    (fun y hy ↦ ?_) (fun b : Bool ↦ cond b (range e) Kᶜ)
    (Bool.forall_bool.2 ⟨hK.isOpen_compl, he.isOpen_range⟩) ?_
    (Bool.forall_bool.2 ⟨.inl ?_, .inr ?_⟩) n
  · rw [TopPair.range_ofSubset_map, hφ] at hy
    rw [TopPair.range_ofSubset_map]
    exact hA _ hy
  · refine eq_univ_of_forall fun y => mem_iUnion.2 ?_
    by_cases hy : y ∈ K
    · exact ⟨true, hKe hy⟩
    · exact ⟨false, hy⟩
  · rw [TopPair.range_ofSubset_map]
    exact subset_rfl
  · rw [hφ]
    exact subset_rfl

/-- **Additivity**: let `e i : X i → Y`, `i ∈ ι`, be open embeddings with disjoint images that cover
the closed set `K`. A class of `(Y, Y ∖ K)` is determined by its restrictions along the `e i`. -/
theorem pairPull_family_ext {ι : Type} {X : ι → Type} [∀ i, TopologicalSpace (X i)]
    {e : ∀ i, C(X i, Y)} (he : ∀ i, IsOpenEmbedding (e i))
    (hd : ∀ i j x y, e i x = e j y → i = j) {K : Set Y} (hK : IsClosed K)
    (hKe : ∀ y ∈ K, ∃ i, y ∈ range (e i)) {A : ∀ i, Set (X i)} (h : ∀ i, MapsTo (e i) (A i) Kᶜ)
    (hA : ∀ i x, e i x ∉ K → x ∈ A i) (n : ℕ) {a b : PairH k Y Kᶜ n}
    (hab : ∀ i, pairPull (e i) (h i) n a = pairPull (e i) (h i) n b) : a = b := by
  let P (i : ι) : TopPair := TopPair.ofSubset (X := TopCat.of (X i)) (A i)
  let g (i : ι) : P i ⟶ TopPair.ofSubset (X := TopCat.of Y) Kᶜ :=
    TopPair.ofSubsetMap (TopCat.ofHom (e i)) (h i)
  let φ : TopPair.sigma P ⟶ TopPair.ofSubset (X := TopCat.of Y) Kᶜ :=
    Cofan.IsColimit.desc (TopPair.sigmaCofanIsColimit P) g
  have hφ (x : Σ i, X i) : TopPair.Hom.fst φ x = e x.1 x.2 :=
    (TopPair.sigmaCofanIsColimit_desc_fst_apply P g x).trans
      (TopPair.ofSubsetMap_fst_apply (TopCat.ofHom (e x.1)) (h x.1) x.2)
  have hφe : IsOpenEmbedding (TopPair.Hom.fst φ) := by
    refine .of_continuous_injective_isOpenMap (TopPair.Hom.fst φ).hom.continuous ?_ ?_
    · rintro ⟨i, x⟩ ⟨j, y⟩ hxy
      replace hxy : e i x = e j y := (hφ ⟨i, x⟩).symm.trans (hxy.trans (hφ ⟨j, y⟩))
      obtain rfl : i = j := hd i j x y hxy
      exact congrArg _ ((he i).injective hxy)
    · refine isOpenMap_sigma.2 fun i => ?_
      rw [show (fun a => TopPair.Hom.fst φ ⟨i, a⟩) = e i from funext fun a => hφ ⟨i, a⟩]
      exact (he i).isOpenMap
  have hiso : IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) φ n) := by
    refine TopPair.isIso_singularCohomologyMap_of_open_cover φ hφe.isEmbedding
      (fun x hx ↦ ?_) (fun b : Bool ↦ cond b (range (TopPair.Hom.fst φ)) Kᶜ)
      (Bool.forall_bool.2 ⟨hK.isOpen_compl, hφe.isOpen_range⟩) ?_
      (Bool.forall_bool.2 ⟨.inl ?_, .inr subset_rfl⟩) n
    · rw [TopPair.range_ofSubset_map] at hx
      rw [TopPair.mem_range_sigma_map, TopPair.range_ofSubset_map]
      exact hA _ _ fun hxK => hx ((hφ x).symm ▸ hxK)
    · refine eq_univ_of_forall fun y => mem_iUnion.2 ?_
      by_cases hy : y ∈ K
      · obtain ⟨i, x, hx⟩ := hKe y hy
        exact ⟨true, ⟨i, x⟩, (hφ ⟨i, x⟩).trans hx⟩
      · exact ⟨false, hy⟩
    · rw [TopPair.range_ofSubset_map]
      exact subset_rfl
  refine ((ConcreteCategory.isIso_iff_bijective _).1 hiso).1 ?_
  refine Concrete.isLimit_ext _ (TopPair.isLimitFanSingularCohomology P (ModuleCat k)
    (ModuleCat.of k k) k (ModuleCat.of k k) n) _ _ ?_
  rintro ⟨i⟩
  have hfac : TopPair.sigmaι P i ≫ φ = g i :=
    Cofan.IsColimit.fac (TopPair.sigmaCofanIsColimit P) g i
  have hc (z : PairH k Y Kᶜ n) : TopPair.singularCohomologyMap (TopPair.sigmaι P i) n
      (TopPair.singularCohomologyMap φ n z) = pairPull (e i) (h i) n z :=
    (ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_comp (R := ModuleCat.of k k)
      (k := k) (M := ModuleCat.of k k) (TopPair.sigmaι P i) φ n) z).symm.trans
      (congrArg (fun ψ => TopPair.singularCohomologyMap ψ n z) hfac)
  exact (hc a).trans ((hab i).trans (hc b).symm)

/-- **Bounded star-convex sets** `Q ∋ y` of a normed space: the restriction
`Hⁿ(E, E ∖ y) → Hⁿ(E, E ∖ Q)` is bijective. -/
theorem bijective_pairPull_starConvex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} {y : E} (hQ : StarConvex ℝ y Q) (hy : y ∈ Q) (hQb : Bornology.IsBounded Q)
    (h : MapsTo (ContinuousMap.id E) Qᶜ {y}ᶜ) (n : ℕ) :
    Function.Bijective (pairPull (k := k) (ContinuousMap.id E) h n) :=
  (ConcreteCategory.isIso_iff_bijective _).1
    (isIso_singularCohomologyMap_compl_of_starConvex (ModuleCat.of k k) k (ModuleCat.of k k) hQ hy
      hQb n)

end TopComb.FramedManifolds
