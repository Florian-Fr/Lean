module

public import TopComb.Cohomology.Singular
public import PaperLib.AlgebraicTopology.SimplicialComplex.IndexedJoinConnectivity
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Product
public import TauCeti.AlgebraicTopology.Cohomology.Point

/-! # Pullback of decomposable cohomology classes to a highly connected domain

The top-degree local class of a point in a manifold is a global top class after forgetting
supports. To show its pullback vanishes, it suffices to express that global class as a sum
of products of positive-degree lower-dimensional classes. A colorful join of d+1
nonempty discrete sets is (d-1)-connected. Consequently all its intermediate positive
cohomology groups vanish, and so do the pullbacks of such products.

The product-of-spheres case is proved using the sphere-product slant decomposition.
-/

@[expose] public section
noncomputable section
namespace TopComb.TopologicalPach

open CategoryTheory Limits TauCeti TopologicalSpace MonoidalCategory
open TopComb.Postnikov (H pull)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Cohomology in a positive degree below connectivity vanishes, with arbitrary module
coefficients. -/
theorem subsingleton_H_of_connBelow {r j : ℕ} (hX : IsConnBelow r X)
    {R : Type} [CommRing R] (M : ModuleCat.{0} R) (hj : j < r) (h0 : 0 < j) :
    Subsingleton (H X M j) := by
  have : PathConnectedSpace X := ((isConnBelow_one_iff X).1 (hX.mono (by omega))).2
  obtain ⟨b⟩ := hX.1
  let f : C(PUnit.{1}, X) := .const _ b
  have hf : f.IsNConnected j :=
    { exists_joined := fun y => ⟨⟨⟩, PathConnectedSpace.joined _ _⟩
      injective := fun k hk x a b _ => by
        have : Subsingleton (HomotopyGroup.Pi k PUnit.{1} x) := inferInstance
        exact Subsingleton.elim a b
      surjective := fun k hk x b =>
        ⟨default, (hX.2 (f x) k (hk.trans_lt hj)).elim _ _⟩ }
  have h := (ModuleCat.mono_iff_injective _).1 (hf.mono_singularCohomologyMap R R M le_rfl)
  have := ModuleCat.subsingleton_of_isZero (TauCeti.isZero_singularCohomology_of_contractibleSpace
    (ModuleCat.of R R) R M (TopCat.of PUnit.{1}) h0.ne')
  exact h.subsingleton

/-- All intermediate groups of a colorful join vanish. -/
theorem subsingleton_H_indexedJoin {d j : ℕ} (A : Fin (d+1) → Type)
    [∀ i, Nonempty (A i)] {R : Type} [CommRing R] (M : ModuleCat.{0} R)
    (hj : j < d) (h0 : 0 < j) :
    Subsingleton (H (indexedJoin A).Realization M j) :=
  subsingleton_H_of_connBelow (isConnBelow_indexedJoin_realization_succ A) M hj h0

/-- A product of positive-degree classes pulls back to zero if one of the two degrees is below
the connectivity of the domain. -/
theorem pull_cup_eq_zero {R : Type} [CommRing R] {M N P : ModuleCat.{0} R}
    {r p q d : ℕ} (hX : IsConnBelow r X) (hp : 0 < p) (hr : p < r)
    (f : C(X,Y)) (μ : M ⊗ N ⟶ P) (e : p+q=d) (a : H Y M p) (b : H Y N q) :
    pull f P d ((TopCat.of Y).singularCup R (λ_ (ModuleCat.of R R)).inv μ p q d e a b) = 0 := by
  have := subsingleton_H_of_connBelow hX M hr hp
  rw [pull, ← TopCat.singularCup_naturality (TopCat.ofHom f)]
  change (TopCat.of X).singularCup R (λ_ (ModuleCat.of R R)).inv μ p q d e
    (pull f M p a) (pull f N q b) = 0
  have hz : pull f M p a = 0 := Subsingleton.elim _ _
  rw [hz]
  simp

/-- Every class in top degree of the product of positive-dimensional spheres pulls back
trivially along a map from a space connected up through one less than that degree. -/
theorem pull_sphereProduct_top_eq_zero {a b : ℕ} {R : Type} [CommRing R]
    (hX : IsConnBelow ((a+1)+(b+1)) X)
    (f : C(X, (TopCat.sphere (a+1) ⊗ TopCat.sphere (b+1) : TopCat)))
    (u : H (TopCat.sphere (a+1) ⊗ TopCat.sphere (b+1) : TopCat)
      (ModuleCat.of R R) ((b+1)+(a+1))) :
    pull f (ModuleCat.of R R) ((b+1)+(a+1)) u = 0 := by
  let S := TopCat.sphere (a+1)
  let T := TopCat.sphere (b+1)
  let k := ModuleCat.of R R
  let x₀ : S := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  let e := TopCat.singularCohomologySphereProdSlantEquiv k T x₀ (b+1)
  have hu : u = e.symm (e u) := (e.symm_apply_apply u).symm
  have h₁ : Subsingleton (H T k ((b+1)+(a+1))) := ModuleCat.subsingleton_of_isZero
    (TauCeti.isZero_singularCohomology_topCatSphere_of_ne R k (b+1) (b+1+a) (by omega))
  have h := TopCat.singularCohomologySphereProdSlantEquiv_symm_apply k T x₀ (b+1) (e u)
  rw [Subsingleton.elim (e u).1 0, map_zero, zero_add] at h
  rw [hu.trans h]
  exact pull_cup_eq_zero hX (by omega : 0 < a+1) (by omega : a+1 < (a+1)+(b+1)) f _ _ _ _

end TopComb.TopologicalPach
