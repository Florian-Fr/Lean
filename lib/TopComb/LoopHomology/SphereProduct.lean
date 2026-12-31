module

public import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Projective
public import TauCeti.AlgebraicTopology.Singular.Kunneth.Basic
public import TopComb.LoopHomology.PointCross

@[expose] public section

/-!
# The homology of the product of a space with a homology sphere

Let `R` be a commutative ring, and let `X` and `Y` be spaces with projective homology.

* `crossSum`, `bijective_crossSum`: the Künneth isomorphism
  `⨁_{p + q = n} H_p(X; R) ⊗ H_q(Y; R) ≅ Hₙ(X × Y; R)` as a linear map of a direct sum of modules
  that is given by the bilinear cross product.
* `IsHomologySphereBasis z₀ z`: the homology of `Y` is free on a class `z₀` of degree zero and a
  class `z` of degree `k ≠ 0`.
* In this case every class of `H_{m + k}(X × Y)` has the form `a × z₀ + c × z`
  (`exists_eq_cross_add_cross`), every class of degree `< k` has the form `a × z₀`
  (`exists_eq_cross`), and `c × z = 0` implies `c = 0` (`eq_zero_of_cross_eq_zero`).
-/

noncomputable section

open CategoryTheory MonoidalCategory TauCeti Limits AlgebraicTopology HomologicalComplex
open TopCat (singularHomologyCrossBilinear)
open scoped TensorProduct DirectSum

universe u

namespace TopComb.LoopHomology

variable (R : Type u) [CommRing R] (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]

/-- The pairs of degrees with sum `n`. -/
abbrev DegreePair (n : ℕ) : Type := (fun x : ℕ × ℕ ↦ x.1 + x.2) ⁻¹' {n}

/-- The cross products of all bidegrees with sum `n`, as a linear map on the direct sum of the
tensor products. -/
def crossSum (n : ℕ) :
    (⨁ x : DegreePair n, Homol R X x.1.1 ⊗[R] Homol R Y x.1.2) →ₗ[R] Homol R (X × Y) n :=
  DirectSum.toModule R _ _ fun x ↦ TensorProduct.lift
    (singularHomologyCrossBilinear R (TopCat.of X) (TopCat.of Y) x.1.1 x.1.2 n x.2)

theorem crossSum_lof {n : ℕ} (p q : ℕ) (h : p + q = n) (a : Homol R X p) (b : Homol R Y q) :
    crossSum R X Y n (DirectSum.lof R (DegreePair n)
      (fun x ↦ Homol R X x.1.1 ⊗[R] Homol R Y x.1.2) ⟨(p, q), h⟩ (a ⊗ₜ b)) =
        singularHomologyCrossBilinear R (TopCat.of X) (TopCat.of Y) p q n h a b := by
  rw [crossSum, DirectSum.toModule_lof, TensorProduct.lift.tmul]

/-- **The Künneth theorem** for spaces with projective homology: `crossSum` is bijective. -/
theorem bijective_crossSum (hX : ∀ p, Module.Projective R (Homol R X p))
    (hY : ∀ q, Module.Projective R (Homol R Y q)) (n : ℕ) :
    Function.Bijective (crossSum R X Y n) := by
  have hX' (p : ℕ) : Projective (((singularHomologyFunctor (ModuleCat.{u} R) p).obj
      (𝟙_ (ModuleCat.{u} R))).obj (TopCat.of X)) :=
    (IsProjective.iff_projective _).1 (hX p)
  have hY' (q : ℕ) : Projective (((singularHomologyFunctor (ModuleCat.{u} R) q).obj
      (𝟙_ (ModuleCat.{u} R))).obj (TopCat.of Y)) :=
    (IsProjective.iff_projective _).1 (hY q)
  have : Module.Projective R (𝟙_ (ModuleCat.{u} R)) := inferInstanceAs (Module.Projective R R)
  have hK := TopCat.isIso_singularHomologyKunneth_of_projective_homology (TopCat.of X)
    (TopCat.of Y) (𝟙_ (ModuleCat.{u} R)) (𝟙_ (ModuleCat.{u} R)) n
  let F : DegreePair n → ModuleCat.{u} R := fun x ↦
    ((singularHomologyFunctor (ModuleCat.{u} R) x.1.1).obj (𝟙_ _)).obj (TopCat.of X) ⊗
      ((singularHomologyFunctor (ModuleCat.{u} R) x.1.2).obj (𝟙_ _)).obj (TopCat.of Y)
  let e := (ModuleCat.coprodIsoDirectSum F).symm ≪≫
    @asIso _ _ _ _ (TopCat.singularHomologyKunneth (TopCat.of X)
      (TopCat.of Y) (𝟙_ (ModuleCat.{u} R)) (𝟙_ (ModuleCat.{u} R)) n) hK ≪≫
    ((singularHomologyFunctor (ModuleCat.{u} R) n).mapIso
      (λ_ (𝟙_ (ModuleCat.{u} R)))).app (TopCat.of X ⊗ TopCat.of Y)
  have he : crossSum R X Y n = e.toLinearEquiv.toLinearMap := by
    refine DirectSum.linearMap_ext R fun x ↦ TensorProduct.ext' fun a b ↦ ?_
    refine ((crossSum_lof R X Y x.1.1 x.1.2 x.2 a b).trans
      (TopCat.singularHomologyCrossBilinear_apply R _ _ _ _ _ _ a b)).trans ?_
    have h1 := ConcreteCategory.congr_hom (ModuleCat.lof_coprodIsoDirectSum_inv F x) (a ⊗ₜ[R] b)
    have h2 := ConcreteCategory.congr_hom (TopCat.ι_singularHomologyKunneth (TopCat.of X)
      (TopCat.of Y) (𝟙_ (ModuleCat.{u} R)) (𝟙_ (ModuleCat.{u} R)) n x.1.1 x.1.2 x.2) (a ⊗ₜ[R] b)
    refine congrArg (((singularHomologyFunctor (ModuleCat.{u} R) n).map
      (λ_ (𝟙_ (ModuleCat.{u} R))).hom).app (TopCat.of X ⊗ TopCat.of Y)) (h2.symm.trans ?_)
    exact congrArg (TopCat.singularHomologyKunneth (TopCat.of X) (TopCat.of Y)
      (𝟙_ (ModuleCat.{u} R)) (𝟙_ (ModuleCat.{u} R)) n) h1.symm
  rw [he]
  exact e.toLinearEquiv.bijective

variable {R X Y}

/-- The homology of `Y` is free on the class `z₀` of degree `0` and the class `z` of degree
`k ≠ 0`. -/
structure IsHomologySphereBasis {k : ℕ} (z₀ : Homol R Y 0) (z : Homol R Y k) : Prop where
  /-- The class `z` has positive degree. -/
  ne_zero : k ≠ 0
  /-- The class `z₀` is a basis in degree `0`. -/
  zero : Function.Bijective fun r : R ↦ r • z₀
  /-- The class `z` is a basis in degree `k`. -/
  top : Function.Bijective fun r : R ↦ r • z
  /-- The homology vanishes in all other degrees. -/
  other : ∀ q, q ≠ 0 → q ≠ k → Subsingleton (Homol R Y q)

namespace IsHomologySphereBasis

variable {k : ℕ} {z₀ : Homol R Y 0} {z : Homol R Y k} (hz : IsHomologySphereBasis z₀ z)
include hz

/-- The homology of `Y` is projective. -/
theorem projective (q : ℕ) : Module.Projective R (Homol R Y q) := by
  by_cases h0 : q = 0
  · subst h0
    exact .of_equiv (LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ z₀) hz.zero)
  by_cases hk : q = k
  · subst hk
    exact .of_equiv (LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ z) hz.top)
  have := hz.other q h0 hk
  infer_instance

/-- If every cross product lies in a submodule, then this submodule contains every class of the
product. -/
theorem mem_of_cross_mem (hX : ∀ p, Module.Projective R (Homol R X p)) {n : ℕ}
    (N : Submodule R (Homol R (X × Y) n))
    (h₀ : ∀ a, singularHomologyCrossBilinear R (TopCat.of X) (TopCat.of Y) n 0 n rfl a z₀ ∈ N)
    (h₁ : ∀ m (h : m + k = n) (c : Homol R X m),
      singularHomologyCrossBilinear R (TopCat.of X) (TopCat.of Y) m k n h c z ∈ N)
    (w : Homol R (X × Y) n) : w ∈ N := by
  obtain ⟨t, rfl⟩ := (bijective_crossSum R X Y hX hz.projective n).surjective w
  induction t using DirectSum.induction_on with
  | zero => rw [map_zero]; exact N.zero_mem
  | add s t hs ht => rw [map_add]; exact N.add_mem hs ht
  | of x t =>
    obtain ⟨⟨p, q⟩, hx⟩ := x
    induction t using TensorProduct.inductionOn with
    | add s t hs ht => rw [map_add, map_add]; exact N.add_mem hs ht
    | tmul a b =>
      refine (congrArg (· ∈ N) (crossSum_lof R X Y p q hx a b)).mpr ?_
      by_cases h0 : q = 0
      · subst h0
        obtain ⟨r, rfl⟩ := hz.zero.surjective b
        obtain rfl : p = n := hx
        simp only [map_smul]
        exact N.smul_mem r (h₀ a)
      by_cases hk : q = k
      · subst hk
        obtain ⟨r, rfl⟩ := hz.top.surjective b
        simp only [map_smul]
        exact N.smul_mem r (h₁ p hx a)
      have := hz.other q h0 hk
      rw [Subsingleton.elim b 0, map_zero]
      exact N.zero_mem

/-- Every class of degree `n = m + k` of `X × Y` has the form `a × z₀ + c × z`. -/
theorem exists_eq_cross_add_cross (hX : ∀ p, Module.Projective R (Homol R X p)) {m n : ℕ}
    (h : m + k = n) (w : Homol R (X × Y) n) : ∃ a c,
      w = singularHomologyCrossBilinear R (TopCat.of X) (TopCat.of Y) n 0 n rfl a z₀ +
        singularHomologyCrossBilinear R (TopCat.of X) (TopCat.of Y) m k n h c z := by
  let A := (singularHomologyCrossBilinear R (TopCat.of X) (TopCat.of Y) n 0 n rfl).flip z₀
  let C := (singularHomologyCrossBilinear R (TopCat.of X) (TopCat.of Y) m k n h).flip z
  have hw : w ∈ LinearMap.range A ⊔ LinearMap.range C := by
    refine hz.mem_of_cross_mem hX _
      (fun a ↦ Submodule.mem_sup_left (LinearMap.mem_range_self A a)) (fun m' h' c ↦ ?_) w
    obtain rfl : m' = m := by omega
    exact Submodule.mem_sup_right (LinearMap.mem_range_self C c)
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨c, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hw
  exact ⟨a, c, rfl⟩

/-- Every class of degree `n < k` of `X × Y` has the form `a × z₀`. -/
theorem exists_eq_cross (hX : ∀ p, Module.Projective R (Homol R X p)) {n : ℕ} (h : n < k)
    (w : Homol R (X × Y) n) : ∃ a,
      w = singularHomologyCrossBilinear R (TopCat.of X) (TopCat.of Y) n 0 n rfl a z₀ := by
  let A := (singularHomologyCrossBilinear R (TopCat.of X) (TopCat.of Y) n 0 n rfl).flip z₀
  have hw : w ∈ LinearMap.range A :=
    hz.mem_of_cross_mem hX _ (fun a ↦ LinearMap.mem_range_self A a)
      (fun m' h' c ↦ absurd h' (by omega)) w
  obtain ⟨a, rfl⟩ := hw
  exact ⟨a, rfl⟩

/-- If `c × z = 0`, then `c = 0`. -/
theorem eq_zero_of_cross_eq_zero (hX : ∀ p, Module.Projective R (Homol R X p)) {m n : ℕ}
    (h : m + k = n) {c : Homol R X m}
    (hc : singularHomologyCrossBilinear R (TopCat.of X) (TopCat.of Y) m k n h c z = 0) : c = 0 := by
  rw [← crossSum_lof R X Y, map_eq_zero_iff _
    (bijective_crossSum R X Y hX hz.projective n).injective] at hc
  have h1 : c ⊗ₜ[R] z = 0 :=
    (DirectSum.lof_apply (M := fun x : DegreePair n ↦ Homol R X x.1.1 ⊗[R] Homol R Y x.1.2) R
      ⟨(m, k), h⟩ (c ⊗ₜ[R] z)).symm.trans (congrArg (fun t ↦ t ⟨(m, k), h⟩) hc)
  let e := LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ z) hz.top
  have h2 := congrArg ((TensorProduct.rid R (Homol R X m)).toLinearMap ∘ₗ
    e.symm.toLinearMap.lTensor (Homol R X m)) h1
  have h3 : e.symm z = 1 := e.symm_apply_eq.2 (one_smul R z).symm
  simpa [h3] using h2

end IsHomologySphereBasis

end TopComb.LoopHomology
