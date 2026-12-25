module

public import TopComb.Cohomology.ModTwo.HomologyPairing
public import TauCeti.AlgebraicTopology.Singular.Kunneth.Basic

/-!
# The invariant classes of the square of a space

Let `X` be a space and let `τ` be the exchange of the two factors of `X × X`. A class
`u ∈ Hⁿ(X × X; 𝔽₂)` is given by the bilinear forms `(x, y) ↦ ⟨u, x × y⟩` on `H_p(X) × H_q(X)`,
`p + q = n`, and every family of bilinear forms occurs, by the Künneth theorem
(`TopComb.WreathSquareSpectral.exists_crossEval_eq`). There is no finiteness hypothesis.

For an invariant class `u` of degree `2p` the function `x ↦ ⟨u, x × x⟩` on `H_p(X)` is linear and
defines a class `diagonalPart u ∈ Hᵖ(X; 𝔽₂)`. The sequence
`Hⁿ(X × X) → Hⁿ(X × X)^τ → Hᵖ(X) → 0` of `1 + τ^*` and `diagonalPart` is exact for `n = 2p`
(`TopComb.WreathSquareSpectral.diagonalPart_eq_zero_iff`), and `diagonalPart (a × a) = a`. For odd
`n` every invariant class is of the form `m + τ^* m`
(`TopComb.WreathSquareSpectral.exists_norm_of_odd`).

## References

* P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück, G. M. Ziegler, *Equivariant cohomology of
  configuration spaces mod 2* (2021), arXiv:2004.12350, Section 3.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Limits AlgebraicTopology TauCeti Module Topology TopCat

namespace TopComb.WreathSquareSpectral

open Height (H HomologyGroup dualEquiv cross)
open Postnikov (pull)

local notation "𝔽" => ZMod 2

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p q n : ℕ}

/-- The cross product `H_p(X) × H_q(Y) → H_n(X × Y)`, `p + q = n`. -/
def homologyProduct (h : p + q = n) :
    HomologyGroup X p →ₗ[𝔽] HomologyGroup Y q →ₗ[𝔽] HomologyGroup (X × Y) n :=
  singularHomologyCrossBilinear 𝔽 (TopCat.of X) (TopCat.of Y) p q n h

/-- The bilinear form `(x, y) ↦ ⟨u, x × y⟩` of a class `u` of a product. -/
def crossEval (h : p + q = n) (u : H (X × Y) n) :
    HomologyGroup X p →ₗ[𝔽] HomologyGroup Y q →ₗ[𝔽] 𝔽 :=
  (homologyProduct h).compr₂ (dualEquiv (X × Y) n u)

theorem crossEval_apply (h : p + q = n) (u : H (X × Y) n) (x : HomologyGroup X p)
    (y : HomologyGroup Y q) :
    crossEval h u x y = dualEquiv (X × Y) n u (homologyProduct h x y) := rfl

theorem crossEval_add (h : p + q = n) (u v : H (X × Y) n) :
    crossEval h (u + v) = crossEval h u + crossEval h v := LinearMap.ext₂ fun x y ↦ by
  rw [crossEval_apply, map_add]
  rfl

theorem crossEval_smul (h : p + q = n) (r : 𝔽) (u : H (X × Y) n) :
    crossEval h (r • u) = r • crossEval h u := LinearMap.ext₂ fun x y ↦ by
  rw [crossEval_apply, map_smul]
  rfl

/-- **Künneth**: a class of the product with given bilinear forms. -/
theorem exists_crossEval_eq (n : ℕ) (φ : ∀ p q : ℕ, p + q = n →
    (HomologyGroup X p →ₗ[𝔽] HomologyGroup Y q →ₗ[𝔽] 𝔽)) :
    ∃ u : H (X × Y) n, ∀ p q h, crossEval h u = φ p q h := by
  let Φ := GradedObject.Monoidal.tensorObjDesc
    (X₁ := fun p ↦ ((singularHomologyFunctor _ p).obj (𝟙_ (ModuleCat.{0} 𝔽))).obj (TopCat.of X))
    (X₂ := fun q ↦ ((singularHomologyFunctor _ q).obj (𝟙_ (ModuleCat.{0} 𝔽))).obj (TopCat.of Y))
    (k := n) (A := ModuleCat.of 𝔽 𝔽) fun p q h ↦ ModuleCat.ofHom (TensorProduct.lift (φ p q h))
  let e := singularHomologyKunnethUnitIso (k := 𝔽) (TopCat.of X) (TopCat.of Y) n
  refine ⟨(dualEquiv (X × Y) n).symm (e.inv ≫ Φ).hom, fun p q h ↦ LinearMap.ext₂ fun x y ↦ ?_⟩
  refine (LinearMap.congr_fun ((dualEquiv (X × Y) n).apply_symm_apply (e.inv ≫ Φ).hom) _).trans ?_
  refine (congrArg (e.inv ≫ Φ).hom (singularHomologyCrossBilinear_apply 𝔽 _ _ p q n h x y)).trans ?_
  have h₁ := ConcreteCategory.congr_hom (ι_singularHomologyKunnethUnitIso_hom (k := 𝔽)
    (TopCat.of X) (TopCat.of Y) p q n h) (x ⊗ₜ y)
  have h₂ := ConcreteCategory.congr_hom (GradedObject.Monoidal.ι_tensorObjDesc
    (X₁ := fun p ↦ ((singularHomologyFunctor _ p).obj (𝟙_ (ModuleCat.{0} 𝔽))).obj (TopCat.of X))
    (X₂ := fun q ↦ ((singularHomologyFunctor _ q).obj (𝟙_ (ModuleCat.{0} 𝔽))).obj (TopCat.of Y))
    (k := n) (A := ModuleCat.of 𝔽 𝔽) (fun p q h ↦ ModuleCat.ofHom (TensorProduct.lift (φ p q h)))
    p q h) (x ⊗ₜ y)
  refine (congrArg (e.inv ≫ Φ).hom h₁.symm).trans ?_
  refine (congrArg Φ.hom (ConcreteCategory.congr_hom e.hom_inv_id _)).trans ?_
  exact h₂.trans (TensorProduct.lift.tmul x y)

/-- A class of the product is determined by its bilinear forms. -/
theorem eq_of_crossEval_eq {u v : H (X × Y) n}
    (h : ∀ p q (h : p + q = n), crossEval h u = crossEval h v) : u = v := by
  let e := singularHomologyKunnethUnitIso (k := 𝔽) (TopCat.of X) (TopCat.of Y) n
  refine (dualEquiv (X × Y) n).injective ?_
  suffices h' : e.hom ≫ ModuleCat.ofHom (dualEquiv (X × Y) n u) =
      e.hom ≫ ModuleCat.ofHom (dualEquiv (X × Y) n v) from
    congrArg ModuleCat.Hom.hom ((cancel_epi e.hom).1 h')
  refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q hpq ↦ ?_
  refine ModuleCat.hom_ext (TensorProduct.ext' fun x y ↦ ?_)
  have h₁ := ConcreteCategory.congr_hom (ι_singularHomologyKunnethUnitIso_hom (k := 𝔽)
    (TopCat.of X) (TopCat.of Y) p q n hpq) (x ⊗ₜ y)
  have h₂ := h₁.trans (singularHomologyCrossBilinear_apply 𝔽 _ _ p q n hpq x y).symm
  exact (congrArg (dualEquiv (X × Y) n u) h₂).trans
    ((LinearMap.congr_fun₂ (h p q hpq) x y).trans (congrArg (dualEquiv (X × Y) n v) h₂).symm)

/-- `⟨a × b, x × y⟩ = ⟨a, x⟩ ⟨b, y⟩`. -/
theorem crossEval_cross (h : p + q = n) (a : H X p) (b : H Y q) (x : HomologyGroup X p)
    (y : HomologyGroup Y q) :
    crossEval h (cross h a b) x y = dualEquiv X p a x * dualEquiv Y q b y := by
  rw [crossEval_apply, Height.dualEquiv_apply, Height.dualEquiv_apply, Height.dualEquiv_apply]
  exact Height.kronecker_cross h a b x y

theorem crossEval_cross_of_ne {p' q' : ℕ} (h : p + q = n) (h' : p' + q' = n) (hp : p ≠ p')
    (a : H X p') (b : H Y q') : crossEval h (cross h' a b) = 0 := LinearMap.ext₂ fun x y ↦ by
  rw [crossEval_apply, Height.dualEquiv_apply]
  exact Height.kronecker_cross_of_ne h h' hp a b x y

/-- The exchange of the two factors of `X × X` in cohomology. -/
abbrev swapPull (X : Type) [TopologicalSpace X] (n : ℕ) : H (X × X) n ⟶ H (X × X) n :=
  pull (.prodSwap : C(X × X, X × X)) Height.R n

/-- The homology class `x × y` is mapped to `y × x` by the exchange of the two factors. -/
theorem swap_homologyCross (h : p + q = n) (h' : q + p = n) (x : HomologyGroup X p)
    (y : HomologyGroup X q) : Height.pushHomology (.prodSwap : C(X × X, X × X)) n
      (homologyProduct h x y) = homologyProduct h' y x := by
  let z := singularHomologyCrossBilinear 𝔽 (TopCat.of X) (TopCat.of X) q p n h' y x
  have hz := singularHomologyCrossBilinear_apply 𝔽 (TopCat.of X) (TopCat.of X) q p n h' y x
  have h₁ := ConcreteCategory.congr_hom (singularHomologyCross_comp_map_leftUnitor_comp_map_braiding
    (C := ModuleCat.{0} 𝔽) (TopCat.of X) (TopCat.of X) p q n h) (x ⊗ₜ y)
  refine (congrArg (Height.pushHomology _ n)
    (singularHomologyCrossBilinear_apply 𝔽 (TopCat.of X) (TopCat.of X) p q n h x y)).trans ?_
  change _ = z
  refine h₁.trans ?_
  rcases neg_one_pow_eq_or ℤ (p * q) with he | he <;> rw [he]
  · rw [one_zsmul]
    exact hz.symm
  · rw [neg_one_zsmul]
    refine (congrArg Neg.neg hz.symm).trans ?_
    calc -z = (-1 : 𝔽) • z := (neg_one_smul 𝔽 z).symm
      _ = z := by rw [CharTwo.neg_eq, one_smul]

theorem crossEval_swapPull (h : p + q = n) (h' : q + p = n) (u : H (X × X) n)
    (x : HomologyGroup X p) (y : HomologyGroup X q) :
    crossEval h (swapPull X n u) x y = crossEval h' u y x := by
  rw [crossEval_apply, Height.dualEquiv_pull, swap_homologyCross h h', crossEval_apply]

/-! ### Alternating forms -/

/-- An alternating bilinear form over `𝔽₂` is of the form `ψ(x, y) + ψ(y, x)`. -/
theorem exists_eq_add_flip {V : Type} [AddCommGroup V] [Module 𝔽 V] (φ : V →ₗ[𝔽] V →ₗ[𝔽] 𝔽)
    (hφ : ∀ x, φ x x = 0) : ∃ ψ : V →ₗ[𝔽] V →ₗ[𝔽] 𝔽, φ = ψ + ψ.flip := by
  classical
  let b := Basis.ofVectorSpace 𝔽 V
  let : LinearOrder (Basis.ofVectorSpaceIndex 𝔽 V) := linearOrderOfSTO WellOrderingRel
  refine ⟨b.constr 𝔽 fun i ↦ b.constr 𝔽 fun j ↦ if i < j then φ (b i) (b j) else 0,
    b.ext fun i ↦ b.ext fun j ↦ ?_⟩
  rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.flip_apply, Basis.constr_basis,
    Basis.constr_basis, Basis.constr_basis, Basis.constr_basis]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [ite_eq_left h, ite_eq_right h.not_gt, add_zero]
  · rw [ite_eq_right (lt_irrefl i), add_zero, hφ]
  · rw [ite_eq_right h.not_gt, ite_eq_left h, zero_add]
    have h₁ := hφ (b i + b j)
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hφ, hφ, zero_add,
      add_zero, CharTwo.add_eq_zero] at h₁
    exact h₁.symm

/-! ### Invariant classes -/

theorem crossEval_symm (h : p + p = n) {u : H (X × X) n} (hu : swapPull X n u = u)
    (x y : HomologyGroup X p) : crossEval h u y x = crossEval h u x y :=
  (crossEval_swapPull h h u x y).symm.trans (congrArg (fun u ↦ crossEval h u x y) hu)

/-- The quadratic form of a symmetric bilinear form over `𝔽₂` is linear. -/
def quadraticPart {V : Type} [AddCommGroup V] [Module 𝔽 V] (φ : V →ₗ[𝔽] V →ₗ[𝔽] 𝔽)
    (hφ : ∀ x y, φ y x = φ x y) : V →ₗ[𝔽] 𝔽 where
  toFun x := φ x x
  map_add' x y := by
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hφ x y,
      show φ x x + φ x y + (φ x y + φ y y) = φ x x + φ y y + (φ x y + φ x y) by abel,
      CharTwo.add_self_eq_zero, add_zero]
  map_smul' r x := by
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    exact congrArg (· * _) ((by decide : ∀ r : 𝔽, r * r = r) r)

/-- **The diagonal part** of an invariant class `u` of degree `2p`: the class of degree `p` with
`⟨diagonalPart u, x⟩ = ⟨u, x × x⟩`. -/
def diagonalPart (h : p + p = n) (u : H (X × X) n) (hu : swapPull X n u = u) : H X p :=
  (dualEquiv X p).symm (quadraticPart (crossEval h u) (crossEval_symm h hu))

theorem dualEquiv_diagonalPart (h : p + p = n) (u : H (X × X) n) (hu : swapPull X n u = u)
    (x : HomologyGroup X p) : dualEquiv X p (diagonalPart h u hu) x = crossEval h u x x :=
  LinearMap.congr_fun ((dualEquiv X p).apply_symm_apply _) x

theorem diagonalPart_add (h : p + p = n) (u v : H (X × X) n) (hu : swapPull X n u = u)
    (hv : swapPull X n v = v) (huv : swapPull X n (u + v) = u + v) :
    diagonalPart h (u + v) huv = diagonalPart h u hu + diagonalPart h v hv :=
  (dualEquiv X p).injective (LinearMap.ext fun x ↦ by
    rw [map_add, LinearMap.add_apply, dualEquiv_diagonalPart, dualEquiv_diagonalPart,
      dualEquiv_diagonalPart, crossEval_add]
    rfl)

theorem diagonalPart_smul (h : p + p = n) (r : 𝔽) (u : H (X × X) n) (hu : swapPull X n u = u)
    (hru : swapPull X n (r • u) = r • u) :
    diagonalPart h (r • u) hru = r • diagonalPart h u hu :=
  (dualEquiv X p).injective (LinearMap.ext fun x ↦ by
    rw [map_smul, LinearMap.smul_apply, dualEquiv_diagonalPart, dualEquiv_diagonalPart,
      crossEval_smul]
    rfl)

theorem swapPull_cross_self (h : p + p = n) (a : H X p) :
    swapPull X n (cross h a a) = cross h a a := Height.pull_swap_cross h h a a

/-- The diagonal part of `a × a` is `a`. -/
theorem diagonalPart_cross_self (h : p + p = n) (a : H X p) :
    diagonalPart h (cross h a a) (swapPull_cross_self h a) = a :=
  (dualEquiv X p).injective (LinearMap.ext fun x ↦ by
    rw [dualEquiv_diagonalPart, crossEval_cross]
    exact (by decide : ∀ r : 𝔽, r * r = r) _)

/-- A class whose bilinear forms are symmetric and, on the diagonal, alternating is of the form
`m + τ^* m`. -/
theorem exists_norm_of_alternating {u : H (X × X) n} (hu : swapPull X n u = u)
    (h₀ : ∀ p (h : p + p = n) (x : HomologyGroup X p), crossEval h u x x = 0) :
    ∃ m, u = m + swapPull X n m := by
  classical
  have key (p : ℕ) (h : p + p = n) := exists_eq_add_flip (crossEval h u) (h₀ p h)
  choose ψ hψ using key
  let φ (p q : ℕ) (h : p + q = n) : HomologyGroup X p →ₗ[𝔽] HomologyGroup X q →ₗ[𝔽] 𝔽 :=
    if hpq : p = q then (by subst hpq; exact ψ p h) else if p < q then crossEval h u else 0
  obtain ⟨m, hm⟩ := exists_crossEval_eq n φ
  refine ⟨m, eq_of_crossEval_eq fun p q h ↦ LinearMap.ext₂ fun x y ↦ ?_⟩
  have h' : q + p = n := (add_comm q p).trans h
  have hs : crossEval h' u y x = crossEval h u x y := by
    rw [← crossEval_swapPull h h' u x y, hu]
  rw [crossEval_add, LinearMap.add_apply, LinearMap.add_apply, crossEval_swapPull h h', hm, hm]
  rcases lt_trichotomy p q with hpq | rfl | hpq
  · rw [show φ p q h = crossEval h u from
      (dite_eq_right hpq.ne).trans (ite_eq_left hpq), show φ q p h' = 0 from
      (dite_eq_right hpq.ne').trans (ite_eq_right hpq.not_gt)]
    exact (add_zero _).symm
  · rw [show φ p p h = ψ p h from dite_eq_left rfl]
    exact LinearMap.congr_fun₂ (hψ p h) x y
  · rw [show φ p q h = 0 from (dite_eq_right hpq.ne').trans (ite_eq_right hpq.not_gt),
      show φ q p h' = crossEval h' u from (dite_eq_right hpq.ne).trans (ite_eq_left hpq), hs]
    exact (zero_add _).symm

/-- **The kernel of the diagonal part** consists of the classes `m + τ^* m`. -/
theorem diagonalPart_eq_zero_iff (h : p + p = n) (u : H (X × X) n) (hu : swapPull X n u = u) :
    diagonalPart h u hu = 0 ↔ ∃ m, u = m + swapPull X n m := by
  constructor
  · intro h₀
    refine exists_norm_of_alternating hu fun p' h' x ↦ ?_
    obtain rfl : p' = p := by omega
    rw [← dualEquiv_diagonalPart h' u hu, h₀, map_zero, LinearMap.zero_apply]
  · rintro ⟨m, rfl⟩
    refine (dualEquiv X p).injective (LinearMap.ext fun x ↦ ?_)
    rw [dualEquiv_diagonalPart, crossEval_add, LinearMap.add_apply, LinearMap.add_apply,
      crossEval_swapPull h h, CharTwo.add_self_eq_zero, map_zero, LinearMap.zero_apply]

/-- **Odd degrees**: every invariant class is of the form `m + τ^* m`. -/
theorem exists_norm_of_odd (hn : Odd n) {u : H (X × X) n} (hu : swapPull X n u = u) :
    ∃ m, u = m + swapPull X n m :=
  exists_norm_of_alternating hu fun p h ↦ absurd hn (Nat.not_odd_iff_even.2 ⟨p, h.symm⟩)

/-- **The invariant classes of even degree**: every invariant class is of the form
`a × a + m + τ^* m`. -/
theorem exists_cross_self_add_norm (h : p + p = n) {u : H (X × X) n} (hu : swapPull X n u = u) :
    ∃ (a : H X p) (m : H (X × X) n), u = cross h a a + (m + swapPull X n m) := by
  let a := diagonalPart h u hu
  have hc := swapPull_cross_self h a
  have hv : swapPull X n (u + cross h a a) = u + cross h a a := by rw [map_add, hu, hc]
  obtain ⟨m, hm⟩ := (diagonalPart_eq_zero_iff h _ hv).1 <| (dualEquiv X p).injective <|
    LinearMap.ext fun x ↦ by
      rw [dualEquiv_diagonalPart, crossEval_add, LinearMap.add_apply, LinearMap.add_apply,
        ← dualEquiv_diagonalPart h u hu, ← dualEquiv_diagonalPart h _ hc, diagonalPart_cross_self,
        CharTwo.add_self_eq_zero, map_zero, LinearMap.zero_apply]
  refine ⟨a, m, ?_⟩
  rw [← hm, add_left_comm, ← two_smul 𝔽 (cross h a a), show (2 : 𝔽) = 0 from rfl, zero_smul,
    add_zero]

end TopComb.WreathSquareSpectral
