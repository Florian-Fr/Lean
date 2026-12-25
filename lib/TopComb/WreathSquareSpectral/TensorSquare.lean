module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# The tensor square as a module over the group algebra of `ℤ/2`

Let `V` be a module over a commutative ring `k` with a basis `v` indexed by a linearly ordered set
`ι`. The group `ℤ/2`, written as `ℤˣ`, acts on `V ⊗ V` by the exchange of the factors
(`TopComb.WreathSquareSpectral.swapRepresentation`).

* `TopComb.WreathSquareSpectral.tensorSquareEquiv`: as a module over the group algebra, `V ⊗ V` is
  the direct sum of the module with trivial action and `k`-basis `vᵢ ⊗ vᵢ` and of the free module
  with basis `vᵢ ⊗ vⱼ`, `i < j`.
* `TopComb.WreathSquareSpectral.map_tensorSquareEquiv_gradedPart`: for a graded module with a basis
  of homogeneous elements this is an isomorphism of graded modules: the part of degree `n` is
  spanned by the `vᵢ ⊗ vᵢ` with `2 deg vᵢ = n` and the `vᵢ ⊗ vⱼ`, `vⱼ ⊗ vᵢ` with
  `deg vᵢ + deg vⱼ = n`.

References: P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück, G. M. Ziegler, *Equivariant
cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, Lemma 3.1.
-/

@[expose] public section

noncomputable section

open TensorProduct

namespace TopComb.WreathSquareSpectral

/-! ### Representations of `ℤ/2` -/

section Involution

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

/-- The representation of `ℤ/2 = {1, -1}` for which `-1` acts by a linear involution. -/
def involutionRepresentation (t : V →ₗ[k] V) (ht : t ∘ₗ t = LinearMap.id) :
    Representation k ℤˣ V where
  toFun g := if g = 1 then LinearMap.id else t
  map_one' := ite_eq_left rfl
  map_mul' g h := by
    have h₁ : ¬(-1 : ℤˣ) = 1 := by decide
    rcases Int.units_eq_one_or g with rfl | rfl <;> rcases Int.units_eq_one_or h with rfl | rfl
    · rw [mul_one, ite_eq_left rfl]; rfl
    · rw [one_mul, ite_eq_right h₁, ite_eq_left rfl]; rfl
    · rw [mul_one, ite_eq_right h₁, ite_eq_left rfl]; rfl
    · rw [ite_eq_left (by decide), ite_eq_right h₁]; exact ht.symm

theorem involutionRepresentation_neg_one (t : V →ₗ[k] V) (ht : t ∘ₗ t = LinearMap.id) :
    involutionRepresentation t ht (-1) = t :=
  ite_eq_right (t := LinearMap.id) (e := t) (by decide : ¬(-1 : ℤˣ) = 1)

end Involution

variable (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]

/-- The representation of `ℤ/2` on `V ⊗ V` by the exchange of the factors. -/
def swapRepresentation : Representation k ℤˣ (V ⊗[k] V) :=
  involutionRepresentation (TensorProduct.comm k V V).toLinearMap
    (TensorProduct.ext' fun _ _ ↦ rfl)

variable {k V}

@[simp] theorem swapRepresentation_neg_one (x y : V) :
    swapRepresentation k V (-1) (x ⊗ₜ y) = y ⊗ₜ x :=
  LinearMap.congr_fun (involutionRepresentation_neg_one (TensorProduct.comm k V V).toLinearMap
    (TensorProduct.ext' fun _ _ ↦ rfl)) (x ⊗ₜ y)

/-! ### The orbits of the pairs -/

variable (ι : Type*) [LinearOrder ι]

/-- The pairs `(i, j)` with `i < j`. -/
abbrev OrderedPair : Type _ := {p : ι × ι // p.1 < p.2}

variable {ι}

/-- The pair `p` or the pair with exchanged entries. -/
def orbitPair (p : OrderedPair ι) (g : ℤˣ) : ι × ι := if g = 1 then p.1 else p.1.swap

@[simp] theorem orbitPair_one (p : OrderedPair ι) : orbitPair p 1 = p.1 := ite_eq_left rfl

@[simp] theorem orbitPair_neg_one (p : OrderedPair ι) : orbitPair p (-1) = p.1.swap :=
  ite_eq_right (by decide)

variable (ι) in
/-- The decomposition of `ι × ι` into the diagonal and the free orbits of the exchange. -/
def pairEquiv : ι ⊕ (OrderedPair ι × ℤˣ) ≃ ι × ι :=
  Equiv.ofBijective (Sum.elim (fun i ↦ (i, i)) fun z ↦ orbitPair z.1 z.2) <| by
    constructor
    · rintro (i | ⟨⟨⟨i, j⟩, h⟩, g⟩) (i' | ⟨⟨⟨i', j'⟩, h'⟩, g'⟩) e
      · exact congrArg Sum.inl (Prod.ext_iff.1 e).1
      · rcases Int.units_eq_one_or g' with rfl | rfl <;> simp_all <;> order
      · rcases Int.units_eq_one_or g with rfl | rfl <;> simp_all <;> order
      · rcases Int.units_eq_one_or g with rfl | rfl <;>
          rcases Int.units_eq_one_or g' with rfl | rfl <;> simp_all <;> order
    · rintro ⟨i, j⟩
      rcases lt_trichotomy i j with h | rfl | h
      · exact ⟨Sum.inr (⟨(i, j), h⟩, 1), by simp⟩
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr (⟨(j, i), h⟩, -1), by simp⟩

/-! ### The decomposition -/

variable (k ι) in
/-- The direct sum of the trivial module with basis `ι` and the free module with basis the pairs
`i < j`, over the group algebra of `ℤ/2`. -/
abbrev SquareModel : Type _ :=
  (Representation.trivial k ℤˣ (ι →₀ k)).asModule × (OrderedPair ι →₀ MonoidAlgebra k ℤˣ)

variable (k ι) in
/-- The `k`-basis of the direct sum: the basis elements of the trivial module and the translates of
the basis elements of the free module. -/
def squareModelBasis : Module.Basis (ι ⊕ (OrderedPair ι × ℤˣ)) k (SquareModel k ι) :=
  (Finsupp.basisSingleOne.map
    (Representation.trivial k ℤˣ (ι →₀ k)).asModuleEquiv.symm).prod
      ((Finsupp.basis fun _ : OrderedPair ι ↦ MonoidAlgebra.basis ℤˣ k).reindex
        (Equiv.sigmaEquivProd _ _))

theorem squareModelBasis_inl (i : ι) : squareModelBasis k ι (Sum.inl i) =
    ((Representation.trivial k ℤˣ (ι →₀ k)).asModuleEquiv.symm (Finsupp.single i 1), 0) := by
  simp [squareModelBasis]

theorem squareModelBasis_inr (p : OrderedPair ι) (g : ℤˣ) : squareModelBasis k ι (Sum.inr (p, g)) =
    (0, Finsupp.single p (MonoidAlgebra.single g 1)) := by
  simp [squareModelBasis]

variable (v : Module.Basis ι k V)

/-- The `k`-linear isomorphism that maps the basis elements to the elements `vᵢ ⊗ vⱼ`. -/
def squareLinearEquiv : SquareModel k ι ≃ₗ[k] (swapRepresentation k V).asModule :=
  ((squareModelBasis k ι).equiv (v.tensorProduct v) (pairEquiv ι)).trans
    (swapRepresentation k V).asModuleEquiv.symm

theorem squareLinearEquiv_inl (i : ι) : squareLinearEquiv v (squareModelBasis k ι (Sum.inl i)) =
    (swapRepresentation k V).asModuleEquiv.symm (v i ⊗ₜ v i) := by
  refine congrArg (swapRepresentation k V).asModuleEquiv.symm ?_
  exact (Module.Basis.equiv_apply _ _ _ _).trans (Module.Basis.tensorProduct_apply _ _ _ _)

theorem squareLinearEquiv_inr (p : OrderedPair ι) (g : ℤˣ) :
    squareLinearEquiv v (squareModelBasis k ι (Sum.inr (p, g))) =
      (swapRepresentation k V).asModuleEquiv.symm
        (swapRepresentation k V g (v p.1.1 ⊗ₜ v p.1.2)) := by
  refine congrArg (swapRepresentation k V).asModuleEquiv.symm ?_
  refine (Module.Basis.equiv_apply _ _ _ _).trans
    ((Module.Basis.tensorProduct_apply' _ _ _).trans ?_)
  change v (orbitPair p g).1 ⊗ₜ v (orbitPair p g).2 = _
  rcases Int.units_eq_one_or g with rfl | rfl
  · rw [orbitPair_one, map_one]; rfl
  · rw [orbitPair_neg_one, swapRepresentation_neg_one]; rfl

theorem squareLinearEquiv_smul (g : ℤˣ) (x : SquareModel k ι) :
    squareLinearEquiv v (MonoidAlgebra.single g (1 : k) • x) =
      MonoidAlgebra.single g (1 : k) • squareLinearEquiv v x := by
  refine LinearMap.congr_fun (f := (squareLinearEquiv v).toLinearMap ∘ₗ
    DistribSMul.toLinearMap k _ (MonoidAlgebra.single g (1 : k)))
    (g := DistribSMul.toLinearMap k _ (MonoidAlgebra.single g (1 : k)) ∘ₗ
      (squareLinearEquiv v).toLinearMap) ((squareModelBasis k ι).ext ?_) x
  have h (y : V ⊗[k] V) : MonoidAlgebra.single g (1 : k) •
      (swapRepresentation k V).asModuleEquiv.symm y =
        (swapRepresentation k V).asModuleEquiv.symm (swapRepresentation k V g y) :=
    (Representation.asModuleEquiv_symm_map_rho _ g y).symm
  rintro (i | ⟨p, h'⟩)
  · change squareLinearEquiv v (MonoidAlgebra.single g (1 : k) • squareModelBasis k ι (Sum.inl i)) =
      MonoidAlgebra.single g (1 : k) • squareLinearEquiv v (squareModelBasis k ι (Sum.inl i))
    have h₁ : MonoidAlgebra.single g (1 : k) • squareModelBasis k ι (Sum.inl i) =
        squareModelBasis k ι (Sum.inl i) := by
      rw [squareModelBasis_inl, Prod.smul_mk, smul_zero]
      exact congrArg (·, _) (Representation.asModuleEquiv_symm_map_rho
        (Representation.trivial k ℤˣ (ι →₀ k)) g (Finsupp.single i 1)).symm
    rw [h₁, squareLinearEquiv_inl, h]
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [map_one]; rfl
    · rw [swapRepresentation_neg_one]
  · change squareLinearEquiv v
      (MonoidAlgebra.single g (1 : k) • squareModelBasis k ι (Sum.inr (p, h'))) =
      MonoidAlgebra.single g (1 : k) • squareLinearEquiv v (squareModelBasis k ι (Sum.inr (p, h')))
    have h₁ : MonoidAlgebra.single g (1 : k) • squareModelBasis k ι (Sum.inr (p, h')) =
        squareModelBasis k ι (Sum.inr (p, g * h')) := by
      rw [squareModelBasis_inr, squareModelBasis_inr, Prod.smul_mk, smul_zero, Finsupp.smul_single,
        smul_eq_mul, MonoidAlgebra.single_mul_single, one_mul]
    rw [h₁, squareLinearEquiv_inr, squareLinearEquiv_inr, h, map_mul]
    rfl

/-- **The tensor square over the group algebra of `ℤ/2`.** For a module `V` with a basis `v` indexed
by a linearly ordered set, `V ⊗ V` with the exchange of the factors is the direct sum of the module
with trivial action and basis `vᵢ ⊗ vᵢ` and of the free module with basis `vᵢ ⊗ vⱼ`, `i < j`. -/
def tensorSquareEquiv : SquareModel k ι ≃ₗ[MonoidAlgebra k ℤˣ] (swapRepresentation k V).asModule :=
  { MonoidAlgebra.equivariantOfLinearOfComm (squareLinearEquiv v).toLinearMap
      (squareLinearEquiv_smul v) with
    invFun := (squareLinearEquiv v).symm
    left_inv := (squareLinearEquiv v).left_inv
    right_inv := (squareLinearEquiv v).right_inv }

/-- The generators of the trivial summand are mapped to the elements `vᵢ ⊗ vᵢ`. -/
theorem tensorSquareEquiv_diagonal (i : ι) : tensorSquareEquiv v
    ((Representation.trivial k ℤˣ (ι →₀ k)).asModuleEquiv.symm (Finsupp.single i 1), 0) =
      (swapRepresentation k V).asModuleEquiv.symm (v i ⊗ₜ v i) :=
  (congrArg (squareLinearEquiv v) (squareModelBasis_inl i).symm).trans (squareLinearEquiv_inl v i)

/-- The generators of the free summand are mapped to the elements `vᵢ ⊗ vⱼ`, `i < j`. -/
theorem tensorSquareEquiv_pair (p : OrderedPair ι) : tensorSquareEquiv v (0, Finsupp.single p 1) =
    (swapRepresentation k V).asModuleEquiv.symm (v p.1.1 ⊗ₜ v p.1.2) := by
  refine (congrArg (squareLinearEquiv v) (squareModelBasis_inr p 1).symm).trans ?_
  rw [squareLinearEquiv_inr, map_one]
  rfl

/-! ### The grading -/

/-- The part of degree `n` of `V ⊗ V`, for a basis of homogeneous elements of degrees `deg`. -/
def gradedPart (deg : ι → ℕ) (n : ℕ) : Submodule k (V ⊗[k] V) :=
  Submodule.span k {x | ∃ i j, deg i + deg j = n ∧ x = v i ⊗ₜ v j}

/-- The part of degree `n` of the direct sum: the generator with index `i` has degree `2 deg i`, the
generator with index `(i, j)` has degree `deg i + deg j`. -/
def modelGradedPart (deg : ι → ℕ) (n : ℕ) : Submodule k (SquareModel k ι) :=
  Submodule.span k (squareModelBasis k ι '' {z | Sum.elim (fun i ↦ 2 * deg i)
    (fun q ↦ deg q.1.1.1 + deg q.1.1.2) z = n})

/-- The decomposition of `V ⊗ V` is compatible with the grading. -/
theorem map_tensorSquareEquiv_gradedPart (deg : ι → ℕ) (n : ℕ) :
    (modelGradedPart (k := k) deg n).map (((swapRepresentation k V).asModuleEquiv.toLinearMap ∘ₗ
      (squareLinearEquiv v).toLinearMap)) = gradedPart v deg n := by
  rw [modelGradedPart, gradedPart, Submodule.map_span]
  refine congrArg _ (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨_, ⟨i | ⟨p, g⟩, hz, rfl⟩, rfl⟩
    · exact ⟨i, i, (two_mul _).symm.trans hz,
        congrArg (swapRepresentation k V).asModuleEquiv (squareLinearEquiv_inl v i)⟩
    · have h := congrArg (swapRepresentation k V).asModuleEquiv (squareLinearEquiv_inr v p g)
      rw [LinearEquiv.apply_symm_apply] at h
      rcases Int.units_eq_one_or g with rfl | rfl
      · exact ⟨p.1.1, p.1.2, hz, h.trans (by rw [map_one]; rfl)⟩
      · exact ⟨p.1.2, p.1.1, (add_comm _ _).trans hz,
          h.trans (swapRepresentation_neg_one _ _)⟩
  · rintro _ ⟨i, j, hij, rfl⟩
    refine ⟨_, ⟨(pairEquiv ι).symm (i, j), ?_, rfl⟩, ?_⟩
    · obtain ⟨z, hz⟩ := (pairEquiv ι).surjective (i, j)
      rw [← hz, Equiv.symm_apply_apply]
      rcases z with i' | ⟨p, g⟩
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hz
        exact (two_mul _).trans hij
      · change orbitPair p g = (i, j) at hz
        change deg p.1.1 + deg p.1.2 = n
        rcases Int.units_eq_one_or g with rfl | rfl
        · rw [orbitPair_one] at hz
          rw [hz, hij]
        · rw [orbitPair_neg_one] at hz
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hz
          exact (add_comm _ _).trans hij
    · refine (Module.Basis.equiv_apply (squareModelBasis k ι) _ (v.tensorProduct v)
        (pairEquiv ι)).trans ?_
      rw [Equiv.apply_symm_apply, Module.Basis.tensorProduct_apply]

end TopComb.WreathSquareSpectral
