module

public import TopComb.SpectralSequence.Convergence
public import Mathlib.Algebra.DirectSum.Module

/-!
# Modules placed in one degree

* `TopComb.InDegree Γ d i`: the part of degree `i` of the graded module that consists of the module
  `Γ` in the degree `d` and of zero in the other degrees. It is the module of the functions with
  values in `Γ` on the set of the proofs of `i = d`: this set has one element for `i = d` and is
  empty otherwise.
* `TopComb.InDegree.equiv`, `TopComb.InDegree.subsingleton`: the module is `Γ` for `i = d` and zero
  for `i ≠ d`.
* `TopComb.InDegree.nonempty_pi_equiv`, `TopComb.InDegree.subsingleton_pi`: products of such
  modules with different degrees.
* `TopComb.subsingleton_of_prod_equiv`: if `H × R ≅ R`, then `H = 0`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Theorem 20.27, p. 374.
-/

@[expose] public section

noncomputable section

namespace TopComb

/-- **The module `Γ` placed in the degree `d`**: the part of degree `i` of this graded module, which
is `Γ` for `i = d` and zero otherwise. -/
abbrev InDegree (Γ : Type) (d i : ℕ) : Type := PLift (i = d) → Γ

namespace InDegree

variable (R : Type) [Ring R] {Γ Γ' : Type} [AddCommGroup Γ] [Module R Γ] [AddCommGroup Γ']
  [Module R Γ'] {d d' i i' : ℕ}

/-- The part of degree `d` of the module `Γ` placed in the degree `d` is `Γ`. -/
def equiv (h : i = d) : InDegree Γ d i ≃ₗ[R] Γ :=
  have : Unique (PLift (i = d)) := ⟨⟨⟨h⟩⟩, fun _ => rfl⟩
  LinearEquiv.funUnique (PLift (i = d)) R Γ

omit [AddCommGroup Γ] in
/-- The parts of the other degrees are zero. -/
theorem subsingleton (h : i ≠ d) : Subsingleton (InDegree Γ d i) :=
  have : IsEmpty (PLift (i = d)) := ⟨fun h' => h h'.down⟩
  inferInstance

/-- Isomorphic modules in the same degree. -/
def congr (e : Γ ≃ₗ[R] Γ') : InDegree Γ d i ≃ₗ[R] InDegree Γ' d i :=
  LinearEquiv.piCongrRight fun _ => e

variable {ι : Type} {G : ι → Type} [∀ t, AddCommGroup (G t)] [∀ t, Module R (G t)] {D : ι → ℕ}

/-- If exactly one of the modules `G t` is placed in the degree `i`, the part of degree `i` of the
product is this module. -/
theorem nonempty_pi_equiv (t : ι) (h : ∀ s, i = D s ↔ s = t) :
    Nonempty ((∀ s, InDegree (G s) (D s) i) ≃ₗ[R] G t) := by
  let f : (∀ s, InDegree (G s) (D s) i) →ₗ[R] G t :=
    (equiv R ((h t).2 rfl)).toLinearMap ∘ₗ LinearMap.proj t
  refine ⟨LinearEquiv.ofBijective f ⟨fun x y hxy => funext fun s => ?_, fun y => ?_⟩⟩
  · by_cases hs : s = t
    · subst hs
      exact (equiv R ((h s).2 rfl)).injective hxy
    · have := subsingleton (Γ := G s) (fun h' => hs ((h s).1 h'))
      exact Subsingleton.elim _ _
  · classical
    refine ⟨Pi.single (M := fun s => InDegree (G s) (D s) i) t
      ((equiv R ((h t).2 rfl)).symm y), ?_⟩
    exact (congrArg (equiv R ((h t).2 rfl)) (Pi.single_eq_same t _)).trans
      (LinearEquiv.apply_symm_apply _ y)

omit [∀ t, AddCommGroup (G t)] in
/-- If none of the modules `G t` is placed in the degree `i`, the part of degree `i` of the product
is zero. -/
theorem subsingleton_pi (h : ∀ s, i ≠ D s) : Subsingleton (∀ s, InDegree (G s) (D s) i) :=
  ⟨fun x y => funext fun s => by
    have := subsingleton (Γ := G s) (h s)
    exact Subsingleton.elim _ _⟩

end InDegree

section Zero

variable {R A B C : Type*} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]

variable (R A B) in
/-- Two modules that are zero are isomorphic. -/
theorem nonempty_equiv_of_subsingleton [Subsingleton A] [Subsingleton B] :
    Nonempty (A ≃ₗ[R] B) :=
  ⟨LinearEquiv.ofBijective 0 ⟨fun _ _ _ => Subsingleton.elim _ _,
    fun _ => ⟨0, Subsingleton.elim _ _⟩⟩⟩

variable (R A B) in
/-- A factor that is zero can be left out on the right. -/
def equivProdOfSubsingleton [Subsingleton B] : A ≃ₗ[R] A × B :=
  LinearEquiv.ofBijective (LinearMap.inl R A B) ⟨LinearMap.inl_injective,
    fun x => ⟨x.1, Prod.ext rfl (Subsingleton.elim _ _)⟩⟩

end Zero

/-- If `H × R ≅ R` for a module `H` over a commutative ring `R`, then `H = 0`. -/
theorem subsingleton_of_prod_equiv {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]
    (e : (H × R) ≃ₗ[R] R) : Subsingleton H := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  -- the elements `(x, 0)` and `(0, 1)` have a common multiple
  have h : e (0, 1) • (x, (0 : R)) = e (x, 0) • ((0 : H), (1 : R)) :=
    e.injective (by rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm])
  have h' : e (x, 0) = 0 := by
    have := congrArg Prod.snd h
    simpa using this.symm
  exact congrArg Prod.fst (e.map_eq_zero_iff.1 h')

end TopComb
