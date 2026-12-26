module

public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.RingTheory.Localization.FractionRing
public import TopComb.AlgebraicShifting.ExteriorShift

/-!
# Exterior algebraic shifting

Let `K` be a simplicial complex on a finite linearly ordered set `V`, and let `k` be a field.
*Exterior algebraic shifting* is the exterior shifting with respect to a generic basis: the vectors
`f_i = ∑ j, X_{ij} e_j`, whose coefficients are independent variables, in the vector space with
basis `V` over the field of rational functions in these variables.

* `TopComb.AlgebraicShifting.IsShifted K`: a complex is *shifted* if replacing an element of a face
  by a smaller element gives a face.
* `TopComb.AlgebraicShifting.algebraicShift k K`: the exterior algebraic shifting of `K` over the
  field `k`.
* `TopComb.AlgebraicShifting.faceCount_algebraicShift`: it has the same face numbers as `K`.
* `TopComb.AlgebraicShifting.isShifted_algebraicShift`: **it is a shifted complex** (G. Kalai).

The proof of the last statement uses the automorphisms of the field of rational functions that
permute the rows of the matrix of variables.

## References

* G. Kalai, *Algebraic shifting*, in: Computational Commutative Algebra and Combinatorics, Adv.
  Stud. Pure Math. 33 (2002), 121–163.
* A. Björner and G. Kalai, *An extended Euler–Poincaré theorem*, Acta Math. 161 (1988), 279–303.
-/

@[expose] public section

noncomputable section

open Module Submodule TauCeti TauCeti.PreAbstractSimplicialComplex PreAbstractSimplicialComplex

namespace TopComb.AlgebraicShifting

/-! ### Shifted complexes -/

section Shifted

variable {V : Type*} [LinearOrder V]

/-- A simplicial complex on a linearly ordered set is *shifted* if replacing an element of a face by
a smaller element gives a face. -/
def IsShifted (K : PreAbstractSimplicialComplex V) : Prop :=
  ∀ S ∈ K, ∀ j ∈ S, ∀ i ∉ S, i < j → insert i (S.erase j) ∈ K

/-- It suffices to replace elements by the preceding element. -/
theorem isShifted_of_forall_adjacent [Finite V] {K : PreAbstractSimplicialComplex V}
    (h : ∀ S ∈ K, ∀ j ∈ S, ∀ i ∉ S, i < j → (∀ a, i < a → a < j → False) →
      insert i (S.erase j) ∈ K) : IsShifted K := by
  intro S hS j hj i hi hij
  induction hn : {a | i < a ∧ a < j}.ncard using Nat.strong_induction_on generalizing S i j with
    | _ n ih => ?_
  subst hn
  by_cases hadj : ∀ a, i < a → a < j → False
  · exact h S hS j hj i hi hij hadj
  push Not at hadj
  obtain ⟨a, hia, haj, -⟩ := hadj
  have hlt1 : {b | i < b ∧ b < a}.ncard < {b | i < b ∧ b < j}.ncard :=
    Set.ncard_lt_ncard ⟨fun b hb => ⟨hb.1, hb.2.trans haj⟩, fun h => (h ⟨hia, haj⟩).2.false⟩
      (Set.toFinite _)
  have hlt2 : {b | a < b ∧ b < j}.ncard < {b | i < b ∧ b < j}.ncard :=
    Set.ncard_lt_ncard ⟨fun b hb => ⟨hia.trans hb.1, hb.2⟩, fun h => (h ⟨hia, haj⟩).1.false⟩
      (Set.toFinite _)
  by_cases haS : a ∈ S
  · -- first `a` by `i`, then `j` by `a`
    have h1 := ih _ hlt1 S hS a haS i hi hia rfl
    have h2 := ih _ hlt2 _ h1 j (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨haj.ne', hj⟩)) a
      (fun h' => (Finset.mem_insert.mp h').elim hia.ne' (Finset.notMem_erase a S)) haj rfl
    convert h2 using 1
    ext b
    simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨h3, h4⟩)
      · exact .inr ⟨hij.ne, .inl rfl⟩
      · by_cases hba : b = a
        · exact .inl hba
        · exact .inr ⟨h3, .inr ⟨hba, h4⟩⟩
    · rintro (rfl | ⟨h3, rfl | ⟨h4, h5⟩⟩)
      · exact .inr ⟨haj.ne, haS⟩
      · exact .inl rfl
      · exact .inr ⟨h3, h5⟩
  · -- first `j` by `a`, then `a` by `i`
    have h1 := ih _ hlt2 S hS j hj a haS haj rfl
    have h2 := ih _ hlt1 _ h1 a (Finset.mem_insert_self _ _) i
      (fun h' => (Finset.mem_insert.mp h').elim hia.ne fun h' => hi (Finset.mem_of_mem_erase h'))
        hia rfl
    rwa [Finset.erase_insert fun h' => haS (Finset.mem_of_mem_erase h')] at h2

end Shifted

/-! ### Automorphisms of the field -/

section Semilinear

variable {V L : Type*} [LinearOrder V] [Field L] {M : Type*} [AddCommGroup M] [Module L M]
  (e : Basis V L M) (σ : L →+* L)

/-- The map of the exterior algebra that applies the endomorphism `σ` of the field to the
coefficients with respect to the basis `e_S`. -/
def coeffMap : ExteriorAlgebra L M →ₛₗ[σ] ExteriorAlgebra L M where
  toFun x := e.ExteriorAlgebra.repr.symm ((e.ExteriorAlgebra.repr x).mapRange σ (map_zero σ))
  map_add' x y := by
    rw [map_add, Finsupp.mapRange_add (map_add σ), map_add]
  map_smul' c x := by
    have h : (e.ExteriorAlgebra.repr (c • x)).mapRange σ (map_zero σ) =
        σ c • (e.ExteriorAlgebra.repr x).mapRange σ (map_zero σ) := by
      ext S
      simp
    rw [h, map_smul]

variable {e σ}

theorem coeffMap_basis (S : Finset V) : coeffMap e σ (e.ExteriorAlgebra S) =
    e.ExteriorAlgebra S := by
  change e.ExteriorAlgebra.repr.symm ((e.ExteriorAlgebra.repr _).mapRange σ (map_zero σ)) = _
  rw [Basis.repr_self, Finsupp.mapRange_single, map_one, Basis.repr_symm_single_one]

theorem map_units_smul {P Q : Type*} [AddCommGroup P] [AddCommGroup Q] (g : P →+ Q) (ε : ℤˣ) (x : P)
    :
    g (ε • x) = ε • g x := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [one_smul, one_smul]
  · rw [Units.neg_smul, one_smul, Units.neg_smul, one_smul, map_neg]

theorem coeffMap_mul (x y : ExteriorAlgebra L M) :
    coeffMap e σ (x * y) = coeffMap e σ x * coeffMap e σ y := by
  have hx : x ∈ span L (Set.range e.ExteriorAlgebra) := by
    rw [Basis.span_eq]
    exact mem_top
  have hy : y ∈ span L (Set.range e.ExteriorAlgebra) := by
    rw [Basis.span_eq]
    exact mem_top
  induction hx using Submodule.span_induction with
  | zero => rw [zero_mul, map_zero, zero_mul]
  | add a b _ _ ha hb => rw [add_mul, map_add, ha, hb, map_add, add_mul]
  | smul c a _ ha =>
    rw [smul_mul_assoc, LinearMap.map_smulₛₗ, ha, LinearMap.map_smulₛₗ, smul_mul_assoc]
  | mem x hx =>
    obtain ⟨S, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | zero => rw [mul_zero, map_zero, mul_zero]
    | add a b _ _ ha hb => rw [mul_add, map_add, ha, hb, map_add, mul_add]
    | smul c a _ ha =>
      rw [mul_smul_comm, LinearMap.map_smulₛₗ, ha, LinearMap.map_smulₛₗ, mul_smul_comm]
    | mem y hy =>
      obtain ⟨T, rfl⟩ := hy
      rw [coeffMap_basis, coeffMap_basis]
      by_cases h : Disjoint S T
      · rw [basis_mul_of_disjoint e h]
        exact (map_units_smul (coeffMap e σ).toAddMonoidHom _ _).trans (by
          change _ • coeffMap e σ _ = _
          rw [coeffMap_basis])
      · rw [basis_mul_of_not_disjoint e h, map_zero]

theorem coeffMap_mem_exteriorFaceIdeal {K : PreAbstractSimplicialComplex V}
    {x : ExteriorAlgebra L M}
    (hx : x ∈ exteriorFaceIdeal e K) : coeffMap e σ x ∈ exteriorFaceIdeal e K := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [LinearMap.map_smulₛₗ]; exact Submodule.smul_mem _ _ ha
  | mem x hx =>
    obtain ⟨S, hS, rfl⟩ := hx
    rw [coeffMap_basis]
    exact subset_span ⟨S, hS, rfl⟩

theorem basis_singleton (f : Basis V L M) (i : V) :
    f.ExteriorAlgebra {i} = ExteriorAlgebra.ι L (f i) := by
  rw [ExteriorAlgebra.basis_apply_ofCard f (n := 1) (Finset.card_singleton i)]
  have h : Set.powersetCard.ofFinEmbEquiv.symm
      (Set.powersetCard.ofCard (Finset.card_singleton i)) 0 = i :=
    Finset.mem_singleton.mp ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
      (Set.powersetCard.ofCard (Finset.card_singleton i)) _).mp ⟨0, rfl⟩)
  rw [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_zero_apply,
    mul_one, Function.comp_apply, h]

variable [Finite V]

/-- If `σ` sends the coefficients of `f_i` to the coefficients of `f_{τ i}`, then it sends `f_S` to
`f_{τ S}` up to a sign. -/
theorem exists_coeffMap_basis {f : Basis V L M} {τ : Equiv.Perm V}
    (h : ∀ i j, σ (e.repr (f i) j) = e.repr (f (τ i)) j) (S : Finset V) :
    ∃ ε : ℤˣ, coeffMap e σ (f.ExteriorAlgebra S) = ε • f.ExteriorAlgebra (S.image τ) := by
  have := Fintype.ofFinite V
  have hsing : ∀ i, coeffMap e σ (f.ExteriorAlgebra {i}) = f.ExteriorAlgebra {τ i} := by
    intro i
    rw [basis_singleton, basis_singleton, ← e.sum_repr (f i), ← e.sum_repr (f (τ i)), map_sum,
      map_sum,
      map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.map_smul (ExteriorAlgebra.ι L), LinearMap.map_smul (ExteriorAlgebra.ι L),
      LinearMap.map_smulₛₗ (coeffMap e σ), h, ← basis_singleton, coeffMap_basis]
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1, ?_⟩
    rw [Finset.image_empty, one_smul, basis_empty, ← basis_empty e, coeffMap_basis]
  | insert u S hu ih =>
    obtain ⟨ε, hε⟩ := ih
    have hu' : τ u ∉ S.image τ := fun h => by
      obtain ⟨a, ha, hau⟩ := Finset.mem_image.mp h
      exact hu (τ.injective hau ▸ ha)
    have h1 := basis_mul_of_disjoint f (Finset.disjoint_singleton_left.mpr hu)
    have h2 := basis_mul_of_disjoint f (Finset.disjoint_singleton_left.mpr hu')
    have h3 := congrArg (coeffMap e σ) h1
    rw [coeffMap_mul, hsing, hε, mul_smul_comm, h2, ← Finset.insert_eq, ← Finset.insert_eq] at h3
    have h4 : _ = mulSign {u} S • coeffMap e σ (f.ExteriorAlgebra (insert u S)) :=
      h3.trans (map_units_smul (coeffMap e σ).toAddMonoidHom (mulSign {u} S) _)
    refine ⟨(mulSign {u} S)⁻¹ * (ε * mulSign {τ u} (S.image τ)), ?_⟩
    rw [mul_smul, mul_smul, Finset.image_insert, h4, inv_smul_smul]

/-- Let `i < j` be adjacent elements of `V`, and let there be an endomorphism of the field that
exchanges the coefficients of `f_i` and `f_j` and fixes the coefficients of the other vectors of the
basis. If a face of the exterior shifting contains `j` but not `i`, then replacing `j` by `i` gives
a face. -/
theorem insert_erase_mem_exteriorShift {f : Basis V L M} {K : PreAbstractSimplicialComplex V}
    {i j : V}
    (hij : i < j) (hadj : ∀ a, i < a → a < j → False)
    (h : ∀ a b, σ (e.repr (f a) b) = e.repr (f (Equiv.swap i j a)) b) {S : Finset V}
    (hS : S ∈ exteriorShift e f K) (hj : j ∈ S) (hi : i ∉ S) :
    insert i (S.erase j) ∈ exteriorShift e f K := by
  refine ⟨Finset.insert_nonempty _ _, fun hcon => hS.2 ?_⟩
  set T := insert i (S.erase j) with hT
  have hiT : i ∈ T := Finset.mem_insert_self _ _
  have hjT : j ∉ T := fun h' => (Finset.mem_insert.mp h').elim hij.ne' (Finset.notMem_erase j S)
  have hTS : T.image (Equiv.swap i j) = S := by
    have h1 : ∀ a ∈ S.erase j, Equiv.swap i j a = a := fun a ha =>
      Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem (Finset.mem_of_mem_erase ha) hi)
        (Finset.ne_of_mem_erase ha)
    rw [hT, Finset.image_insert, Equiv.swap_apply_left, Finset.image_congr h1, Finset.image_id',
      Finset.insert_erase hj]
  have key : lexSpan e f K T ≤ (lexSpan e f K S).comap (coeffMap e σ) := by
    refine sup_le (fun y hy => mem_sup_left (coeffMap_mem_exteriorFaceIdeal hy)) (span_le.mpr ?_)
    rintro _ ⟨U, ⟨hU, hUT⟩, rfl⟩
    obtain ⟨ε, hε⟩ := exists_coeffMap_basis h U
    change coeffMap e σ (f.ExteriorAlgebra U) ∈ lexSpan e f K S
    rw [hε, units_smul_mem_iff]
    refine mem_sup_right (subset_span ⟨_, ⟨?_, hTS ▸ hUT.image_swap hij hadj hiT hjT⟩, rfl⟩)
    rw [Finset.card_image_of_injective _ (Equiv.injective _), hU, ← hTS,
      Finset.card_image_of_injective _ (Equiv.injective _)]
  obtain ⟨ε, hε⟩ := exists_coeffMap_basis h T
  have h1 : coeffMap e σ (f.ExteriorAlgebra T) ∈ lexSpan e f K S := key hcon
  rwa [hε, units_smul_mem_iff, hTS] at h1

end Semilinear

/-! ### The generic basis -/

section Generic

variable (k V : Type*) [Field k] [LinearOrder V] [Fintype V]

/-- The field of rational functions in the entries of a square matrix with rows and columns in `V`.
-/
abbrev GenericField : Type _ := FractionRing (MvPolynomial (V × V) k)

/-- The matrix whose entries are independent variables. -/
def genericMatrix : Matrix V V (GenericField k V) :=
  (Matrix.mvPolynomialX V V k).map (algebraMap _ _)

omit [LinearOrder V] [Fintype V] in
theorem genericMatrix_apply (i j : V) :
    genericMatrix k V i j = algebraMap (MvPolynomial (V × V) k) _ (MvPolynomial.X (i, j)) := rfl

theorem det_genericMatrix_ne_zero : (genericMatrix k V).det ≠ 0 := by
  rw [genericMatrix, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    (Matrix.det_mvPolynomialX_ne_zero V k)

/-- **The generic basis**: the vectors `f_i = ∑ j, X_{ij} e_j`. -/
def genericBasis : Basis V (GenericField k V) (V → GenericField k V) :=
  Basis.mk (v := genericMatrix k V)
    (Matrix.linearIndependent_rows_of_det_ne_zero (det_genericMatrix_ne_zero k V))
    ((Matrix.linearIndependent_rows_of_det_ne_zero
      (det_genericMatrix_ne_zero k V)).span_eq_top_of_card_eq_finrank' (by simp)).ge

theorem genericBasis_apply (i : V) : genericBasis k V i = genericMatrix k V i :=
    Basis.mk_apply _ _ i

variable {k V}

/-- The automorphism of the field of rational functions that permutes the rows of the matrix. -/
def rowPermutation (τ : Equiv.Perm V) : GenericField k V →+* GenericField k V :=
  (IsFractionRing.ringEquivOfRingEquiv (K := GenericField k V) (L := GenericField k V)
    (MvPolynomial.renameEquiv k (τ.prodCongr (Equiv.refl V))).toRingEquiv).toRingHom

omit [LinearOrder V] [Fintype V] in
theorem rowPermutation_genericMatrix (τ : Equiv.Perm V) (i j : V) :
    rowPermutation τ (genericMatrix k V i j) = genericMatrix k V (τ i) j := by
  rw [genericMatrix_apply, genericMatrix_apply]
  refine (IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _).trans (congrArg _ ?_)
  exact (MvPolynomial.renameEquiv_apply k _ _).trans (MvPolynomial.rename_X _ _)

variable (k)

/-- **Exterior algebraic shifting** (G. Kalai): the exterior shifting of the simplicial complex `K`
with respect to the generic basis over the field `k`. -/
def algebraicShift (K : PreAbstractSimplicialComplex V) : PreAbstractSimplicialComplex V :=
  exteriorShift (Pi.basisFun (GenericField k V) V) (genericBasis k V) K

/-- **Algebraic shifting preserves the face numbers** (G. Kalai). -/
theorem faceCount_algebraicShift (K : PreAbstractSimplicialComplex V) (d : ℕ) :
    (algebraicShift k K).faceCount d = K.faceCount d := faceCount_exteriorShift d

/-- Algebraic shifting is monotone. -/
theorem algebraicShift_mono {K K' : PreAbstractSimplicialComplex V} (h : K ≤ K') :
    algebraicShift k K ≤ algebraicShift k K' := exteriorShift_mono h

/-- **Algebraic shifting gives a shifted complex** (G. Kalai). -/
theorem isShifted_algebraicShift (K : PreAbstractSimplicialComplex V) :
    IsShifted (algebraicShift k K) :=
  isShifted_of_forall_adjacent fun _ hS _ hj _ hi hij hadj =>
    insert_erase_mem_exteriorShift (σ := rowPermutation (Equiv.swap _ _)) hij hadj (fun a b => by
      rw [Pi.basisFun_repr, Pi.basisFun_repr, genericBasis_apply, genericBasis_apply,
        rowPermutation_genericMatrix]) hS hj hi

end Generic

end TopComb.AlgebraicShifting
