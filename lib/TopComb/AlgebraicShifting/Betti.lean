module

public import TopComb.Rigidity.Generic
public import TopComb.AlgebraicShifting.NearCone

/-!
# Algebraic shifting preserves the Betti numbers

Let `K` be a simplicial complex on a finite linearly ordered set `V` with smallest element `v`, and
let `Δ` be its exterior algebraic shifting over a field `k`.

* `TopComb.AlgebraicShifting.finrank_redHom_eq_ncard_apexFreeFacets`: **the reduced Betti number of
  `K` in degree `d` over `k` is the number of faces `S` of `Δ` with `d + 1` elements for which
  `v ∉ S` and `S ∪ {v} ∉ Δ`** (Björner and Kalai).
* `TopComb.AlgebraicShifting.finrank_redHom_algebraicShift`: `K` and `Δ` have the same reduced Betti
  numbers over `k`.
* `TopComb.AlgebraicShifting.nonempty_homotopyEquiv_sphereWedge_algebraicShift`: `Δ` is homotopy
  equivalent to a wedge of spheres.

The proof compares two ranks. In the coordinates of the basis `e_S` the multiplication by a vector
`∑ xᵢ eᵢ` of the exterior face ring is, if all `xᵢ` are nonzero, up to rescaling the transpose of
the simplicial boundary operator (`TopComb.AlgebraicShifting.scaledCoordinates_mul`). On the other
hand the image of the multiplication by the first vector of the generic basis is spanned by an
initial segment in the lexicographic order, so its dimension is the number of the faces of `Δ` in
this initial segment.

## References

* A. Björner and G. Kalai, *An extended Euler–Poincaré theorem*, Acta Math. 161 (1988), 279–303.
* G. Kalai, *Algebraic shifting*, in: Computational Commutative Algebra and Combinatorics, Adv.
  Stud. Pure Math. 33 (2002), 121–163.
-/

@[expose] public section

noncomputable section

open Module Submodule TauCeti TauCeti.PreAbstractSimplicialComplex PreAbstractSimplicialComplex

namespace TopComb.AlgebraicShifting

open SetChain

/-! ### Multiplication by a vector in coordinates -/

section Coordinates

variable {V L M : Type*} [LinearOrder V] [Field L] [AddCommGroup M] [Module L M]

/-- The basis elements of the exterior algebra are the products of vectors in increasing order. -/
theorem basis_eq_prod_sort (e : Basis V L M) (S : Finset V) :
    e.ExteriorAlgebra S = ((S.sort (· ≤ ·)).map fun i => ExteriorAlgebra.ι L (e i)).prod := by
  rw [ExteriorAlgebra.basis_apply_ofCard e (n := S.card) rfl, ExteriorAlgebra.ιMulti_family,
    ExteriorAlgebra.ιMulti_apply]
  have h : Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofCard (rfl : S.card = S.card)) =
      S.orderEmbOfFin rfl := Finset.orderEmbOfFin_unique' rfl fun x =>
    (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem _ _).mp ⟨x, rfl⟩
  rw [h, ← Finset.listMap_orderEmbOfFin_finRange S rfl, List.map_map, List.ofFn_eq_map]
  rfl

theorem ι_mul_prod (x : M) (l : List M) :
    ExteriorAlgebra.ι L x * (l.map (ExteriorAlgebra.ι L)).prod =
      (-1 : L) ^ l.length • ((l.map (ExteriorAlgebra.ι L)).prod * ExteriorAlgebra.ι L x) := by
  induction l with
  | nil => simp
  | cons y l ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc,
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := L) x y), neg_mul, mul_assoc,
        ih,
      mul_smul_comm, ← mul_assoc, List.length_cons, pow_succ, mul_neg_one, neg_smul]

/-- In the coordinates of the basis `e_S` the multiplication by the vector `e_i` is the join with
the vertex `i`. -/
theorem repr_ι_mul (e : Basis V L M) (i : V) (S : Finset V) :
    e.ExteriorAlgebra.repr (ExteriorAlgebra.ι L (e i) * e.ExteriorAlgebra S) = coneFace L i S := by
  by_cases hi : i ∈ S
  · rw [← basis_singleton, basis_mul_of_not_disjoint e fun h =>
      Finset.disjoint_singleton_left.mp h hi,
      map_zero, coneFace_of_mem L hi]
  · obtain ⟨l₁, l₂, h₁, h₂, h₃⟩ := exists_sort_insert hi
    have h4 := ι_mul_prod (L := L) (e i) (l₁.map e)
    rw [List.map_map, List.length_map] at h4
    have h5 : ExteriorAlgebra.ι L (e i) * e.ExteriorAlgebra S =
        sgn L (insert i S) i • e.ExteriorAlgebra (insert i S) := by
      rw [basis_eq_prod_sort, basis_eq_prod_sort, h₁, h₂, List.map_append, List.map_append,
        List.map_cons,
        List.prod_append, List.prod_append, List.prod_cons, ← mul_assoc, ← mul_assoc, sgn, ← h₃,
        ← smul_mul_assoc]
      exact congrArg (· * _) h4
    rw [h5, map_smul, Basis.repr_self, coneFace_of_notMem L hi]

/-- The coordinates with respect to the basis `e_S` for the faces `S` of `K`, divided by the
products of the numbers `x i`, `i ∈ S`. -/
def scaledCoordinates (e : Basis V L M) (K : PreAbstractSimplicialComplex V) (x : V → L) :
    ExteriorAlgebra L M →ₗ[L] (Finset V → L) :=
  letI := Classical.decPred (· ∈ augFaces K)
  LinearMap.pi fun S => if S ∈ augFaces K then
    (∏ i ∈ S, x i)⁻¹ • (Finsupp.lapply S ∘ₗ e.ExteriorAlgebra.repr.toLinearMap) else 0

variable {e : Basis V L M} {K : PreAbstractSimplicialComplex V} {x : V → L}

theorem scaledCoordinates_apply_of_mem {S : Finset V} (hS : S ∈ augFaces K)
    (y : ExteriorAlgebra L M) :
    scaledCoordinates e K x y S = (∏ i ∈ S, x i)⁻¹ * e.ExteriorAlgebra.repr y S := by
  rw [scaledCoordinates, LinearMap.pi_apply, ite_eq_left hS]
  rfl

theorem scaledCoordinates_apply_of_notMem {S : Finset V} (hS : S ∉ augFaces K)
    (y : ExteriorAlgebra L M) :
    scaledCoordinates e K x y S = 0 := by
  rw [scaledCoordinates, LinearMap.pi_apply, ite_eq_right hS]
  rfl

theorem ker_scaledCoordinates (hx : ∀ i, x i ≠ 0) :
    LinearMap.ker (scaledCoordinates e K x) = exteriorFaceIdeal e K := by
  ext y
  rw [LinearMap.mem_ker, exteriorFaceIdeal, Basis.mem_span_image]
  constructor
  · intro h S hS hSK
    have h1 := congrFun h S
    rw [scaledCoordinates_apply_of_mem hSK, Pi.zero_apply, mul_eq_zero, inv_eq_zero] at h1
    exact Finsupp.mem_support_iff.mp hS (h1.resolve_left
      (Finset.prod_ne_zero_iff.mpr fun i _ => hx i))
  · intro h
    ext S
    by_cases hS : S ∈ augFaces K
    · rw [scaledCoordinates_apply_of_mem hS, Finsupp.notMem_support_iff.mp fun h' => h h' hS,
        mul_zero]
      rfl
    · rw [scaledCoordinates_apply_of_notMem hS]
      rfl

variable (R : Type*) [CommRing R] (K)

/-- The matrix of the boundary operator on the chains of the faces of `K` with `j` elements. -/
def boundaryMatrix (j : ℕ) : Matrix (Finset V) (Finset V) R :=
  letI := Classical.decPred (· ∈ faces (augFaces K) j)
  fun S T => if S ∈ faces (augFaces K) j then bdFace R S T else 0

variable {R K}

theorem boundaryMatrix_of_mem {j : ℕ} {S : Finset V} (hS : S ∈ faces (augFaces K) j) (T : Finset V)
    :
    boundaryMatrix K R j S T = bdFace R S T := ite_eq_left hS

theorem boundaryMatrix_of_notMem {j : ℕ} {S : Finset V} (hS : S ∉ faces (augFaces K) j)
    (T : Finset V) :
    boundaryMatrix K R j S T = 0 := ite_eq_right hS

theorem boundaryMatrix_map {R' : Type*} [CommRing R'] (φ : R →+* R') (j : ℕ) :
    (boundaryMatrix K R j).map φ = boundaryMatrix K R' j := by
  ext S T
  rw [Matrix.map_apply]
  by_cases hS : S ∈ faces (augFaces K) j
  · rw [boundaryMatrix_of_mem hS, boundaryMatrix_of_mem hS, bdFace_apply, bdFace_apply, map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs
    · rw [sgn, sgn, map_pow, map_neg, map_one]
    · exact map_zero φ
  · rw [boundaryMatrix_of_notMem hS, boundaryMatrix_of_notMem hS, map_zero]

/-- The rank of the boundary matrix is the dimension of the space of boundaries. -/
theorem rank_boundaryMatrix [Fintype V] (j : ℕ) : (boundaryMatrix K L j).rank =
    finrank L ((Finsupp.supported L L (faces (augFaces K) j)).map (bd L)) := by
  rw [Matrix.rank_eq_finrank_span_row]
  have h : span L (Set.range (boundaryMatrix K L j).row) =
      ((Finsupp.supported L L (faces (augFaces K) j)).map (bd L)).map
        (Finsupp.lcoeFun : (Finset V →₀ L) →ₗ[L] _) := by
    refine le_antisymm (span_le.mpr ?_) ?_
    · rintro _ ⟨S, rfl⟩
      by_cases hS : S ∈ faces (augFaces K) j
      · refine ⟨_, ⟨_, Finsupp.single_mem_supported L 1 hS, rfl⟩, ?_⟩
        rw [bd_single_one]
        exact funext fun T => (boundaryMatrix_of_mem hS T).symm
      · have h0 : (boundaryMatrix K L j).row S = 0 := funext fun T => boundaryMatrix_of_notMem hS T
        rw [h0]
        exact zero_mem _
    · rw [Finsupp.supported_eq_span_single, Submodule.map_span, Submodule.map_span, span_le]
      rintro _ ⟨_, ⟨_, ⟨S, hS, rfl⟩, rfl⟩, rfl⟩
      rw [bd_single_one]
      exact subset_span ⟨S, funext fun T => boundaryMatrix_of_mem hS T⟩
  rw [h]
  exact (Submodule.equivMapOfInjective _ DFunLike.coe_injective _).finrank_eq.symm

/-- **Multiplication by a vector and the boundary operator.** In the scaled coordinates the product
of the vector `∑ i, x i • e i` with `e_T` is a multiple of a column of the boundary matrix. -/
theorem scaledCoordinates_mul [Fintype V] (hx : ∀ i, x i ≠ 0) (T : Finset V) :
    scaledCoordinates e K x (ExteriorAlgebra.ι L (∑ i, x i • e i) * e.ExteriorAlgebra T) =
      (∏ i ∈ T, x i)⁻¹ • (boundaryMatrix K L (T.card + 1)).col T := by
  ext S
  rw [Pi.smul_apply, Matrix.col_apply, smul_eq_mul]
  by_cases hS : S ∈ augFaces K
  swap
  · rw [scaledCoordinates_apply_of_notMem hS, boundaryMatrix_of_notMem fun h => hS h.1, mul_zero]
  rw [scaledCoordinates_apply_of_mem hS, map_sum, Finset.sum_mul, map_sum, Finsupp.finsetSum_apply]
  have hterm : ∀ i, e.ExteriorAlgebra.repr
      (ExteriorAlgebra.ι L (x i • e i) * e.ExteriorAlgebra T) S = x i * coneFace L i T S := by
    intro i
    rw [map_smul, smul_mul_assoc, map_smul, repr_ι_mul, Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  by_cases hcard : S.card = T.card + 1
  swap
  · rw [boundaryMatrix_of_notMem fun h => hcard h.2, mul_zero, Finset.sum_eq_zero, mul_zero]
    intro i _
    by_cases hi : i ∈ T
    · rw [coneFace_of_mem L hi, Finsupp.zero_apply, mul_zero]
    · rw [coneFace_of_notMem L hi, Finsupp.smul_apply, Finsupp.single_eq_of_ne', smul_zero,
        mul_zero]
      rintro rfl
      exact hcard (Finset.card_insert_of_notMem hi)
  rw [boundaryMatrix_of_mem ⟨hS, hcard⟩, bdFace_apply, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_subset (Finset.subset_univ S)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    split_ifs with h
    · subst h
      rw [coneFace_of_notMem L (Finset.notMem_erase i S), Finset.insert_erase hi,
        Finsupp.smul_apply,
        Finsupp.single_eq_same, smul_eq_mul, mul_one, ← Finset.mul_prod_erase S x hi, mul_inv]
      field_simp [hx i]
    · by_cases hiT : i ∈ T
      · rw [coneFace_of_mem L hiT, Finsupp.zero_apply, mul_zero, mul_zero, mul_zero]
      · rw [coneFace_of_notMem L hiT, Finsupp.smul_apply, Finsupp.single_eq_of_ne', smul_zero,
          mul_zero,
          mul_zero, mul_zero]
        rintro rfl
        exact h (Finset.erase_insert hiT)
  · intro i _ hi
    by_cases hiT : i ∈ T
    · rw [coneFace_of_mem L hiT, Finsupp.zero_apply, mul_zero, mul_zero]
    · rw [coneFace_of_notMem L hiT, Finsupp.smul_apply, Finsupp.single_eq_of_ne', smul_zero,
        mul_zero,
        mul_zero]
      rintro rfl
      exact hi (Finset.mem_insert_self _ _)

end Coordinates

/-! ### Comparison of ranks -/

/-- The rank of a matrix does not change under an extension of the field. -/
theorem rank_map_eq_of_field {m n k L : Type*} [Finite m] [Fintype n] [Field k] [Field L]
    (A : Matrix m n k) (φ : k →+* L) : (A.map φ).rank = A.rank := by
  obtain ⟨a, ha, h⟩ := Rigidity.exists_forall_rank_map_le (L := L) A (RingHom.id k)
  obtain ⟨b, hb, h'⟩ := Rigidity.exists_forall_rank_map_le (L := k) A φ
  have h1 := h φ ((map_ne_zero φ).mpr ha)
  have h2 := h' (RingHom.id k) fun h0 => hb (by rw [show b = 0 from h0, map_zero])
  exact le_antisymm h2 h1

section Betti

variable {V k L M : Type*} [LinearOrder V] [Fintype V] [Field k] [Field L] [AddCommGroup M]
    [Module L M]
  {e f : Basis V L M} {K : PreAbstractSimplicialComplex V} {v : V}

theorem finrank_map_eq_of_ker_eq {E P Q : Type*} [AddCommGroup E] [Module L E] [AddCommGroup P]
    [Module L P] [AddCommGroup Q] [Module L Q] [Module.Finite L E] (U : Submodule L E)
      {g : E →ₗ[L] P}
    {h : E →ₗ[L] Q} (hgh : LinearMap.ker g = LinearMap.ker h) :
    finrank L (U.map g) = finrank L (U.map h) := by
  have h1 := finrank_map_add_finrank_inf_ker U g
  have h2 := finrank_map_add_finrank_inf_ker U h
  rw [hgh] at h1
  omega

/-- **The ranks of the boundary operators** and the faces of the exterior shifting that contain the
smallest element `v`, if all coordinates of the vector `f v` are nonzero. -/
theorem finrank_map_bd_eq_ncard (φ : k →+* L) (hv : IsBot v) (hf : ∀ i, e.repr (f v) i ≠ 0) (j : ℕ)
    :
    finrank k ((Finsupp.supported k k (faces (augFaces K) (j + 1))).map (bd k)) =
      {S | S ∈ faces (augFaces (exteriorShift e f K)) (j + 1) ∧ v ∈ S}.ncard := by
  set x : V → L := fun i => e.repr (f v) i with hx
  have hfv : f v = ∑ i, x i • e i := (e.sum_repr (f v)).symm
  have hfin : Module.Finite L (ExteriorAlgebra L M) := Module.Finite.of_basis e.ExteriorAlgebra
  have h1 := finrank_map_mkQ_span_lex (e := e) (f := f) (K := K) (d := j + 1)
    (J := {S | S.card = j + 1 ∧ v ∈ S}) (fun _ h => h.1) (by
      rintro S ⟨-, hS⟩ T hT ⟨a, haT, haS, ha⟩
      refine ⟨hT, ?_⟩
      rcases (hv a).lt_or_eq with h | rfl
      · exact (ha v h).mpr hS
      · exact haT)
  have h2 : augFaces (exteriorShift e f K) ∩ {S | S.card = j + 1 ∧ v ∈ S} =
      {S | S ∈ faces (augFaces (exteriorShift e f K)) (j + 1) ∧ v ∈ S} := by
    ext S
    exact (and_assoc (b := S.card = j + 1)).symm
  -- the span is the image of the multiplication by `f v`
  have h3 : span L (f.ExteriorAlgebra '' {S | S.card = j + 1 ∧ v ∈ S}) =
      (span L (e.ExteriorAlgebra '' {T | T.card = j})).map
        (LinearMap.mulLeft L (ExteriorAlgebra.ι L (f v))) := by
    rw [span_basis_card_eq, ← span_basis_card_eq f, Submodule.map_span]
    have hmul : ∀ {T : Finset V}, v ∉ T → ExteriorAlgebra.ι L (f v) * f.ExteriorAlgebra T =
        mulSign {v} T • f.ExteriorAlgebra (insert v T) := fun {T} hT => by
      rw [← basis_singleton, basis_mul_of_disjoint f (Finset.disjoint_singleton_left.mpr hT),
        ← Finset.insert_eq]
    refine le_antisymm (span_le.mpr ?_) (span_le.mpr ?_)
    · rintro _ ⟨S, ⟨hS, hvS⟩, rfl⟩
      have h := hmul (Finset.notMem_erase v S)
      rw [Finset.insert_erase hvS] at h
      refine (units_smul_mem_iff (mulSign {v} (S.erase v))).mp ?_
      rw [← h]
      refine subset_span ⟨_, ⟨S.erase v, ?_, rfl⟩, rfl⟩
      change (S.erase v).card = j
      rw [Finset.card_erase_of_mem hvS, hS]
      rfl
    · rintro _ ⟨_, ⟨T, hT, rfl⟩, rfl⟩
      change ExteriorAlgebra.ι L (f v) * f.ExteriorAlgebra T ∈ _
      by_cases hvT : v ∈ T
      · rw [← basis_singleton, basis_mul_of_not_disjoint f fun h =>
          Finset.disjoint_singleton_left.mp h hvT]
        exact zero_mem _
      · rw [hmul hvT]
        refine (units_smul_mem_iff _).mpr ?_
        exact subset_span ⟨_, ⟨by rw [Finset.card_insert_of_notMem hvT, hT],
          Finset.mem_insert_self _ _⟩, rfl⟩
  have h4 : ((span L (e.ExteriorAlgebra '' {T | T.card = j})).map
      (LinearMap.mulLeft L (ExteriorAlgebra.ι L (f v)))).map (scaledCoordinates e K x) =
      span L (Set.range (boundaryMatrix K L (j + 1)).col) := by
    rw [Submodule.map_span, Submodule.map_span]
    refine le_antisymm (span_le.mpr ?_) (span_le.mpr ?_)
    · rintro _ ⟨_, ⟨_, ⟨T, hT, rfl⟩, rfl⟩, rfl⟩
      rw [LinearMap.mulLeft_apply, hfv, scaledCoordinates_mul hf, show T.card = j from hT]
      exact Submodule.smul_mem _ _ (subset_span ⟨T, rfl⟩)
    · rintro _ ⟨T, rfl⟩
      by_cases hT : T.card = j
      · have h := scaledCoordinates_mul (e := e) (K := K) hf T
        rw [← hfv, hT] at h
        have h0 : (∏ i ∈ T, x i)⁻¹ ≠ 0 := inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hf i)
        rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ h0, ← h]
        exact subset_span ⟨_, ⟨_, ⟨T, hT, rfl⟩, rfl⟩, rfl⟩
      · have h0 : (boundaryMatrix K L (j + 1)).col T = 0 := by
          ext S
          change boundaryMatrix K L (j + 1) S T = 0
          by_cases hS : S ∈ faces (augFaces K) (j + 1)
          · rw [boundaryMatrix_of_mem hS, bdFace_apply]
            refine Finset.sum_eq_zero fun i hi => ite_eq_right fun h => hT ?_
            rw [← h, Finset.card_erase_of_mem hi, hS.2]
            rfl
          · exact boundaryMatrix_of_notMem hS T
        rw [h0]
        exact zero_mem _
  rw [← h2, ← h1, h3, finrank_map_eq_of_ker_eq _ ((Submodule.ker_mkQ _).trans
    (ker_scaledCoordinates hf).symm), h4, ← Matrix.rank_eq_finrank_span_cols,
      ← boundaryMatrix_map φ,
    rank_map_eq_of_field, rank_boundaryMatrix]

/-- **The Betti numbers and the exterior shifting**, for a basis `f` for which all coordinates of
the first vector `f v` are nonzero. -/
theorem finrank_redHom_eq_ncard_apexFreeFacets_exteriorShift (φ : k →+* L) (hv : IsBot v)
    (hf : ∀ i, e.repr (f v) i ≠ 0) (d : ℕ) : finrank k (RedHom k (augFaces K) d) =
      {S | S ∈ apexFreeFacets (exteriorShift e f K) v ∧ S.card = d + 1}.ncard := by
  have h1 := finrank_redHom_add_add (K := K) k d
  have h2 := ncard_apexFreeFacets_add_add (K := exteriorShift e f K) (v := v) d
  have h3 : (faces (augFaces (exteriorShift e f K)) (d + 1)).ncard =
      (faces (augFaces K) (d + 1)).ncard := ncard_augFaces_exteriorShift (d + 1)
  rw [finrank_map_bd_eq_ncard (e := e) (f := f) φ hv hf,
    finrank_map_bd_eq_ncard (e := e) (f := f) φ hv hf] at h1
  change _ + _ + {S | S ∈ faces (augFaces (exteriorShift e f K)) (d + 2) ∧ v ∈ S}.ncard = _ at h1
  omega

variable (k)

/-- **The Betti numbers can be read off from the exterior algebraic shifting** (Björner and Kalai).
Let `v` be the smallest element of `V`. The dimension of the reduced homology of `K` in degree `d`
with coefficients in the field `k` is the number of faces `S` of the exterior algebraic shifting
with `d + 1` elements for which `v ∉ S` and `S ∪ {v}` is not a face. -/
theorem finrank_redHom_eq_ncard_apexFreeFacets (hv : IsBot v) (d : ℕ) :
    finrank k (RedHom k (augFaces K) d) =
      {S | S ∈ apexFreeFacets (algebraicShift k K) v ∧ S.card = d + 1}.ncard :=
  finrank_redHom_eq_ncard_apexFreeFacets_exteriorShift
    ((algebraMap (MvPolynomial (V × V) k) (GenericField k V)).comp MvPolynomial.C) hv (fun i => by
      rw [Pi.basisFun_repr, genericBasis_apply, genericMatrix_apply]
      exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (MvPolynomial.X_ne_zero _)) d

/-- **Algebraic shifting preserves the Betti numbers** over the field `k` (Björner and Kalai). -/
theorem finrank_redHom_algebraicShift (d : ℕ) :
    finrank k (RedHom k (augFaces (algebraicShift k K)) d) =
      finrank k (RedHom k (augFaces K) d) := by
  rcases isEmpty_or_nonempty V with h | h
  · have h0 : ∀ K' : PreAbstractSimplicialComplex V, K' = ⊥ := fun K' => by
      by_contra hne
      obtain ⟨S, hS⟩ := exists_mem_of_ne_bot hne
      exact h.elim (K'.isRelLowerSet_faces hS).1.choose
    rw [h0 K, h0 (algebraicShift k ⊥)]
  · obtain ⟨v, hv⟩ : ∃ v : V, IsBot v := Finite.exists_min id
    rw [finrank_redHom_eq_ncard_apexFreeFacets (K := K) k hv,
      ((isShifted_algebraicShift k K).isNearCone hv).finrank_redHom k]

end Betti

/-- **The exterior algebraic shifting is homotopy equivalent to a wedge of spheres**, with a sphere
of dimension `dim S` for each face `S` that does not contain the smallest element `v` and for which
`S ∪ {v}` is not a face. By `finrank_redHom_eq_ncard_apexFreeFacets` the number of `d`-dimensional
spheres, `d ≥ 0`, is the reduced Betti number of `K` in degree `d`. -/
theorem nonempty_homotopyEquiv_sphereWedge_algebraicShift {V : Type*} [LinearOrder V] [Fintype V]
    (k : Type*) [Field k] {K : PreAbstractSimplicialComplex V} {v : V} (hv : IsBot v)
    (hne : algebraicShift k K ≠ ⊥) : Nonempty (ContinuousMap.HomotopyEquiv
      (Nerve.Poly (algebraicShift k K))
      (TopCat.sphereWedge fun S : apexFreeFacets (algebraicShift k K) v => S.1.card - 1)) :=
  ((isShifted_algebraicShift k K).isNearCone hv).nonempty_homotopyEquiv_sphereWedge hne

end TopComb.AlgebraicShifting
