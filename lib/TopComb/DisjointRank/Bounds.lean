module

public import TopComb.DisjointRank.Multiplicity
public import TopComb.DisjointRank.SubsetResultant

/-!
# Completions with rank bounded by the ranks of rectangles

For a partial matrix with disjointness pattern as in `TopComb.DisjointRank.SubsetResultant`, a
rectangle is a set of rows and a set of columns all of whose entries are prescribed.

* `TopComb.DisjointRank.bounded_generic_rank`: the masked matrix has rank at most
  `2 (2 r s + 1) ^ (r + s)` times the largest rank of a rectangle.
* `TopComb.DisjointRank.bounded_disjoint_completion`: a completion over a field of rational
  functions with rank at most `2 binom (r + s) r (2 r s + 1) ^ (r + s)` times the largest rank of a
  rectangle.
* `TopComb.DisjointRank.bounded_disjoint_completion_infinite`: the same completion over `F` if
  `F` is infinite.
* `TopComb.DisjointRank.rectangle_lower_of_any_completion`: every completion has at least the
  rank of every rectangle.
* `TopComb.DisjointRank.symmetrize_completion`: if `2 ≠ 0` in the field, symmetric prescribed
  entries have a symmetric completion of at most twice the rank of a given completion.
-/

@[expose] public section

namespace TopComb.DisjointRank
open scoped BigOperators
open Matrix
section Blocks
variable {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n]

/-- The zero-padded embedding of any rectangular submatrix has rank at most the latter. -/
theorem rank_pad_restrict_le (M : Matrix m n K) (P : m → Prop) (Q : n → Prop)
    [DecidablePred P] [DecidablePred Q] :
    Matrix.rank (fun x y => if P x ∧ Q y then M x y else 0 : Matrix m n K) ≤
      (M.submatrix (fun x : Subtype P => x.val) (fun y : Subtype Q => y.val)).rank := by
  classical
  let L : Matrix m (Subtype P) K := fun x i => if i.val = x then 1 else 0
  let R : Matrix (Subtype Q) n K := fun j y => if j.val = y then 1 else 0
  let B := M.submatrix (fun x : Subtype P => x.val) (fun y : Subtype Q => y.val)
  have hLX (x : m) (j : Subtype Q) :
      (L * B) x j = if P x then M x j.val else 0 := by
    rw [Matrix.mul_apply]
    by_cases hx : P x
    · rw [ite_eq_left hx, Fintype.sum_eq_single (⟨x,hx⟩ : Subtype P)]
      · simp [L,B]
      · intro i hi
        have hi' : i.val ≠ x := fun he => hi (Subtype.ext he)
        simp [L, hi']
    · rw [ite_eq_right hx]
      apply Finset.sum_eq_zero
      intro i _
      have hi' : i.val ≠ x := fun he => hx (he ▸ i.property)
      simp [L, hi']
  have hProd : (fun x y => if P x ∧ Q y then M x y else 0 : Matrix m n K) = L * B * R := by
    ext x y
    rw [Matrix.mul_apply]
    by_cases hy : Q y
    · rw [Fintype.sum_eq_single (⟨y,hy⟩ : Subtype Q)]
      · simp [R, hLX, hy]
      · intro i hi
        have hi' : i.val ≠ y := fun he => hi (Subtype.ext he)
        simp [R,hi']
    · simp only [hy, and_false, ite_false]
      symm
      apply Finset.sum_eq_zero
      intro i _
      have hi' : i.val ≠ y := fun he => hy (he ▸ i.property)
      simp [R,hi']
  rw [hProd]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

omit [Fintype m] in
lemma rank_smul_le (M : Matrix m n K) (c : K) : (c • M).rank ≤ M.rank := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc)]

end Blocks
end TopComb.DisjointRank

namespace TopComb.DisjointRank
open scoped BigOperators
open Matrix
section TypeBlocks
variable {K : Type*} [Field K] {m n A B : Type*}
variable [Fintype m] [Fintype n] [Fintype A] [Fintype B]
variable [DecidableEq A] [DecidableEq B]

/-- Scalar mask constant on each row-type/column-type block. -/
theorem rank_type_blocks_le (X : Matrix m n K) (ρ : m → A) (κ : n → B)
    (w : A → B → K) (D : ℕ)
    (hD : ∀ p q, w p q ≠ 0 →
      (X.submatrix (fun i : {i // ρ i = p} => i.val)
        (fun j : {j // κ j = q} => j.val)).rank ≤ D) :
    Matrix.rank (fun x y => w (ρ x) (κ y) * X x y : Matrix m n K) ≤
      Fintype.card A * Fintype.card B * D := by
  classical
  let block : A × B → Matrix m n K := fun z x y =>
    if ρ x = z.1 ∧ κ y = z.2 then w z.1 z.2 * X x y else 0
  have hblock (z : A × B) : (block z).rank ≤ D := by
    by_cases hw : w z.1 z.2 = 0
    · have hz : block z = 0 := by ext; simp [block,hw]
      simp [hz]
    · let W : Matrix m n K := w z.1 z.2 • X
      have hz := rank_pad_restrict_le W (fun i => ρ i = z.1) (fun j => κ j = z.2)
      have h1 : block z =
          (fun x y => if ρ x = z.1 ∧ κ y = z.2 then W x y else 0 : Matrix m n K) := by
        ext x y
        rfl
      have h2 : W.submatrix (fun i : {i // ρ i = z.1} => i.val)
              (fun j : {j // κ j = z.2} => j.val) =
          w z.1 z.2 • (X.submatrix (fun i : {i // ρ i = z.1} => i.val)
              (fun j : {j // κ j = z.2} => j.val)) := by ext; rfl
      rw [← h1, h2] at hz
      exact hz.trans ((rank_smul_le _ _).trans (hD _ _ hw))
  have hsum : (fun x y => w (ρ x) (κ y) * X x y : Matrix m n K) =
      ∑ z : A × B, block z := by
    ext x y
    rw [Matrix.sum_apply, Fintype.sum_eq_single (ρ x, κ y)]
    · simp [block]
    · intro z hz
      have h' : ¬(ρ x = z.1 ∧ κ y = z.2) := by
        intro hh
        exact hz (Prod.ext hh.1.symm hh.2.symm)
      simp [block,h']
  rw [hsum]
  calc
    _ ≤ ∑ z : A × B, (block z).rank := rank_sum_le _ _
    _ ≤ ∑ _z : A × B, D := Finset.sum_le_sum (fun z _ => hblock z)
    _ = _ := by simp

end TypeBlocks

section RectangleBound
variable {F L m n : Type*} [Field F] [Fintype m] [Fintype n]
variable {r s : ℕ}

/-- Upper bound on the ranks of all fully specified rectangles. Repetitions of row/column
indices are harmless; this is equivalent to checking all row and column subsets. -/
def RectangleBound (X : Matrix m n F) (a : m → Fin r → L) (b : n → Fin s → L)
    (D : ℕ) : Prop :=
  ∀ (p q : ℕ) (f : Fin p → m) (g : Fin q → n),
    (∀ i j k l, a (f i) k ≠ b (g j) l) → (X.submatrix f g).rank ≤ D

omit [Fintype m] [Fintype n] in
/-- A bound for the ranks of rectangles holds after a field homomorphism. -/
theorem rectangleBound_of_extension {E : Type*} [Field E] (f : F →+* E)
    (X : Matrix m n F) (a : m → Fin r → L) (b : n → Fin s → L) (D : ℕ)
    (h : RectangleBound X a b D) :
    RectangleBound (X.map f) a b D := by
  intro p q i j hij
  rw [Matrix.submatrix_map, rank_map]
  exact h p q i j hij

omit [Fintype m] [Fintype n] in
/-- A bound for the ranks of rectangles holds for rectangles indexed by arbitrary finite types. -/
lemma rectangleBound_arbitrary_index (X : Matrix m n F) (a : m → Fin r → L)
    (b : n → Fin s → L) (D : ℕ) (h : RectangleBound X a b D)
    {I J : Type*} [Fintype I] [Fintype J] (f : I → m) (g : J → n)
    (hfg : ∀ i j k l, a (f i) k ≠ b (g j) l) :
    (X.submatrix f g).rank ≤ D := by
  classical
  let ei := (Fintype.equivFin I).symm
  let ej := (Fintype.equivFin J).symm
  have hr := Matrix.rank_submatrix (X.submatrix f g) ei ej
  rw [← hr]
  exact h _ _ (f ∘ ei) (g ∘ ej) (fun i j k l => hfg _ _ _ _)

/-- At any finite-grid specialization, the masked matrix has rank at most
(the number of row and column types) times the maximum specified rectangle rank. -/
theorem specialized_mask_rank_le (X : Matrix m n F) (a : m → Fin r → L)
    (b : n → Fin s → L) (D : ℕ) (h : RectangleBound X a b D)
    (S : Finset F) (c : L → S) :
    Matrix.rank (fun x y => X x y * ∏ i, ∏ j, ((c (a x i) : F) - (c (b y j) : F)) :
      Matrix m n F) ≤ S.card ^ (r+s) * D := by
  classical
  let ρ : m → (Fin r → S) := fun x i => c (a x i)
  let κ : n → (Fin s → S) := fun y j => c (b y j)
  let w : (Fin r → S) → (Fin s → S) → F :=
    fun p q => ∏ i, ∏ j, ((p i : F) - (q j : F))
  have hD (p : Fin r → S) (q : Fin s → S) (hw : w p q ≠ 0) :
      (X.submatrix (fun i : {i // ρ i = p} => i.val)
        (fun j : {j // κ j = q} => j.val)).rank ≤ D := by
    apply rectangleBound_arbitrary_index X a b D h
    intro i j k l hkl
    apply hw
    have hi : c (a i.val k) = p k := congrFun i.property k
    have hj : c (b j.val l) = q l := congrFun j.property l
    have he : p k = q l := hi.symm.trans ((congrArg c hkl).trans hj)
    unfold w
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    apply Finset.prod_eq_zero (Finset.mem_univ l)
    simp [he]
  have hh := rank_type_blocks_le X ρ κ w D hD
  have he : (fun x y => X x y * ∏ i, ∏ j, ((c (a x i) : F) - (c (b y j) : F)) : Matrix m n F) =
      (fun x y => w (ρ x) (κ y) * X x y : Matrix m n F) := by
    ext x y
    exact mul_comm _ _
  rw [he]
  simpa [Fintype.card_fun, pow_add] using hh

end RectangleBound
end TopComb.DisjointRank

namespace TopComb.DisjointRank
open scoped BigOperators
open Matrix
section FinalComparison
variable {F m n : Type*} [Field F] [Fintype m] [Fintype n] {r s N : ℕ}

/-- The polynomial matrix before passage to the generic rational field. -/
noncomputable def polynomialMasked (X : Matrix m n F)
    (a : m → Fin r → Fin N) (b : n → Fin s → Fin N) :
    Matrix m n (MvPolynomial (Fin N) F) :=
  fun x y => MvPolynomial.C (X x y) *
    ∏ i, ∏ j, (MvPolynomial.X (a x i) - MvPolynomial.X (b y j))

omit [Fintype m] [Fintype n] in
/-- The entries of the polynomial masked matrix have total degree at most `r s`. -/
lemma polynomialMasked_degree (X : Matrix m n F)
    (a : m → Fin r → Fin N) (b : n → Fin s → Fin N) (x : m) (y : n) :
    (polynomialMasked X a b x y).totalDegree ≤ r*s := by
  classical
  unfold polynomialMasked
  calc
    _ ≤ (MvPolynomial.C (X x y)).totalDegree + (∏ i, ∏ j,
      (MvPolynomial.X (a x i) - MvPolynomial.X (b y j)) : MvPolynomial (Fin N) F).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + ∑ i, ∑ j, (1:ℕ) := by
      rw [MvPolynomial.totalDegree_C, zero_add, zero_add]
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      apply Finset.sum_le_sum
      intro i _
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      apply Finset.sum_le_sum
      intro j _
      exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)
    _ = _ := by simp

omit [Fintype m] [Fintype n] in
lemma polynomialMasked_generic (X : Matrix m n F)
    (a : m → Fin r → Fin N) (b : n → Fin s → Fin N) :
    (polynomialMasked X a b).map (algebraMap (MvPolynomial (Fin N) F) (GenericField F (Fin N))) =
      masked X (genericVar F (Fin N)) a b := by
  ext x y
  simp [polynomialMasked, masked, genericVar, map_prod, map_sub,
    IsScalarTower.algebraMap_apply F (MvPolynomial (Fin N) F) (GenericField F (Fin N)),
    MvPolynomial.algebraMap_eq]

omit [Fintype m] in
lemma polynomialMasked_rank (X : Matrix m n F)
    (a : m → Fin r → Fin N) (b : n → Fin s → Fin N) :
    Multiplicity.genericRank (polynomialMasked X a b) =
      (masked X (genericVar F (Fin N)) a b).rank := by
  unfold Multiplicity.genericRank
  rw [polynomialMasked_generic]

omit [Fintype m] [Fintype n] in
lemma polynomialMasked_eval (X : Matrix m n F)
    (a : m → Fin r → Fin N) (b : n → Fin s → Fin N) (c : Fin N → F) :
    (polynomialMasked X a b).map (MvPolynomial.eval c) =
      (fun x y => X x y * ∏ i, ∏ j, (c (a x i) - c (b y j)) : Matrix m n F) := by
  ext x y
  simp [polynomialMasked, map_prod, map_sub]

/-- Bound the generic masked rank by a constant times all specified rectangle ranks,
whenever the coefficient field contains a grid of size 2rs+1. -/
theorem bounded_generic_rank_with_grid (X : Matrix m n F)
    (a : m → Fin r → Fin N) (b : n → Fin s → Fin N) (D : ℕ)
    (h : RectangleBound X a b D) (S : Finset F) (hS : S.card = 2*r*s+1) :
    (masked X (genericVar F (Fin N)) a b).rank ≤ 2 * (2*r*s+1)^(r+s) * D := by
  classical
  have hsize : 2*(r*s) < S.card := by rw [hS, ← Nat.mul_assoc]; omega
  obtain ⟨c,hc⟩ := Multiplicity.exists_grid_half_rank (polynomialMasked X a b)
    (r*s) (polynomialMasked_degree X a b) S hsize
  rw [polynomialMasked_rank, polynomialMasked_eval] at hc
  have hz := specialized_mask_rank_le X a b D h S c
  calc
    _ ≤ 2 * Matrix.rank (fun x y => X x y * ∏ i, ∏ j,
      ((c (a x i) : F) - (c (b y j) : F)) : Matrix m n F) := hc
    _ ≤ 2 * (S.card ^ (r+s) * D) := Nat.mul_le_mul_left _ hz
    _ = _ := by rw [hS]; ring

lemma genericVar_injective (F L : Type*) [Field F] :
    Function.Injective (genericVar F L) :=
  (IsFractionRing.injective (MvPolynomial L F) (GenericField F L)).comp MvPolynomial.X_injective

/-- No finite-field size assumption: pass to an extension with enough distinct scalars
and use field-extension invariance of the generic rank. -/
theorem bounded_generic_rank_fin (X : Matrix m n F)
    (a : m → Fin r → Fin N) (b : n → Fin s → Fin N) (D : ℕ)
    (h : RectangleBound X a b D) :
    (masked X (genericVar F (Fin N)) a b).rank ≤ 2 * (2*r*s+1)^(r+s) * D := by
  classical
  let E := GenericField F ℕ
  let S : Finset E := Finset.univ.image (fun i : Fin (2*r*s+1) => genericVar F ℕ i.val)
  have hi : Function.Injective (fun i : Fin (2*r*s+1) => genericVar F ℕ i.val) :=
    (genericVar_injective F ℕ).comp Fin.val_injective
  have hs : S.card = 2*r*s+1 := by
    unfold S
    rw [Finset.card_image_of_injective _ hi]
    simp
  have hh := bounded_generic_rank_with_grid (X.map (algebraMap F E)) a b D
    (rectangleBound_of_extension (algebraMap F E) X a b D h) S hs
  rwa [generic_mask_rank_map] at hh

end FinalComparison

section RenameLabels
variable {F L L' : Type*} [Field F]

/-- Change the variables in the generic rational function field by a label equivalence. -/
noncomputable def genericRename (e : L ≃ L') :
    GenericField F L →+* GenericField F L' :=
  IsFractionRing.lift
    (g := (algebraMap (MvPolynomial L' F) (GenericField F L')).comp
      (MvPolynomial.renameEquiv F e).toRingHom)
    ((IsFractionRing.injective (MvPolynomial L' F) (GenericField F L')).comp
      (MvPolynomial.renameEquiv F e).injective)

lemma genericRename_var (e : L ≃ L') (l : L) :
    genericRename (F:=F) e (genericVar F L l) = genericVar F L' (e l) := by
  unfold genericRename genericVar
  rw [IsFractionRing.lift_algebraMap]
  simp [MvPolynomial.renameEquiv_apply]

lemma genericRename_base (e : L ≃ L') (c : F) :
    genericRename e (algebraMap F (GenericField F L) c) =
      algebraMap F (GenericField F L') c := by
  rw [IsScalarTower.algebraMap_apply F (MvPolynomial L F) (GenericField F L),
    IsScalarTower.algebraMap_apply F (MvPolynomial L' F) (GenericField F L'),
    MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
  unfold genericRename
  rw [IsFractionRing.lift_algebraMap]
  simp [MvPolynomial.renameEquiv_apply]

variable {m n : Type*} [Fintype m] [Fintype n] {r s : ℕ}

/-- The rank of the generic masked matrix does not change under a renaming of the labels. -/
theorem generic_mask_rank_rename (X : Matrix m n F) (e : L ≃ L')
    (a : m → Fin r → L) (b : n → Fin s → L) :
    (masked X (genericVar F L') (fun x i => e (a x i)) (fun y j => e (b y j))).rank =
      (masked X (genericVar F L) a b).rank := by
  have h : (masked X (genericVar F L) a b).map (genericRename e) =
      masked X (genericVar F L') (fun x i => e (a x i)) (fun y j => e (b y j)) := by
    ext x y
    simp [masked, map_prod, map_sub, genericRename_var, genericRename_base]
  rw [← h, rank_map]

omit [Fintype m] [Fintype n] in
lemma rectangleBound_rename (X : Matrix m n F) (e : L ≃ L')
    (a : m → Fin r → L) (b : n → Fin s → L) (D : ℕ) (h : RectangleBound X a b D) :
    RectangleBound X (fun x i => e (a x i)) (fun y j => e (b y j)) D := by
  intro p q f g hfg
  exact h p q f g (fun i j k l hij => hfg i j k l (congrArg e hij))

/-- The constant masked-rank comparison for any finite label set. -/
theorem bounded_generic_rank [Fintype L] (X : Matrix m n F)
    (a : m → Fin r → L) (b : n → Fin s → L) (D : ℕ)
    (h : RectangleBound X a b D) :
    (masked X (genericVar F L) a b).rank ≤ 2 * (2*r*s+1)^(r+s) * D := by
  classical
  let e := Fintype.equivFin L
  rw [← generic_mask_rank_rename X e a b]
  exact bounded_generic_rank_fin X _ _ D (rectangleBound_rename X e a b D h)

/-- Main constant-rank completion theorem: a completion exists in a rational extension
of the field, with rank at most 2 choose(r+s,r)(2rs+1)^(r+s) times the rectangle bound. -/
theorem bounded_disjoint_completion [Fintype L] (X : Matrix m n F)
    (a : m → Fin r → L) (b : n → Fin s → L) (ha : ∀ x, Function.Injective (a x))
    (D : ℕ) (h : RectangleBound X a b D) :
    ∃ Z : Matrix m n (GenericField F L),
      (∀ x y, (∀ i j, a x i ≠ b y j) → Z x y = algebraMap F (GenericField F L) (X x y)) ∧
      Z.rank ≤ 2 * (r+s).choose r * (2*r*s+1)^(r+s) * D := by
  obtain ⟨Z, hZ, hrZ⟩ := subset_resultant_completion_generic F L X a b ha
  refine ⟨Z, hZ, hrZ.trans ?_⟩
  calc
    _ ≤ (r+s).choose r * (2*(2*r*s+1)^(r+s)*D) :=
      Nat.mul_le_mul_left _ (bounded_generic_rank X a b D h)
    _ = _ := by ring

omit [Fintype m] in
/-- Rectangle ranks are unavoidable lower bounds, even for completions over arbitrary
extensions of the base field. -/
theorem rectangle_lower_of_any_completion {E : Type*} [Field E] (f : F →+* E)
    (X : Matrix m n F) (Z : Matrix m n E)
    (a : m → Fin r → L) (b : n → Fin s → L)
    (hZ : ∀ x y, (∀ i j, a x i ≠ b y j) → Z x y = f (X x y)) :
    RectangleBound X a b Z.rank := by
  intro p q i j hij
  have he : (X.submatrix i j).map f = Z.submatrix i j := by
    ext x y
    exact (hZ (i x) (j y) (hij x y)).symm
  rw [← rank_map f (X.submatrix i j), he]
  exact Matrix.rank_submatrix_le _ _ _

end RenameLabels
end TopComb.DisjointRank

namespace TopComb.DisjointRank
open scoped BigOperators
open Matrix
section InfiniteSpecialization
variable {F m n : Type*} [Field F] [Fintype m] [Fintype n] {N : ℕ}

/-- A nonzero multivariate polynomial over an infinite field has a nonzero evaluation.
Here this follows directly from the proved grid-rank lemma for a 1x1 matrix. -/
lemma exists_nonzero_eval [Infinite F] (P : MvPolynomial (Fin N) F) (hP : P ≠ 0) :
    ∃ c : Fin N → F, MvPolynomial.eval c P ≠ 0 := by
  classical
  obtain ⟨S,hS⟩ := Finset.exists_card_eq (α:=F) (2*P.totalDegree+1)
  let M : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin N) F) := fun _ _ => P
  have hR : Multiplicity.genericRank M = 1 := by
    have h : (M.map (algebraMap (MvPolynomial (Fin N) F) (GenericField F (Fin N)))).det ≠ 0 := by
      rw [Matrix.det_fin_one]
      exact fun he => hP (IsFractionRing.injective _ _ (he.trans (map_zero _).symm))
    exact (Matrix.rank_of_det_ne_zero h).trans (Fintype.card_fin 1)
  obtain ⟨c,hc⟩ := Multiplicity.exists_grid_half_rank M P.totalDegree (fun _ _ => le_rfl)
    S (by omega)
  refine ⟨fun i => (c i : F), ?_⟩
  intro he
  have hz : M.map (MvPolynomial.eval (fun i => (c i : F))) = 0 := by ext; exact he
  rw [hR,hz,Matrix.rank_zero] at hc
  omega

/-- A rational-function completion can be specialized to an infinite base field,
without increasing its rank. -/
theorem specialize_rational_completion [Infinite F] (X : Matrix m n F)
    (Z : Matrix m n (GenericField F (Fin N))) (obs : m → n → Prop)
    (hZ : ∀ x y, obs x y → Z x y = algebraMap F (GenericField F (Fin N)) (X x y)) :
    ∃ Y : Matrix m n F, (∀ x y, obs x y → Y x y = X x y) ∧ Y.rank ≤ Z.rank := by
  classical
  let R := MvPolynomial (Fin N) F
  let K := GenericField F (Fin N)
  let φ : R →+* K := algebraMap R K
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  have hquot : ∀ i : m × n, ∃ p q : R, q ∈ nonZeroDivisors R ∧ φ p / φ q = Z i.1 i.2 :=
    fun i => IsFractionRing.div_surjective R (Z i.1 i.2)
  choose p q hq hquot using hquot
  let P : R := ∏ i, q i
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => nonZeroDivisors.ne_zero (hq i))
  let A : Matrix m n R := fun x y => p (x,y) * ∏ i ∈ Finset.univ.erase (x,y), q i
  have hqa (i : m × n) : φ (q i) ≠ 0 :=
    fun he => nonZeroDivisors.ne_zero (hq i) (hφ (he.trans (map_zero _).symm))
  have hA : A.map φ = φ P • Z := by
    ext x y
    change φ (A x y) = φ P * Z x y
    have hpq := (div_eq_iff (hqa (x,y))).mp (hquot (x,y))
    have hPq : P = q (x,y) * ∏ i ∈ Finset.univ.erase (x,y), q i :=
      (Finset.mul_prod_erase Finset.univ q (Finset.mem_univ (x,y))).symm
    rw [show A x y = p (x,y) * ∏ i ∈ Finset.univ.erase (x,y), q i from rfl,
      map_mul, hpq, hPq, map_mul]
    ring
  have hR : Multiplicity.genericRank A = Z.rank := by
    change (A.map φ).rank = Z.rank
    rw [hA, Matrix.rank_smul_of_mem_nonZeroDivisors _]
    exact mem_nonZeroDivisors_of_ne_zero
      (fun he => hP (hφ (he.trans (map_zero _).symm)))
  obtain ⟨c,hc⟩ := exists_nonzero_eval P hP
  let Y : Matrix m n F := (MvPolynomial.eval c P)⁻¹ • A.map (MvPolynomial.eval c)
  refine ⟨Y, ?_, ?_⟩
  · intro x y hxy
    have hh := congrFun (congrFun hA x) y
    change φ (A x y) = φ P * Z x y at hh
    rw [hZ x y hxy] at hh
    have hbase : algebraMap F K (X x y) = φ (MvPolynomial.C (X x y)) := rfl
    rw [hbase, ← map_mul] at hh
    have he : A x y = P * MvPolynomial.C (X x y) := hφ hh
    change (MvPolynomial.eval c P)⁻¹ * MvPolynomial.eval c (A x y) = X x y
    rw [he, map_mul, MvPolynomial.eval_C, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  · exact (rank_smul_le _ _).trans ((Multiplicity.eval_rank_le_generic A c).trans hR.le)

/-- Over an infinite base field the same explicit constant-factor completion theorem
holds over that field, by specialization of the rational construction. -/
theorem bounded_disjoint_completion_infinite [Infinite F] {L : Type*} [Fintype L]
    {r s : ℕ} (X : Matrix m n F) (a : m → Fin r → L) (b : n → Fin s → L)
    (ha : ∀ x, Function.Injective (a x)) (D : ℕ) (h : RectangleBound X a b D) :
    ∃ Y : Matrix m n F,
      (∀ x y, (∀ i j, a x i ≠ b y j) → Y x y = X x y) ∧
      Y.rank ≤ 2 * (r+s).choose r * (2*r*s+1)^(r+s) * D := by
  classical
  let e := Fintype.equivFin L
  have h' := rectangleBound_rename X e a b D h
  obtain ⟨Z,hZ,hrZ⟩ := bounded_disjoint_completion X
      (fun x i => e (a x i)) (fun y j => e (b y j))
      (fun x => e.injective.comp (ha x)) D h'
  obtain ⟨Y,hY,hrY⟩ := specialize_rational_completion X Z
    (fun x y => ∀ i j, a x i ≠ b y j)
    (fun x y hxy => hZ x y (fun i j he => hxy i j (e.injective he)))
  exact ⟨Y,hY,hrY.trans hrZ⟩

end InfiniteSpecialization
end TopComb.DisjointRank

namespace TopComb.DisjointRank
open Matrix
section Symmetrization
variable {K m : Type*} [Field K] [Fintype m]

/-- Symmetric prescribed entries admit symmetrization with at most twice the rank
when two is invertible. -/
theorem symmetrize_completion (X Z : Matrix m m K) (obs : m → m → Prop)
    (hX : ∀ x y, X x y = X y x) (hobs : ∀ x y, obs x y → obs y x)
    (hZ : ∀ x y, obs x y → Z x y = X x y) (h2 : (2:K) ≠ 0) :
    ∃ Y : Matrix m m K, Y.transpose = Y ∧
      (∀ x y, obs x y → Y x y = X x y) ∧ Y.rank ≤ 2 * Z.rank := by
  let Y : Matrix m m K := (2:K)⁻¹ • (Z + Z.transpose)
  refine ⟨Y, ?_, ?_, ?_⟩
  · ext x y
    change (2:K)⁻¹ * (Z y x + Z x y) = (2:K)⁻¹ * (Z x y + Z y x)
    rw [add_comm (Z y x)]
  · intro x y h
    change (2:K)⁻¹ * (Z x y + Z y x) = X x y
    rw [hZ x y h, hZ y x (hobs x y h), ← hX x y, ← two_mul, ← mul_assoc,
      inv_mul_cancel₀ h2, one_mul]
  · calc
      _ ≤ (Z + Z.transpose).rank := rank_smul_le _ _
      _ ≤ Z.rank + Z.transpose.rank := rank_add_le _ _
      _ = _ := by rw [Matrix.rank_transpose,two_mul]

end Symmetrization
end TopComb.DisjointRank
