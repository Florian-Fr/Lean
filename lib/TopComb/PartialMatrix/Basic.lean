module

public import TopComb.DisjointRank.Bounds

/-!
# Partial matrices with labels

A `LabeledPartialMatrix F L ι m n` is a partial matrix over a field `F`, with rows `m` and
columns `n`. The labels `L` are divided into classes by a map `cls : L → ι`. Every row `x` and
every column `y` carries a finite set of labels, with exactly `r i` and `s i` labels in the class
`i`, and the entry in the position `(x, y)` is prescribed if and only if the two sets are disjoint.

This file defines completions over extension fields, the smallest rank `minRank` of a completion
over any extension field, the smallest rank `minRankOver E` of a completion over a given field, the
largest rank `maxRectangleRank` of a completely prescribed rectangle, and the matrix `mask t` of
the products of the prescribed entries with the differences `t a - t b` of the labels in equal
classes. It proves that `minRank`, whose definition refers to extension fields in the universe of
`F`, is a lower bound for the rank of a completion over an extension field in any universe.
-/

@[expose] public section

open scoped BigOperators
open Matrix TopComb.DisjointRank

namespace TopComb.PartialMatrix
universe u v

/-- A partial matrix whose prescribed positions are given by disjointness of label sets. -/
structure LabeledPartialMatrix (F : Type u) (L ι m n : Type*) [DecidableEq ι] where
  /-- The class of a label. -/
  cls : L → ι
  /-- The number of labels of a row in each class. -/
  r : ι → ℕ
  /-- The number of labels of a column in each class. -/
  s : ι → ℕ
  /-- The set of labels of a row. -/
  rowLabels : m → Finset L
  /-- The set of labels of a column. -/
  colLabels : n → Finset L
  card_row : ∀ x i, {a ∈ rowLabels x | cls a = i}.card = r i
  card_col : ∀ y i, {b ∈ colLabels y | cls b = i}.card = s i
  /-- The prescribed entries: one for every pair with disjoint sets of labels. -/
  entry : ∀ x y, Disjoint (rowLabels x) (colLabels y) → F

namespace LabeledPartialMatrix
variable {F : Type u} {L ι m n : Type*} [DecidableEq ι]
variable (X : LabeledPartialMatrix F L ι m n)

/-- The entry in the position `(x, y)` is prescribed. -/
def Prescribed (x : m) (y : n) : Prop := Disjoint (X.rowLabels x) (X.colLabels y)

/-- The labels of the row `x` in the class `i`. -/
def rowClass (x : m) (i : ι) : Finset L := {a ∈ X.rowLabels x | X.cls a = i}

/-- The labels of the column `y` in the class `i`. -/
def colClass (y : n) (i : ι) : Finset L := {b ∈ X.colLabels y | X.cls b = i}

/-- The factor `q`, the product of the binomial coefficients of `r i + s i` over `r i`. -/
def factor [Fintype ι] : ℕ := ∏ i, (X.r i + X.s i).choose (X.r i)

/-- The number `e`, the sum of the products `r i * s i`. -/
def degree [Fintype ι] : ℕ := ∑ i, X.r i * X.s i

section Completion
variable [Field F]

/-- A completion over an extension field `E` is a matrix over `E` that agrees with the partial
matrix in all prescribed positions. -/
def IsCompletion {E : Type*} [Field E] [Algebra F E] (Z : Matrix m n E) : Prop :=
  ∀ x y (h : X.Prescribed x y), Z x y = algebraMap F E (X.entry x y h)

/-- The smallest rank of a completion over any extension field of `F`. -/
noncomputable def minRank [Fintype n] : ℕ :=
  sInf {k | ∃ (E : Type u) (_ : Field E) (_ : Algebra F E) (Z : Matrix m n E),
    X.IsCompletion Z ∧ Z.rank = k}

/-- The smallest rank of a completion over the extension field `E` of `F`. -/
noncomputable def minRankOver (E : Type*) [Field E] [Algebra F E] [Fintype n] : ℕ :=
  sInf {k | ∃ Z : Matrix m n E, X.IsCompletion Z ∧ Z.rank = k}

/-- A rectangle: a set of rows and a set of columns such that all entries in these rows and
columns are prescribed. -/
def IsRectangle (R : Finset m) (C : Finset n) : Prop :=
  ∀ x ∈ R, ∀ y ∈ C, X.Prescribed x y

/-- The matrix of the prescribed entries of a rectangle. -/
def rectangle {R : Finset m} {C : Finset n} (h : X.IsRectangle R C) : Matrix R C F :=
  fun x y => X.entry x y (h x x.2 y y.2)

/-- The largest rank `D(X)` of a rectangle. -/
noncomputable def maxRectangleRank : ℕ :=
  sSup {k | ∃ (R : Finset m) (C : Finset n) (h : X.IsRectangle R C), (X.rectangle h).rank = k}

open Classical in
/-- The matrix over `F` in which the entries that are not prescribed are zero. -/
noncomputable def zeroFill : Matrix m n F :=
  fun x y => if h : X.Prescribed x y then X.entry x y h else 0

open Classical in
/-- The products of the prescribed entries and of all differences `t a - t b` with a label `a` of
the row and a label `b` of the column in the same class. All other entries are zero. -/
noncomputable def mask [Fintype ι] {K : Type*} [Field K] [Algebra F K] (t : L → K) :
    Matrix m n K :=
  fun x y => if h : X.Prescribed x y then
    algebraMap F K (X.entry x y h) *
      ∏ i, ∏ a ∈ X.rowClass x i, ∏ b ∈ X.colClass y i, (t a - t b) else 0

/-- The matrix `Y`: the products as in `mask` for independent variables, over the field of rational
functions in the labels. -/
noncomputable def generic [Fintype ι] : Matrix m n (FractionRing (MvPolynomial L F)) :=
  X.mask fun a => algebraMap (MvPolynomial L F) _ (MvPolynomial.X a)

lemma zeroFill_of_prescribed {x : m} {y : n} (h : X.Prescribed x y) :
    X.zeroFill x y = X.entry x y h := dite_eq_left h

lemma zeroFill_isCompletion (E : Type*) [Field E] [Algebra F E] :
    X.IsCompletion (X.zeroFill.map (algebraMap F E)) := fun x y h => by
  rw [Matrix.map_apply, X.zeroFill_of_prescribed h]

/-- The smallest rank over a given field is attained. -/
theorem exists_minRankOver [Fintype n] (E : Type*) [Field E] [Algebra F E] :
    ∃ Z : Matrix m n E, X.IsCompletion Z ∧ Z.rank = X.minRankOver E :=
  Nat.sInf_mem (s := {k | ∃ Z : Matrix m n E, X.IsCompletion Z ∧ Z.rank = k})
    ⟨_, _, X.zeroFill_isCompletion E, rfl⟩

lemma minRankOver_le [Fintype n] {E : Type*} [Field E] [Algebra F E] {Z : Matrix m n E}
    (hZ : X.IsCompletion Z) : X.minRankOver E ≤ Z.rank :=
  Nat.sInf_le ⟨Z, hZ, rfl⟩

/-- The smallest rank over all extension fields is attained. -/
theorem exists_minRank [Fintype n] :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra F E) (Z : Matrix m n E),
      X.IsCompletion Z ∧ Z.rank = X.minRank :=
  Nat.sInf_mem (s := {k | ∃ (E : Type u) (_ : Field E) (_ : Algebra F E) (Z : Matrix m n E),
    X.IsCompletion Z ∧ Z.rank = k}) ⟨_, F, _, _, _, X.zeroFill_isCompletion F, rfl⟩

/-- A completion over an extension field in any universe has the same rank as a completion over an
extension field in the universe of `F`. -/
theorem exists_completion_same_universe [Fintype m] [Fintype n] {E : Type v} [Field E]
    [Algebra F E] {Z : Matrix m n E} (hZ : X.IsCompletion Z) :
    ∃ (E' : Type u) (_ : Field E') (_ : Algebra F E') (Z' : Matrix m n E'),
      X.IsCompletion Z' ∧ Z'.rank = Z.rank := by
  classical
  let em := Fintype.equivFin m
  let en := Fintype.equivFin n
  let φ : MvPolynomial (Fin (Fintype.card m) × Fin (Fintype.card n)) F →ₐ[F] E :=
    MvPolynomial.aeval fun p => Z (em.symm p.1) (en.symm p.2)
  let P := RingHom.ker φ.toRingHom
  have : P.IsPrime := RingHom.ker_isPrime _
  let g : FractionRing (_ ⧸ P) →+* E :=
    IsFractionRing.lift (g := RingHom.kerLift φ.toRingHom) (RingHom.kerLift_injective _)
  let Z' : Matrix m n (FractionRing (_ ⧸ P)) := fun x y =>
    algebraMap (_ ⧸ P) _ (Ideal.Quotient.mk P (MvPolynomial.X (em x, en y)))
  have hg (p) : g (algebraMap (_ ⧸ P) _ (Ideal.Quotient.mk P p)) = φ p := by
    simp only [g]
    rw [IsFractionRing.lift_algebraMap]
    rfl
  have hmap : Z'.map g = Z := by
    ext x y
    rw [Matrix.map_apply, hg]
    simp [φ]
  refine ⟨FractionRing (_ ⧸ P), inferInstance, inferInstance, Z', ?_, ?_⟩
  · intro x y h
    apply g.injective
    have h1 : g (Z' x y) = Z x y := congrFun (congrFun hmap x) y
    have h2 : algebraMap F (FractionRing (_ ⧸ P)) (X.entry x y h) =
        algebraMap (_ ⧸ P) _ (Ideal.Quotient.mk P (MvPolynomial.C (X.entry x y h))) := rfl
    rw [h1, hZ x y h, h2, hg]
    simp [φ]
  · rw [← hmap, rank_map]

/-- The number `minRank` is a lower bound for the rank of every completion over every extension
field, without restriction on the universe. -/
theorem minRank_le_rank [Fintype m] [Fintype n] {E : Type v} [Field E] [Algebra F E]
    {Z : Matrix m n E} (hZ : X.IsCompletion Z) : X.minRank ≤ Z.rank := by
  obtain ⟨E', i₁, i₂, Z', h, hr⟩ := X.exists_completion_same_universe hZ
  exact Nat.sInf_le ⟨E', i₁, i₂, Z', h, hr⟩

theorem minRank_le_minRankOver [Fintype m] [Fintype n] (E : Type v) [Field E] [Algebra F E] :
    X.minRank ≤ X.minRankOver E := by
  obtain ⟨Z, hZ, hr⟩ := X.exists_minRankOver E
  exact hr ▸ X.minRank_le_rank hZ

end Completion

section Rectangle
variable [Field F] [Fintype m] [Fintype n]

omit [Fintype n] in
lemma bddAbove_rectangle : BddAbove {k | ∃ (R : Finset m) (C : Finset n)
    (h : X.IsRectangle R C), (X.rectangle h).rank = k} := by
  refine ⟨Fintype.card m, ?_⟩
  rintro k ⟨R, C, h, rfl⟩
  exact (Matrix.rank_le_card_height _).trans (Fintype.card_subtype_le _)

omit [Fintype n] in
lemma rectangle_rank_le {R : Finset m} {C : Finset n} (h : X.IsRectangle R C) :
    (X.rectangle h).rank ≤ X.maxRectangleRank :=
  le_csSup X.bddAbove_rectangle ⟨R, C, h, rfl⟩

omit [Fintype m] [Fintype n] in
lemma maxRectangleRank_le {k : ℕ}
    (h : ∀ (R : Finset m) (C : Finset n) (h : X.IsRectangle R C), (X.rectangle h).rank ≤ k) :
    X.maxRectangleRank ≤ k := by
  refine csSup_le ⟨_, ∅, ∅, by simp [IsRectangle], rfl⟩ ?_
  rintro _ ⟨R, C, hR, rfl⟩
  exact h R C hR

omit [Fintype m] [Fintype n] in
/-- If no entry is prescribed, then `D(X) = 0`. -/
theorem maxRectangleRank_eq_zero (h : ∀ x y, ¬X.Prescribed x y) : X.maxRectangleRank = 0 := by
  refine Nat.le_zero.mp (X.maxRectangleRank_le fun R C hR => ?_)
  have : X.rectangle hR = 0 := by
    ext x y
    exact (h _ _ (hR x x.2 y y.2)).elim
  rw [this, Matrix.rank_zero]

omit [Fintype n] in
/-- Families of rows and columns with prescribed entries, possibly with repetitions, do not give
matrices of larger rank. -/
lemma submatrix_rank_le {I J : Type*} [Fintype I] [Fintype J] (f : I → m) (g : J → n)
    (h : ∀ i j, X.Prescribed (f i) (g j)) :
    (X.zeroFill.submatrix f g).rank ≤ X.maxRectangleRank := by
  classical
  have hR : X.IsRectangle (Finset.univ.image f) (Finset.univ.image g) := by
    intro x hx y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact h i j
  have he : X.zeroFill.submatrix f g = (X.rectangle hR).submatrix
      (fun i => ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
      (fun j => ⟨g j, Finset.mem_image_of_mem g (Finset.mem_univ j)⟩) := by
    ext i j
    exact X.zeroFill_of_prescribed (h i j)
  rw [he]
  exact (Matrix.rank_submatrix_le _ _ _).trans (X.rectangle_rank_le hR)

omit [Fintype m] in
/-- The rank of a rectangle is a lower bound for the rank of every completion. -/
theorem maxRectangleRank_le_rank {E : Type*} [Field E] [Algebra F E] {Z : Matrix m n E}
    (hZ : X.IsCompletion Z) : X.maxRectangleRank ≤ Z.rank := by
  refine X.maxRectangleRank_le fun R C h => ?_
  have he : (X.rectangle h).map (algebraMap F E) =
      Z.submatrix (fun x : R => x.1) (fun y : C => y.1) := by
    ext x y
    exact (hZ x y (h x x.2 y y.2)).symm
  rw [← rank_map (algebraMap F E), he]
  exact Matrix.rank_submatrix_le _ _ _

end Rectangle

section Tuples

/-- An enumeration of the labels of a row in a class. -/
noncomputable def rowTuple (x : m) (i : ι) (j : Fin (X.r i)) : L :=
  ((Finset.equivFinOfCardEq (X.card_row x i)).symm j).1

/-- An enumeration of the labels of a column in a class. -/
noncomputable def colTuple (y : n) (i : ι) (j : Fin (X.s i)) : L :=
  ((Finset.equivFinOfCardEq (X.card_col y i)).symm j).1

lemma rowTuple_mem (x : m) (i : ι) (j : Fin (X.r i)) :
    X.rowTuple x i j ∈ X.rowLabels x ∧ X.cls (X.rowTuple x i j) = i :=
  Finset.mem_filter.mp ((Finset.equivFinOfCardEq (X.card_row x i)).symm j).2

lemma colTuple_mem (y : n) (i : ι) (j : Fin (X.s i)) :
    X.colTuple y i j ∈ X.colLabels y ∧ X.cls (X.colTuple y i j) = i :=
  Finset.mem_filter.mp ((Finset.equivFinOfCardEq (X.card_col y i)).symm j).2

lemma prod_rowClass {M : Type*} [CommMonoid M] (x : m) (i : ι) (f : L → M) :
    ∏ a ∈ X.rowClass x i, f a = ∏ j, f (X.rowTuple x i j) := by
  rw [← Finset.prod_coe_sort]
  exact (Equiv.prod_comp (Finset.equivFinOfCardEq (X.card_row x i)).symm (fun a => f a.1)).symm

lemma prod_colClass {M : Type*} [CommMonoid M] (y : n) (i : ι) (f : L → M) :
    ∏ b ∈ X.colClass y i, f b = ∏ j, f (X.colTuple y i j) := by
  rw [← Finset.prod_coe_sort]
  exact (Equiv.prod_comp (Finset.equivFinOfCardEq (X.card_col y i)).symm (fun a => f a.1)).symm

lemma rowTuple_injective (x : m) :
    Function.Injective fun p : (Σ i, Fin (X.r i)) => X.rowTuple x p.1 p.2 := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  have hi : i = i' := by
    rw [← (X.rowTuple_mem x i j).2, ← (X.rowTuple_mem x i' j').2]
    exact congrArg X.cls h
  subst hi
  have := (Finset.equivFinOfCardEq (X.card_row x i)).symm.injective (Subtype.ext h)
  exact congrArg (Sigma.mk i) this

lemma exists_rowTuple {x : m} {a : L} (h : a ∈ X.rowLabels x) :
    ∃ j, X.rowTuple x (X.cls a) j = a := by
  refine ⟨Finset.equivFinOfCardEq (X.card_row x (X.cls a)) ⟨a, by simp [h]⟩, ?_⟩
  simp [rowTuple]

lemma exists_colTuple {y : n} {b : L} (h : b ∈ X.colLabels y) :
    ∃ j, X.colTuple y (X.cls b) j = b := by
  refine ⟨Finset.equivFinOfCardEq (X.card_col y (X.cls b)) ⟨b, by simp [h]⟩, ?_⟩
  simp [colTuple]

lemma prescribed_iff (x : m) (y : n) :
    X.Prescribed x y ↔ ∀ i j k, X.rowTuple x i j ≠ X.colTuple y i k := by
  constructor
  · intro h i j k he
    exact Finset.disjoint_left.mp h (X.rowTuple_mem x i j).1 (he ▸ (X.colTuple_mem y i k).1)
  · intro h
    refine Finset.disjoint_left.mpr fun a ha hb => ?_
    obtain ⟨j, hj⟩ := X.exists_rowTuple ha
    obtain ⟨k, hk⟩ := X.exists_colTuple hb
    exact h _ j k (hj.trans hk.symm)

lemma Prescribed.ne {x : m} {y : n} (h : X.Prescribed x y) (p : Σ i, Fin (X.r i))
    (q : Σ i, Fin (X.s i)) : X.rowTuple x p.1 p.2 ≠ X.colTuple y q.1 q.2 := fun he =>
  Finset.disjoint_left.mp h (X.rowTuple_mem x p.1 p.2).1 (he ▸ (X.colTuple_mem y q.1 q.2).1)

variable [Field F] [Fintype ι] {K : Type*} [Field K] [Algebra F K]

omit [Field F] [Algebra F K] in
/-- The products vanish in the positions that are not prescribed. -/
lemma resultant_eq_zero (t : L → K) {x : m} {y : n} (h : ¬X.Prescribed x y) :
    ∏ i, ∏ j, ∏ k, (t (X.rowTuple x i j) - t (X.colTuple y i k)) = 0 := by
  rw [prescribed_iff] at h
  push Not at h
  obtain ⟨i, j, k, h⟩ := h
  refine Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero (Finset.mem_univ j)
    (Finset.prod_eq_zero (Finset.mem_univ k) ?_))
  rw [h, sub_self]

lemma mask_apply (t : L → K) (x : m) (y : n) :
    X.mask t x y = algebraMap F K (X.zeroFill x y) *
      ∏ i, ∏ j, ∏ k, (t (X.rowTuple x i j) - t (X.colTuple y i k)) := by
  by_cases h : X.Prescribed x y
  · rw [mask, dite_eq_left h, X.zeroFill_of_prescribed h]
    simp only [prod_rowClass, prod_colClass]
  · rw [mask, dite_eq_right h, X.resultant_eq_zero t h, mul_zero]

/-- The matrix of products is determined by any completion. -/
lemma mask_eq_of_completion (t : L → K) {Z : Matrix m n K} (hZ : X.IsCompletion Z) (x : m)
    (y : n) : X.mask t x y =
      Z x y * ∏ i, ∏ j, ∏ k, (t (X.rowTuple x i j) - t (X.colTuple y i k)) := by
  rw [mask_apply]
  by_cases h : X.Prescribed x y
  · rw [hZ x y h, X.zeroFill_of_prescribed h]
  · rw [X.resultant_eq_zero t h, mul_zero, mul_zero]

/-- A homomorphism of extension fields maps the matrix of products to the matrix of products. -/
lemma mask_map {K' : Type*} [Field K'] [Algebra F K'] (f : K →+* K')
    (hf : ∀ c, f (algebraMap F K c) = algebraMap F K' c) (t : L → K) :
    (X.mask t).map f = X.mask (fun a => f (t a)) := by
  ext x y
  simp only [Matrix.map_apply, mask_apply, map_mul, map_prod, map_sub, hf]

end Tuples
end LabeledPartialMatrix
end TopComb.PartialMatrix
