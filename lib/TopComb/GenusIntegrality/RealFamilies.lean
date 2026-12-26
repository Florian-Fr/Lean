module

public import TopComb.CliffordClasses.RealClasses
public import TopComb.RealSphereBundles.EvenPowerSums

/-!
# The class of a real Clifford bundle as the class of a constant family over the section

Let `S` be a real Clifford bundle for `η` and `W = S(η ⊕ ℝ)`. The class `σ` of `S ⊗ ℂ` is the
difference of the classes of the complexifications of the real symmetric projections
`e = (P + s Γ + c(v))/2` and `p = (P - Γ)/2`. The matrix

`M = (p, 1 - p)ᵀ e (p, 1 - p) + diag(1 - p, 0)`

is a real symmetric projection with the class `σ + n`, and it has the constant value `diag(1, 0)` on
the section `s = -1`, where `e = p`. So it extends to spaces that arise by collapsing the section.

* `TopComb.CliffordBundle.symbol_complexify`: `σ = [e ⊗ ℂ] - [p ⊗ ℂ]`;
* `TopComb.glueMatrix`: the matrix `M`;
* `TopComb.RealIdem`: the space of real symmetric projections of size `N` with its class
  `TopComb.RealIdem.taut`;
* `TopComb.CliffordBundle.tubeFamily`: the family `M` as a map to `RealIdem`, with
  `tubeFamily_south` and `pull_tubeFamily`.
-/

@[expose] public section

noncomputable section

open Matrix

namespace TopComb

open KTheory RealSphereBundles

/-! ### The matrix -/

section Glue

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- The matrix `diag(1 - p, 0)`. -/
def complBlock (p : Matrix ι ι R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R := fromBlocks (1 - p) 0 0 0

/-- The matrix `(p, 1 - p)ᵀ e (p, 1 - p) + diag(1 - p, 0)`. -/
def glueMatrix (e p : Matrix ι ι R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  fromRows p (1 - p) * e * fromCols p (1 - p) + complBlock p

variable {e p : Matrix ι ι R}

theorem fromCols_mul_fromRows_compl (hp : p * p = p) :
    fromCols p (1 - p) * fromRows p (1 - p) = 1 := by
  rw [fromCols_mul_fromRows, hp, mul_sub, sub_mul, sub_mul, hp]
  simp

theorem fromCols_mul_compl (hp : p * p = p) :
    fromCols p (1 - p) * complBlock p = 0 := by
  rw [complBlock, fromCols_mul_fromBlocks, mul_sub, hp]
  simp

theorem compl_mul_fromRows (hp : p * p = p) :
    complBlock p * fromRows p (1 - p) = 0 := by
  rw [complBlock, fromBlocks_mul_fromRows, sub_mul, hp]
  simp

theorem glueMatrix_mul (he : e * e = e) (hp : p * p = p) :
    glueMatrix e p * glueMatrix e p = glueMatrix e p := by
  have h₁ : fromRows p (1 - p) * e * fromCols p (1 - p) *
      (fromRows p (1 - p) * e * fromCols p (1 - p)) =
        fromRows p (1 - p) * e * fromCols p (1 - p) := by
    calc _ = fromRows p (1 - p) * (e * (fromCols p (1 - p) * fromRows p (1 - p)) * e) *
        fromCols p (1 - p) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [fromCols_mul_fromRows_compl hp, Matrix.mul_one, he]
  have h₂ : complBlock p * complBlock p = complBlock p := by
    rw [complBlock, fromBlocks_multiply, mul_sub, sub_mul, sub_mul, hp]
    simp
  have h₃ : fromRows p (1 - p) * e * fromCols p (1 - p) * complBlock p = 0 := by
    rw [Matrix.mul_assoc, fromCols_mul_compl hp, Matrix.mul_zero]
  have h₄ : complBlock p * (fromRows p (1 - p) * e * fromCols p (1 - p)) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, compl_mul_fromRows hp, Matrix.zero_mul,
      Matrix.zero_mul]
  rw [glueMatrix, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h₁, h₂, h₃, h₄, add_zero,
    zero_add]

theorem glueMatrix_transpose (he : eᵀ = e) (hp : pᵀ = p) :
    (glueMatrix e p)ᵀ = glueMatrix e p := by
  have h : (1 - p)ᵀ = 1 - p := by rw [transpose_sub, transpose_one, hp]
  rw [glueMatrix, complBlock, transpose_add, transpose_mul, transpose_mul, transpose_fromCols,
    transpose_fromRows, fromBlocks_transpose, he, h, hp, Matrix.mul_assoc]
  simp

/-- The value for equal projections. -/
theorem glueMatrix_self (hp : p * p = p) : glueMatrix p p = fromBlocks 1 0 0 0 := by
  have h : p * (1 - p) = 0 := by rw [mul_sub, hp, mul_one, sub_self]
  have h' : (1 - p) * p = 0 := by rw [sub_mul, hp, one_mul, sub_self]
  rw [glueMatrix, complBlock, fromRows_mul, fromRows_mul_fromCols, hp, h', Matrix.zero_mul,
    Matrix.zero_mul, hp, h, fromBlocks_add]
  simp

theorem glueMatrix_map {R' : Type*} [CommRing R'] (f : R →+* R') :
    (glueMatrix e p).map f = glueMatrix (e.map f) (p.map f) := by
  have h : (1 - p).map f = 1 - p.map f := by
    rw [Matrix.map_sub f f.map_sub, Matrix.map_one f f.map_zero f.map_one]
  have h₁ : (fromRows p (1 - p)).map f = fromRows (p.map f) (1 - p.map f) := by
    rw [← h]
    ext (i | i) j <;> rfl
  have h₂ : (fromCols p (1 - p)).map f = fromCols (p.map f) (1 - p.map f) := by
    rw [← h]
    ext i (j | j) <;> rfl
  rw [glueMatrix, complBlock, Matrix.map_add f f.map_add, Matrix.map_mul, Matrix.map_mul, h₁, h₂,
    fromBlocks_map, h, glueMatrix, complBlock]
  simp

omit [CommRing R] in
theorem continuous_fromRows' {X m n l : Type*} [TopologicalSpace X] [TopologicalSpace R]
    {a : X → Matrix m l R} {b : X → Matrix n l R} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x ↦ fromRows (a x) (b x) := continuous_matrix fun i j ↦ by
  rcases i with i | i
  · exact ha.matrix_elem i j
  · exact hb.matrix_elem i j

omit [CommRing R] in
theorem continuous_fromCols' {X m n l : Type*} [TopologicalSpace X] [TopologicalSpace R]
    {a : X → Matrix l m R} {b : X → Matrix l n R} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x ↦ fromCols (a x) (b x) := continuous_matrix fun i j ↦ by
  rcases j with j | j
  · exact ha.matrix_elem i j
  · exact hb.matrix_elem i j

theorem continuous_glueMatrix {X : Type*} [TopologicalSpace X] [TopologicalSpace R]
    [IsTopologicalRing R] {e p : X → Matrix ι ι R} (he : Continuous e) (hp : Continuous p) :
    Continuous fun x ↦ glueMatrix (e x) (p x) := by
  have h : Continuous fun x ↦ 1 - p x := continuous_const.sub hp
  exact (((continuous_fromRows' hp h).matrix_mul he).matrix_mul (continuous_fromCols' hp h)).add
    (Continuous.matrix_fromBlocks h continuous_const continuous_const continuous_const)

end Glue

/-! ### Families of idempotents -/

namespace KTheory.IdemFamily

variable {X ι : Type} [TopologicalSpace X] [Fintype ι] [DecidableEq ι]

/-- The family of the matrices `glueMatrix`. -/
def glue (e p : IdemFamily X ι) : IdemFamily X (ι ⊕ ι) :=
  ⟨⟨fun x ↦ glueMatrix (e x) (p x), continuous_glueMatrix e.continuous p.continuous⟩,
    fun x ↦ glueMatrix_mul (e.mul_self x) (p.mul_self x)⟩

/-- **The class of the family** is `[e] - [p] + n`. -/
theorem toK_glue [CompactSpace X] (e p : IdemFamily X ι) :
    (e.glue p).toK = e.toK - p.toK + Fintype.card ι := by
  let q : IdemFamily X ι := ⟨⟨fun x ↦ 1 - p x, continuous_const.sub p.continuous⟩, fun x ↦ by
    change (1 - p x) * (1 - p x) = 1 - p x
    rw [mul_sub, sub_mul, sub_mul, p.mul_self]
    simp⟩
  have hp : p.toK + q.toK = Fintype.card ι := by
    rw [← toK_one]
    refine toK_add_of_mul_eq_zero _ _ _ (fun x ↦ add_sub_cancel _ _) (fun x ↦ ?_) fun x ↦ ?_
    · change p x * (1 - p x) = 0
      rw [mul_sub, p.mul_self, mul_one, sub_self]
    · change (1 - p x) * p x = 0
      rw [sub_mul, p.mul_self, one_mul, sub_self]
  have hq : Continuous fun x ↦ 1 - p x := q.continuous
  have hW := continuous_fromRows p.continuous hq
  have hW' := continuous_fromCols p.continuous hq
  let E : IdemFamily X (ι ⊕ ι) :=
    ⟨⟨fun x ↦ fromRows (p x) (1 - p x) * e x * fromCols (p x) (1 - p x),
      (hW.matrix_mul e.continuous).matrix_mul hW'⟩, fun x ↦ by
      change fromRows (p x) (1 - p x) * e x * fromCols (p x) (1 - p x) *
        (fromRows (p x) (1 - p x) * e x * fromCols (p x) (1 - p x)) = _
      calc _ = fromRows (p x) (1 - p x) * (e x *
          (fromCols (p x) (1 - p x) * fromRows (p x) (1 - p x)) * e x) *
            fromCols (p x) (1 - p x) := by simp only [Matrix.mul_assoc]
        _ = fromRows (p x) (1 - p x) * e x * fromCols (p x) (1 - p x) := by
          rw [fromCols_mul_fromRows_compl (p.mul_self x), Matrix.mul_one, e.mul_self]⟩
  have h₁ : E.toK = e.toK := by
    refine (Equivalent.toK_eq (e := e) (e' := E) ⟨⟨fun x ↦ fromRows (p x) (1 - p x) * e x,
      hW.matrix_mul e.continuous⟩, ⟨fun x ↦ e x * fromCols (p x) (1 - p x),
        e.continuous.matrix_mul hW'⟩, fun x ↦ ⟨?_, ?_⟩⟩).symm
    · change fromRows (p x) (1 - p x) * e x * (e x * fromCols (p x) (1 - p x)) =
        fromRows (p x) (1 - p x) * e x * fromCols (p x) (1 - p x)
      rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (e x) (e x), e.mul_self]
    · change e x * fromCols (p x) (1 - p x) * (fromRows (p x) (1 - p x) * e x) = e x
      rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (fromCols _ _),
        fromCols_mul_fromRows_compl (p.mul_self x), Matrix.mul_one, e.mul_self]
  have h₂ : E.toK + (q.blockDiag (IdemFamily.zero X ι)).toK = (e.glue p).toK := by
    refine toK_add_of_mul_eq_zero _ _ _ (fun x ↦ rfl) (fun x ↦ ?_) fun x ↦ ?_
    · change fromRows (p x) (1 - p x) * e x * fromCols (p x) (1 - p x) *
        complBlock (p x) = 0
      rw [Matrix.mul_assoc, fromCols_mul_compl (p.mul_self x), Matrix.mul_zero]
    · change complBlock (p x) * (fromRows (p x) (1 - p x) * e x *
        fromCols (p x) (1 - p x)) = 0
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc, compl_mul_fromRows (p.mul_self x),
        Matrix.zero_mul]
  rw [← h₂, h₁, toK_blockDiag, toK_zero, add_zero, ← hp]
  ring

end KTheory.IdemFamily

/-! ### The space of real symmetric projections -/

/-- **The real symmetric projections** of size `N`. -/
abbrev RealIdem (N : ℕ) : Type := {A : Matrix (Fin N) (Fin N) ℝ // A * A = A ∧ Aᵀ = A}

namespace RealIdem

variable {N : ℕ} {X : Type} [TopologicalSpace X]

/-- The class of the complexification of a family of real symmetric projections. -/
def classOf (f : C(X, RealIdem N)) : K X :=
  (realProj ⟨fun x ↦ (f x).1, by fun_prop⟩ (fun x ↦ (f x).2.1) fun x ↦ (f x).2.2).toK

/-- The class of the tautological family. -/
def taut (N : ℕ) : K (RealIdem N) := classOf (.id _)

theorem pull_taut (f : C(X, RealIdem N)) : pull f (taut N) = classOf f := by
  rw [taut, classOf, pull_toK]
  rfl

end RealIdem

/-! ### Clifford bundles -/

/-- The family of complex matrices given by a family of idempotent real matrices. -/
def KTheory.IdemFamily.ofReal {X : Type*} {ι : Type} [TopologicalSpace X] [Fintype ι]
    [DecidableEq ι] (A : C(X, Matrix ι ι ℝ)) (hA : ∀ x, A x * A x = A x) : IdemFamily X ι :=
  ⟨⟨fun x ↦ (A x).map ((↑) : ℝ → ℂ), A.continuous.matrix_map Complex.continuous_ofReal⟩,
    fun x ↦ (CliffordBundle.map_ofReal_mul _ _).symm.trans (congrArg (Matrix.map · _) (hA x))⟩

namespace CliffordBundle

open ProjectionBundle

variable {B W ι : Type} [TopologicalSpace B] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [Fintype ι] {η : ProjectionBundle B W} (S : CliffordBundle ℝ η ι)

/-- The real matrices `(P + s Γ + c(v))/2` on `S(η ⊕ ℝ)`. -/
def realPlus : C(η.Cap, Matrix ι ι ℝ) where
  toFun z := (2⁻¹ : ℝ) • (S.pr z.pt + (z.ht • S.gr z.pt + S.cl z.pt z.fst))
  continuous_toFun := by
    have h := (Cap.toBase η).continuous
    exact ((S.continuous_pr.comp h).add ((Cap.continuous_ht.smul (S.continuous_gr.comp h)).add
      (S.continuous_cl.comp (h.prodMk Cap.continuous_fst)))).const_smul (2⁻¹ : ℝ)

/-- The real matrices `(P - Γ)/2` on `S(η ⊕ ℝ)`. -/
def realMinus : C(η.Cap, Matrix ι ι ℝ) where
  toFun z := (2⁻¹ : ℝ) • (S.pr z.pt + -S.gr z.pt)
  continuous_toFun := by
    have h := (Cap.toBase η).continuous
    exact ((S.continuous_pr.comp h).add (S.continuous_gr.comp h).neg).const_smul (2⁻¹ : ℝ)

theorem realPlus_transpose (z : η.Cap) : (S.realPlus z)ᵀ = S.realPlus z := by
  have h₁ := S.pr_conjTranspose z.pt
  have h₂ := S.gr_conjTranspose z.pt
  have h₃ := S.cl_conjTranspose z.pt z.fst
  rw [conjTranspose_eq_transpose_of_trivial] at h₁ h₂ h₃
  change ((2⁻¹ : ℝ) • (S.pr z.pt + (z.ht • S.gr z.pt + S.cl z.pt z.fst)))ᵀ = _
  rw [transpose_smul, transpose_add, transpose_add, transpose_smul, h₁, h₂, h₃]
  rfl

theorem realMinus_transpose (z : η.Cap) : (S.realMinus z)ᵀ = S.realMinus z := by
  have h₁ := S.pr_conjTranspose z.pt
  have h₂ := S.gr_conjTranspose z.pt
  rw [conjTranspose_eq_transpose_of_trivial] at h₁ h₂
  change ((2⁻¹ : ℝ) • (S.pr z.pt + -S.gr z.pt))ᵀ = _
  rw [transpose_smul, transpose_add, transpose_neg, h₁, h₂]
  rfl

/-- On the section `s = -1` the two matrices agree. -/
theorem realPlus_south (b : B) : S.realPlus (Cap.south η b) = S.realMinus (Cap.south η b) := by
  change (2⁻¹ : ℝ) • (S.pr b + ((Cap.south η b).ht • S.gr b + S.cl b (Cap.south η b).fst)) =
    (2⁻¹ : ℝ) • (S.pr b + -S.gr b)
  rw [Cap.ht_south, Cap.fst_south, map_zero, add_zero, neg_one_smul]

theorem plus_apply_complexify [DecidableEq ι] (z : η.Cap) :
    S.complexify.capFamily.plus z = (S.realPlus z).map ((↑) : ℝ → ℂ) := by
  have h₁ : S.complexify.capFamily.len z = 1 := by
    change √(z.ht ^ 2 + ‖η.pr z.pt z.fst‖ ^ 2) = 1
    rw [z.pr_fst, add_comm, z.norm_sq, Real.sqrt_one]
  rw [OddFamily.plus_apply, OddFamily.inv, h₁, inv_one, one_smul]
  ext i j
  change (2⁻¹ : ℝ) • (((S.pr z.pt i j : ℝ) : ℂ) + (z.ht • ((S.gr z.pt i j : ℝ) : ℂ) +
    ((S.cl z.pt z.fst i j : ℝ) : ℂ))) =
      ((2⁻¹ * (S.pr z.pt i j + (z.ht * S.gr z.pt i j + S.cl z.pt z.fst i j)) : ℝ) : ℂ)
  rw [Complex.real_smul, Complex.real_smul]
  push_cast
  rfl

theorem minus_apply_complexify [DecidableEq ι] (z : η.Cap) :
    S.complexify.capFamily.minus z = (S.realMinus z).map ((↑) : ℝ → ℂ) := by
  rw [OddFamily.minus_apply]
  ext i j
  change (2⁻¹ : ℝ) • (((S.pr z.pt i j : ℝ) : ℂ) + -((S.gr z.pt i j : ℝ) : ℂ)) =
    ((2⁻¹ * (S.pr z.pt i j + -S.gr z.pt i j) : ℝ) : ℂ)
  rw [Complex.real_smul]
  push_cast
  rfl

theorem realPlus_mul (z : η.Cap) : S.realPlus z * S.realPlus z = S.realPlus z := by
  classical
  refine Matrix.map_injective Complex.ofReal_injective ?_
  change (S.realPlus z * S.realPlus z).map ((↑) : ℝ → ℂ) = (S.realPlus z).map ((↑) : ℝ → ℂ)
  rw [map_ofReal_mul, ← plus_apply_complexify]
  exact S.complexify.capFamily.plus.mul_self z

theorem realMinus_mul (z : η.Cap) : S.realMinus z * S.realMinus z = S.realMinus z := by
  classical
  refine Matrix.map_injective Complex.ofReal_injective ?_
  change (S.realMinus z * S.realMinus z).map ((↑) : ℝ → ℂ) = (S.realMinus z).map ((↑) : ℝ → ℂ)
  rw [map_ofReal_mul, ← minus_apply_complexify]
  exact S.complexify.capFamily.minus.mul_self z

/-- **The class of the complexification of a real Clifford bundle** is the difference of the classes
of the complexifications of the real vector bundles that are the images of the real symmetric
projections `(P + s Γ + c(v))/2` and `(P - Γ)/2`. -/
theorem symbol_complexify [DecidableEq ι] : S.complexify.symbol =
    (IdemFamily.ofReal S.realPlus S.realPlus_mul).toK -
      (IdemFamily.ofReal S.realMinus S.realMinus_mul).toK := by
  have h₁ : S.complexify.capFamily.plus = IdemFamily.ofReal S.realPlus S.realPlus_mul :=
    IdemFamily.ext S.plus_apply_complexify
  have h₂ : S.complexify.capFamily.minus = IdemFamily.ofReal S.realMinus S.realMinus_mul :=
    IdemFamily.ext S.minus_apply_complexify
  rw [← h₁, ← h₂]
  rfl

variable [DecidableEq ι]

/-- **The family of real symmetric projections** on `S(η ⊕ ℝ)` with the class `σ + n`. -/
def tubeFamily : C(η.Cap, RealIdem (Fintype.card (ι ⊕ ι))) where
  toFun z := ⟨(glueMatrix (S.realPlus z) (S.realMinus z)).reindex (Fintype.equivFin _)
      (Fintype.equivFin _), by
    rw [reindex_apply, submatrix_mul_equiv, glueMatrix_mul (S.realPlus_mul z) (S.realMinus_mul z)],
    by rw [reindex_apply, transpose_submatrix,
      glueMatrix_transpose (S.realPlus_transpose z) (S.realMinus_transpose z)]⟩
  continuous_toFun := ((continuous_glueMatrix S.realPlus.continuous
    S.realMinus.continuous).matrix_reindex _ _).subtype_mk _

/-- The value of the family on the section `s = -1`. -/
def southValue (ι : Type) [Fintype ι] [DecidableEq ι] : RealIdem (Fintype.card (ι ⊕ ι)) :=
  ⟨(fromBlocks (1 : Matrix ι ι ℝ) 0 0 0).reindex (Fintype.equivFin _) (Fintype.equivFin _), by
    rw [reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
    simp, by rw [reindex_apply, transpose_submatrix, fromBlocks_transpose]; simp⟩

theorem tubeFamily_south (b : B) : S.tubeFamily (Cap.south η b) = southValue ι := by
  refine Subtype.ext ?_
  change (glueMatrix (S.realPlus (Cap.south η b)) (S.realMinus (Cap.south η b))).reindex _ _ = _
  rw [realPlus_south, glueMatrix_self (S.realMinus_mul _)]
  rfl

/-- **The class of the family** is `σ + n`. -/
theorem pull_tubeFamily [CompactSpace η.Cap] : pull S.tubeFamily (RealIdem.taut _) =
    S.complexify.symbol + Fintype.card ι := by
  rw [RealIdem.pull_taut, S.symbol_complexify, ← IdemFamily.toK_glue]
  let e := (IdemFamily.ofReal S.realPlus S.realPlus_mul).glue
    (IdemFamily.ofReal S.realMinus S.realMinus_mul)
  have he (z) : e z = (glueMatrix (S.realPlus z) (S.realMinus z)).map ((↑) : ℝ → ℂ) :=
    (glueMatrix_map Complex.ofRealHom).symm
  have he' (z) : (e z)ᴴ = e z := by
    rw [he]
    ext i j
    exact (Complex.conj_ofReal _).trans (congrArg Complex.ofReal (congrFun (congrFun
      (glueMatrix_transpose (S.realPlus_transpose z) (S.realMinus_transpose z)) i) j))
  refine (IdemFamily.toK_eq_of_selfAdjoint e he' _
    ((Proj.mvnEquiv_ofReindex (Fintype.equivFin _) (fun z ↦ e z) e.continuous e.mul_self
      he').congr_right fun z ↦ ?_)).symm
  rw [Proj.ofReindex_apply, he]
  rfl

end CliffordBundle

end TopComb
