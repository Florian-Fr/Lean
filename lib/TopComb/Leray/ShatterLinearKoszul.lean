module

public import TopComb.Leray.ShatterSquarefreeKoszul

/-!
# Total-degree linear-form Koszul chains for squarefree coefficient diagrams

A total-degree coefficient is an array on all exponent vectors of that degree,
with one copy of the original restriction coefficient on its support. Multiplication
by a variable shifts the exponent vector and applies the restriction map. Arbitrary
linear forms are the corresponding linear combinations, and hence commute.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.Leray.ShatterKoszul.RestrictionDiagram

universe u v w w'

variable {ι : Type u} [DecidableEq ι] {K : Type v} [Field K]
  (V : RestrictionDiagram.{u,v,w} ι K)

/-- Exponents of a prescribed total degree. -/
abbrev DegreeExponent (k : ℕ) := {a : ι →₀ ℕ // a.degree = k}

instance [Finite ι] (k : ℕ) : Finite (DegreeExponent (ι := ι) k) :=
  (Finsupp.finite_of_degree_eq k).to_subtype

/-- Finite direct product of the support coefficients in a total polynomial degree. -/
def DegreeCoefficients (k : ℕ) :=
  ∀ a : DegreeExponent (ι := ι) k, V.V a.val.support

instance (k : ℕ) : AddCommGroup (V.DegreeCoefficients k) :=
  inferInstanceAs (AddCommGroup (∀ a : DegreeExponent (ι := ι) k, V.V a.val.support))

instance (k : ℕ) : Module K (V.DegreeCoefficients k) :=
  inferInstanceAs (Module K (∀ a : DegreeExponent (ι := ι) k, V.V a.val.support))

/-- Removing one occurrence of a variable from the exponent reduces total degree by one. -/
theorem degree_sub_single_add_one {a : ι →₀ ℕ} {i : ι} (hi : 0 < a i) :
    (a - Finsupp.single i 1).degree + 1 = a.degree := by
  have hsingle : Finsupp.single i 1 ≤ a := by
    intro j
    by_cases h : j = i
    · subst j; simp; omega
    · simp [Finsupp.single_eq_of_ne h]
  have he := congrArg Finsupp.degree (tsub_add_cancel_of_le hsingle)
  simpa only [map_add, Finsupp.degree_single] using he

/-- The unique predecessor of a positive exponent in the chosen variable. -/
def predecessor {k : ℕ} (a : DegreeExponent (ι := ι) (k+1)) (i : ι) (hi : 0 < a.val i) :
    DegreeExponent (ι := ι) k :=
  ⟨a.val - Finsupp.single i 1, by have := degree_sub_single_add_one hi; have := a.property; omega⟩

theorem predecessor_support_subset {k : ℕ} (a : DegreeExponent (ι := ι) (k+1)) (i : ι)
    (hi : 0 < a.val i) : (predecessor a i hi).val.support ⊆ a.val.support := Finsupp.support_tsub

/-- Variable multiplication on the squarefree coefficient module in total degree k. -/
def variableMul (i : ι) (k : ℕ) : V.DegreeCoefficients k →ₗ[K] V.DegreeCoefficients (k+1) where
  toFun x a := if hi : 0 < a.val i then V.res (predecessor_support_subset a i hi)
    (x (predecessor a i hi)) else 0
  map_add' x y := by
    funext a
    change (if hi : 0 < a.val i then V.res (predecessor_support_subset a i hi)
      (x (predecessor a i hi) + y (predecessor a i hi)) else 0) =
      (if hi : 0 < a.val i then V.res (predecessor_support_subset a i hi)
        (x (predecessor a i hi)) else 0) +
      (if hi : 0 < a.val i then V.res (predecessor_support_subset a i hi)
        (y (predecessor a i hi)) else 0)
    split <;> simp [*]
  map_smul' c x := by
    funext a
    change (if hi : 0 < a.val i then V.res (predecessor_support_subset a i hi)
      (c • x (predecessor a i hi)) else 0) =
      c • (if hi : 0 < a.val i then V.res (predecessor_support_subset a i hi)
        (x (predecessor a i hi)) else 0)
    split <;> simp [*]

theorem variableMul_apply {k : ℕ} (i : ι) (x : V.DegreeCoefficients k)
    (a : DegreeExponent (ι := ι) (k+1)) :
    V.variableMul i k x a = if hi : 0 < a.val i then
      V.res (predecessor_support_subset a i hi) (x (predecessor a i hi)) else 0 := rfl

theorem predecessor_apply_of_ne {k : ℕ} (a : DegreeExponent (ι := ι) (k+1))
    {i j : ι} (hij : i ≠ j) (hi : 0 < a.val i) : (predecessor a i hi).val j = a.val j := by
  simp [predecessor, Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm hij)]

omit [DecidableEq ι] in
theorem degreeCoeff_res_congr {k : ℕ} (x : V.DegreeCoefficients k)
    {a b : DegreeExponent (ι := ι) k} {U : Finset ι}
    (h : a.val.support ⊆ U) (h' : b.val.support ⊆ U) (e : a = b) :
    V.res h (x a) = V.res h' (x b) := by subst b; rfl

/-- Independent variable multiplications commute, including the zero boundary cases. -/
theorem variableMul_commute (i j : ι) (k : ℕ) (x : V.DegreeCoefficients k) :
    V.variableMul i (k+1) (V.variableMul j k x) =
      V.variableMul j (k+1) (V.variableMul i k x) := by
  by_cases he : i = j
  · subst j; rfl
  have hij : i ≠ j := he
  funext a
  rw [V.variableMul_apply, V.variableMul_apply]
  by_cases hi : 0 < a.val i
  · rw [dite_eq_left hi, V.variableMul_apply]
    have e1 := predecessor_apply_of_ne a hij hi
    by_cases hj : 0 < a.val j
    · rw [dite_eq_left (by rw [e1]; exact hj), dite_eq_left hj, V.variableMul_apply]
      have e2 := predecessor_apply_of_ne a (Ne.symm hij) hj
      rw [dite_eq_left (by rw [e2]; exact hi), V.res_comp_apply, V.res_comp_apply]
      apply V.degreeCoeff_res_congr
      -- The two predecessors subtract in opposite orders.
      apply Subtype.ext
      ext l
      simp only [predecessor, Finsupp.tsub_apply]
      omega
    · rw [dite_eq_right (by rw [e1]; exact hj), map_zero, dite_eq_right hj]
  · rw [dite_eq_right hi]
    by_cases hj : 0 < a.val j
    · rw [dite_eq_left hj, V.variableMul_apply]
      have e2 := predecessor_apply_of_ne a (Ne.symm hij) hj
      rw [dite_eq_right (by rw [e2]; exact hi), map_zero]
    · rw [dite_eq_right hj]

section FiniteVariables

variable [Fintype ι]

/-- Multiplication by the linear form with this coefficient vector. -/
def linearMul (b : ι → K) (k : ℕ) : V.DegreeCoefficients k →ₗ[K] V.DegreeCoefficients (k+1) :=
  ∑ i, b i • V.variableMul i k

theorem linearMul_apply (b : ι → K) (k : ℕ) (x : V.DegreeCoefficients k) :
    V.linearMul b k x = ∑ i, b i • V.variableMul i k x := by
  simp only [linearMul, LinearMap.sum_apply, LinearMap.smul_apply]

/-- Arbitrary linear-form multiplications commute. -/
theorem linearMul_commute (b c : ι → K) (k : ℕ) (x : V.DegreeCoefficients k) :
    V.linearMul b (k+1) (V.linearMul c k x) =
      V.linearMul c (k+1) (V.linearMul b k x) := by
  simp_rw [V.linearMul_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm (b i) (c j), V.variableMul_commute i j]

/-- Multiplication depends linearly on the coefficients of the form. -/
def linearMulMap (k : ℕ) :
    (ι → K) →ₗ[K] (V.DegreeCoefficients k →ₗ[K] V.DegreeCoefficients (k+1)) where
  toFun b := V.linearMul b k
  map_add' b c := by simp [linearMul, add_smul, Finset.sum_add_distrib]
  map_smul' r b := by simp [linearMul, Finset.smul_sum, smul_smul]

end FiniteVariables


/-! ### Morphisms of restriction diagrams -/

/-- Linear maps on the supports, commuting with all restriction maps. -/
structure Hom (W : RestrictionDiagram.{u,v,w'} ι K) where
  /-- The linear map at the index set `S`. -/
  app : ∀ S : Finset ι, V.V S →ₗ[K] W.V S
  naturality : ∀ {A B : Finset ι} (h : A ⊆ B) (x : V.V A),
    app B (V.res h x) = W.res h (app A x)

namespace Hom

variable {V} {W : RestrictionDiagram.{u,v,w'} ι K}

/-- The identity morphism. -/
def id (V : RestrictionDiagram.{u,v,w} ι K) : Hom V V where
  app _ := LinearMap.id
  naturality _ _ := rfl

/-- The composition of morphisms. -/
def comp {Y : RestrictionDiagram ι K} (g : Hom W Y) (f : Hom V W) : Hom V Y where
  app S := (g.app S).comp (f.app S)
  naturality h x := by
    simp only [LinearMap.comp_apply]
    rw [f.naturality, g.naturality]

instance : Zero (Hom V W) where
  zero := ⟨fun _ => 0, by intros; simp⟩

/-- The induced support-wise map on total-degree coefficients. -/
def mapDegree (f : Hom V W) (k : ℕ) :
    V.DegreeCoefficients k →ₗ[K] W.DegreeCoefficients k where
  toFun x a := f.app a.val.support (x a)
  map_add' x y := by funext a; exact map_add _ _ _
  map_smul' c x := by funext a; exact map_smul _ _ _

omit [DecidableEq ι] in
theorem mapDegree_apply (f : Hom V W) (k : ℕ) (x : V.DegreeCoefficients k)
    (a : DegreeExponent (ι := ι) k) : f.mapDegree k x a = f.app a.val.support (x a) := rfl

omit [DecidableEq ι] in
theorem mapDegree_id (V : RestrictionDiagram.{u,v,w} ι K) (k : ℕ) :
    (id V).mapDegree k = LinearMap.id := rfl

omit [DecidableEq ι] in
theorem mapDegree_comp {Y : RestrictionDiagram ι K} (g : Hom W Y) (f : Hom V W) (k : ℕ) :
    (g.comp f).mapDegree k = (g.mapDegree k).comp (f.mapDegree k) := rfl

omit [DecidableEq ι] in
theorem mapDegree_zero (k : ℕ) : (0 : Hom V W).mapDegree k = 0 := rfl

theorem mapDegree_variableMul (f : Hom V W) (i : ι) (k : ℕ) (x : V.DegreeCoefficients k) :
    f.mapDegree (k+1) (V.variableMul i k x) = W.variableMul i k (f.mapDegree k x) := by
  funext a
  rw [f.mapDegree_apply, V.variableMul_apply, W.variableMul_apply]
  split_ifs with h
  · rw [f.naturality, f.mapDegree_apply]
  · simp

variable [Fintype ι]

theorem mapDegree_linearMul (f : Hom V W) (b : ι → K) (k : ℕ)
    (x : V.DegreeCoefficients k) :
    f.mapDegree (k+1) (V.linearMul b k x) = W.linearMul b k (f.mapDegree k x) := by
  simp only [V.linearMul_apply, W.linearMul_apply, map_sum, map_smul,
    f.mapDegree_variableMul]

end Hom

/-! ### The arbitrary-linear-form Koszul groups in fixed total degrees -/

section ExteriorSlots

variable [Fintype ι] {J : Type w'} [Fintype J] [DecidableEq J]

/-- A full finite array of exterior slots with coefficients in one total polynomial degree. -/
abbrev LinearKoszulArray (J : Type w') (k : ℕ) := Finset J → V.DegreeCoefficients k

/-- The homogeneous exterior-grade submodule of that array. -/
def LinearKoszulGroup (J : Type w') (p k : ℕ) : Submodule K (V.LinearKoszulArray J k) where
  carrier := {x | ∀ I : Finset J, I.card ≠ p → x I = 0}
  zero_mem' := by intro I _; rfl
  add_mem' := by
    intro x y hx hy I hI
    change x I + y I = 0
    rw [hx I hI, hy I hI, add_zero]
  smul_mem' := by
    intro c x hx I hI
    change c • x I = 0
    rw [hx I hI, smul_zero]

/-- The Koszul differential for the family of linear forms b. -/
def linearKoszulBoundary (b : J → ι → K) (k : ℕ) :
    V.LinearKoszulArray J k →ₗ[K] V.LinearKoszulArray J (k+1) where
  toFun x I := ∑ i ∈ univ \ I, V.linearMul (b i) k (x (insert i I))
  map_add' x y := by
    funext I
    change (∑ i ∈ univ \ I, V.linearMul (b i) k (x (insert i I) + y (insert i I))) =
      (∑ i ∈ univ \ I, V.linearMul (b i) k (x (insert i I))) +
        ∑ i ∈ univ \ I, V.linearMul (b i) k (y (insert i I))
    simp_rw [map_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext I
    change (∑ i ∈ univ \ I, V.linearMul (b i) k (c • x (insert i I))) =
      c • ∑ i ∈ univ \ I, V.linearMul (b i) k (x (insert i I))
    simp_rw [map_smul, Finset.smul_sum]

theorem linearKoszulBoundary_apply (b : J → ι → K) (k : ℕ)
    (x : V.LinearKoszulArray J k) (I : Finset J) :
    V.linearKoszulBoundary b k x I = ∑ i ∈ univ \ I, V.linearMul (b i) k (x (insert i I)) := rfl

theorem linearKoszulBoundary_mem_group (b : J → ι → K) {p k : ℕ}
    {x : V.LinearKoszulArray J k} (hx : x ∈ V.LinearKoszulGroup J (p+1) k) :
    V.linearKoszulBoundary b k x ∈ V.LinearKoszulGroup J p (k+1) := by
  intro I hI
  rw [V.linearKoszulBoundary_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [hx _ (by rw [card_insert_of_notMem (mem_sdiff.mp hi).2]; omega), map_zero]

/-- The differential between the two homogeneous groups. -/
def linearKoszulD (b : J → ι → K) (p k : ℕ) :
    V.LinearKoszulGroup J (p+1) k →ₗ[K] V.LinearKoszulGroup J p (k+1) :=
  (V.linearKoszulBoundary b k).restrict (fun _ hx => V.linearKoszulBoundary_mem_group b hx)

section CharTwo

variable [CharP K 2]

/-- Square-zero for arbitrary linear forms, by cancellation of the ordered pairs of
exterior deletions and the already proved commutation of the multiplications. -/
theorem linearKoszulBoundary_sq (b : J → ι → K) (k : ℕ)
    (x : V.LinearKoszulArray J k) :
    V.linearKoszulBoundary b (k+1) (V.linearKoszulBoundary b k x) = 0 := by
  funext I
  simp_rw [V.linearKoszulBoundary_apply, map_sum]
  change ∑ i ∈ univ \ I, ∑ j ∈ univ \ insert i I,
    V.linearMul (b i) (k+1) (V.linearMul (b j) k (x (insert j (insert i I)))) = 0
  have he (i : J) : univ \ insert i I = (univ \ I).erase i := by
    ext j
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_erase, not_or]
  simp_rw [he]
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun z _ => ⟨z.2, z.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ hij
    dsimp only
    rw [V.linearMul_commute (b i) (b j), insert_comm j i, ← two_smul K,
      show (2 : K) = 0 by exact CharP.cast_eq_zero K 2, zero_smul]
  · rintro ⟨i,j⟩ hij _
    exact fun h => (mem_erase.mp (mem_sigma.mp hij).2).1 (congrArg Sigma.fst h)
  · rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := mem_sigma.mp hij
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    exact mem_sigma.mpr ⟨hj, mem_erase.mpr ⟨hne.symm, hi⟩⟩
  · rintro ⟨i,j⟩ hij
    rfl

theorem linearKoszulD_sq (b : J → ι → K) (p k : ℕ)
    (x : V.LinearKoszulGroup J (p+2) k) :
    V.linearKoszulD b p (k+1) (V.linearKoszulD b (p+1) k x) = 0 := by
  apply Subtype.ext
  exact V.linearKoszulBoundary_sq b k x.val

end CharTwo

namespace Hom

variable {V W : RestrictionDiagram.{u,v,w} ι K}

/-- The morphism of exterior-slot arrays induced by a diagram morphism. -/
def mapLinearKoszulArray (f : Hom V W) (k : ℕ) :
    V.LinearKoszulArray J k →ₗ[K] W.LinearKoszulArray J k where
  toFun x I := f.mapDegree k (x I)
  map_add' x y := by funext I; exact map_add (f.mapDegree k) (x I) (y I)
  map_smul' c x := by funext I; exact map_smul (f.mapDegree k) c (x I)

omit [DecidableEq ι] [Fintype ι] [Fintype J] [DecidableEq J] in
theorem mapLinearKoszulArray_apply (f : Hom V W) (k : ℕ)
    (x : V.LinearKoszulArray J k) (I : Finset J) :
    f.mapLinearKoszulArray k x I = f.mapDegree k (x I) := rfl

omit [DecidableEq ι] [Fintype ι] [Fintype J] [DecidableEq J] in
theorem mapLinearKoszulArray_mem_group (f : Hom V W) {p k : ℕ}
    {x : V.LinearKoszulArray J k} (hx : x ∈ V.LinearKoszulGroup J p k) :
    f.mapLinearKoszulArray k x ∈ W.LinearKoszulGroup J p k := by
  intro I hI
  rw [f.mapLinearKoszulArray_apply, hx _ hI, map_zero]

/-- The induced map on homogeneous Koszul groups. -/
def mapLinearKoszulGroup (f : Hom V W) (p k : ℕ) :
    V.LinearKoszulGroup J p k →ₗ[K] W.LinearKoszulGroup J p k :=
  (f.mapLinearKoszulArray k).restrict (fun _ hx => f.mapLinearKoszulArray_mem_group hx)

omit [DecidableEq ι] [Fintype ι] [Fintype J] [DecidableEq J] in
theorem mapLinearKoszulGroup_id (V : RestrictionDiagram.{u,v,w} ι K) (p k : ℕ) :
    (id V).mapLinearKoszulGroup (J := J) p k = LinearMap.id := rfl

omit [DecidableEq ι] [Fintype ι] [Fintype J] [DecidableEq J] in
theorem mapLinearKoszulGroup_comp {Y : RestrictionDiagram.{u,v,w} ι K}
    (g : Hom W Y) (f : Hom V W) (p k : ℕ) :
    (g.comp f).mapLinearKoszulGroup (J := J) p k =
      (g.mapLinearKoszulGroup p k).comp (f.mapLinearKoszulGroup p k) := rfl

omit [DecidableEq ι] [Fintype ι] [Fintype J] [DecidableEq J] in
theorem mapLinearKoszulGroup_zero (p k : ℕ) :
    (0 : Hom V W).mapLinearKoszulGroup (J := J) p k = 0 := rfl

theorem mapLinearKoszulBoundary (f : Hom V W) (b : J → ι → K) (k : ℕ)
    (x : V.LinearKoszulArray J k) :
    f.mapLinearKoszulArray (k+1) (V.linearKoszulBoundary b k x) =
      W.linearKoszulBoundary b k (f.mapLinearKoszulArray k x) := by
  funext I
  simp_rw [f.mapLinearKoszulArray_apply, V.linearKoszulBoundary_apply,
    W.linearKoszulBoundary_apply, map_sum, f.mapDegree_linearMul, f.mapLinearKoszulArray_apply]

/-- Naturality of the linear-form Koszul differential. -/
theorem mapLinearKoszulD (f : Hom V W) (b : J → ι → K) (p k : ℕ)
    (x : V.LinearKoszulGroup J (p+1) k) :
    f.mapLinearKoszulGroup p (k+1) (V.linearKoszulD b p k x) =
      W.linearKoszulD b p k (f.mapLinearKoszulGroup (p+1) k x) := by
  apply Subtype.ext
  exact f.mapLinearKoszulBoundary b k x.val

end Hom
end ExteriorSlots

end TopComb.Leray.ShatterKoszul.RestrictionDiagram
