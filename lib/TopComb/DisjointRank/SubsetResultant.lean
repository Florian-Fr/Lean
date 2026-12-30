module

public import Mathlib.Data.Sym.Card
public import Mathlib.FieldTheory.MvRatFunc.Rank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.Tactic

/-!
# Completions of partial matrices with disjointness patterns

Let `X` be an `m × n` matrix over a field `F`, and give every row `x` a tuple `a x` of `r` labels
and every column `y` a tuple `b y` of `s` labels in a set `L`. The entry `X x y` is prescribed
when the two tuples have no common label. Over a field `K ⊇ F` with algebraically independent
elements `t_l`, the masked matrix has the entries `X x y * ∏ i, ∏ j, (t_{a x i} - t_{b y j})`.

* `TopComb.DisjointRank.subset_resultant_completion`,
  `TopComb.DisjointRank.subset_resultant_completion_generic`: there is a completion `Z` of `X`
  over `K` with `rank Z ≤ binom (r + s) r * rank (masked X)`.
* `TopComb.DisjointRank.masked_rank_le_of_completion`,
  `TopComb.DisjointRank.generic_mask_rank_le_of_any_completion`: conversely, the masked matrix has
  rank at most `binom (r + s) r` times the rank of every completion over every extension field.
* `TopComb.DisjointRank.resultant_expansion`: the product `∏ i, ∏ j, (a i - b j)` is a sum of
  `binom (r + s) r` products of a function of `a` and a function of `b`.
* `TopComb.DisjointRank.rank_map`: a field homomorphism does not change the rank of a matrix.
-/

@[expose] public section

open scoped BigOperators
open Matrix
namespace TopComb.DisjointRank

variable {K : Type*} [Field K]

/-- The monic polynomial with the given column roots. -/
noncomputable def rootPoly {s : ℕ} (b : Fin s → K) : Polynomial K :=
  ∏ j, (Polynomial.X - Polynomial.C (b j))

lemma rootPoly_monic {s : ℕ} (b : Fin s → K) : (rootPoly b).Monic := by
  exact Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)

lemma rootPoly_natDegree {s : ℕ} (b : Fin s → K) :
    (rootPoly b).natDegree = s := by
  unfold rootPoly
  rw [Polynomial.natDegree_prod_of_monic _ _
    (fun _ _ => Polynomial.monic_X_sub_C _)]
  simp

lemma rootPoly_coeff_top {s : ℕ} (b : Fin s → K) :
    (rootPoly b).coeff s = 1 := by
  simpa only [rootPoly_natDegree] using (rootPoly_monic b).coeff_natDegree

lemma rootPoly_eval {s : ℕ} (b : Fin s → K) (x : K) :
    ∏ j, (x - b j) = ∑ e : Fin (s+1), (rootPoly b).coeff e * x ^ (e : ℕ) := by
  have h : (rootPoly b).eval x = ∏ j, (x - b j) := by
    unfold rootPoly
    rw [Polynomial.eval_prod]
    simp
  rw [← h, Polynomial.eval_eq_sum_range, rootPoly_natDegree]
  exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => (rootPoly b).coeff i * x ^ i) (s+1)).symm

/-- Forget the order of an exponent assignment. -/
noncomputable def exponents {r s : ℕ} (e : Fin r → Fin (s+1)) : Sym (Fin (s+1)) r :=
  Sym.mk (Multiset.ofList (List.ofFn e)) (by simp)

/-- The row factor of the separation: the sum of the monomials `∏ i, a i ^ e i` over the exponent
tuples `e` with the multiset `w`. -/
noncomputable def rowFeature {r s : ℕ} (a : Fin r → K) (w : Sym (Fin (s+1)) r) : K :=
  ∑ e ∈ Finset.univ.filter (fun e => exponents e = w), ∏ i, a i ^ (e i : ℕ)

/-- The column factor of the separation: the product of the coefficients of the polynomial with
roots `b` at the exponents in `w`. -/
noncomputable def colFeature {r s : ℕ} (b : Fin s → K) (w : Sym (Fin (s+1)) r) : K :=
  (w.val.map (fun e : Fin (s+1) => (rootPoly b).coeff e)).prod

lemma colFeature_exponents {r s : ℕ} (b : Fin s → K) (e : Fin r → Fin (s+1)) :
    colFeature b (exponents e) = ∏ i, (rootPoly b).coeff (e i) := by
  unfold colFeature exponents
  change (List.map (fun e : Fin (s+1) => (rootPoly b).coeff e) (List.ofFn e)).prod = _
  rw [List.map_ofFn, List.prod_ofFn]
  rfl

/-- The cross resultant separates into exactly the multiset dictionary. -/
theorem resultant_expansion {r s : ℕ} (a : Fin r → K) (b : Fin s → K) :
    ∏ i, ∏ j, (a i - b j) =
      ∑ w : Sym (Fin (s+1)) r, rowFeature a w * colFeature b w := by
  classical
  simp_rw [rootPoly_eval]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp_rw [Finset.prod_mul_distrib]
  symm
  unfold rowFeature
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ exponents
    (fun e => (∏ i, (rootPoly b).coeff (e i)) * ∏ i, a i ^ (e i : ℕ))]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro e he
  rw [Finset.mem_filter] at he
  rw [← he.2, colFeature_exponents, mul_comm]

/-- There are `binom (r + s) r` multisets of size `r` in a set of `s + 1` elements. -/
lemma feature_card (r s : ℕ) :
    Fintype.card (Sym (Fin (s+1)) r) = (r+s).choose r := by
  rw [Sym.card_sym_eq_choose, Fintype.card_fin]
  congr 1
  omega

section CoefficientExtraction
variable {C : Type*} [Field C] [Algebra C K]

/-- A coefficient functional extends from the algebraically independent polynomial subspace
to the whole extension field, linearly over its coefficient field. -/
theorem exists_coeff_extract {r : ℕ} (a : Fin r → K)
    (ha : AlgebraicIndependent C a) (d : Fin r →₀ ℕ) :
    ∃ E : K →ₗ[C] K, ∀ p : MvPolynomial (Fin r) C,
      E (MvPolynomial.aeval a p) = algebraMap C K (p.coeff d) := by
  let f : MvPolynomial (Fin r) C →ₗ[C] K := (MvPolynomial.aeval a).toLinearMap
  have hi : Function.Injective f := ha
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let c : MvPolynomial (Fin r) C →ₗ[C] C :=
    { toFun := fun p => p.coeff d
      map_add' := by intros; rfl
      map_smul' := fun c p => MvPolynomial.coeff_smul d c p }
  let E : K →ₗ[C] K := (Algebra.ofId C K).toLinearMap.comp (c.comp g)
  refine ⟨E, ?_⟩
  intro p
  have hgp : g (f p) = p := DFunLike.congr_fun hg p
  change algebraMap C K (c (g (f p))) = algebraMap C K (p.coeff d)
  rw [hgp]
  rfl

/-- The top coefficient extractor on degree-at-most-s row monomials. -/
theorem exists_top_extract {r s : ℕ} (a : Fin r → K)
    (ha : AlgebraicIndependent C a) :
    ∃ E : K →ₗ[C] K, ∀ c : C, ∀ e : Fin r → Fin (s+1),
      E (algebraMap C K c * ∏ i, a i ^ (e i : ℕ)) =
      if (∀ i, (e i : ℕ) = s) then algebraMap C K c else 0 := by
  classical
  let d : Fin r →₀ ℕ := Finsupp.indicator Finset.univ (fun _ _ => s)
  obtain ⟨E, hE⟩ := exists_coeff_extract a ha d
  refine ⟨E, ?_⟩
  intro c e
  let p : MvPolynomial (Fin r) C :=
    MvPolynomial.C c * ∏ i, MvPolynomial.X i ^ (e i : ℕ)
  have hp : MvPolynomial.aeval a p = algebraMap C K c * ∏ i, a i ^ (e i : ℕ) := by
    simp [p, map_prod]
  rw [← hp, hE]
  simp only [p, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_prod_X_pow]
  have hd : d = Finsupp.indicator Finset.univ (fun i _ => (e i : ℕ)) ↔
      ∀ i, (e i : ℕ) = s := by
    constructor
    · intro h i
      have hh := DFunLike.congr_fun h i
      simpa [d, Finsupp.indicator_apply, eq_comm] using hh
    · intro h
      ext i
      simp [d, Finsupp.indicator_apply, h]
  rw [if_congr hd rfl rfl]
  split <;> simp_all

end CoefficientExtraction

section MapFeatures
variable {E : Type*} [Field E]

lemma rootPoly_map {s : ℕ} (f : K →+* E) (b : Fin s → K) :
    (rootPoly b).map f = rootPoly (fun j => f (b j)) := by
  unfold rootPoly
  rw [Polynomial.map_prod]
  simp [Polynomial.map_sub]

lemma colFeature_map {r s : ℕ} (f : K →+* E) (b : Fin s → K)
    (w : Sym (Fin (s+1)) r) :
    f (colFeature b w) = colFeature (fun j => f (b j)) w := by
  unfold colFeature
  rw [← Multiset.prod_hom _ f, Multiset.map_map]
  congr 1
  apply congrArg (fun f => w.val.map f)
  funext e
  exact (Polynomial.coeff_map f e).symm.trans (congrArg (fun p => p.coeff e) (rootPoly_map f b))

end MapFeatures

section RootExtraction
variable {C : Type*} [Field C] [Algebra C K]

/-- The same row functional extracts every polynomial cross resultant with column roots in C. -/
theorem exists_resultant_extract {r s : ℕ} (a : Fin r → K)
    (ha : AlgebraicIndependent C a) :
    ∃ E : K →ₗ[C] K, ∀ (c : C) (b : Fin s → C),
      E (algebraMap C K c * ∏ i, ∏ j, (a i - algebraMap C K (b j))) =
        algebraMap C K c := by
  classical
  obtain ⟨E, hE⟩ := exists_top_extract (s := s) a ha
  refine ⟨E, ?_⟩
  intro c b
  have hp : ∏ i, ∏ j, (a i - algebraMap C K (b j)) =
      ∑ e : Fin r → Fin (s+1),
        algebraMap C K (∏ i, (rootPoly b).coeff (e i)) * ∏ i, a i ^ (e i : ℕ) := by
    simp_rw [rootPoly_eval]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    simp_rw [Finset.prod_mul_distrib, map_prod]
    apply Finset.sum_congr rfl
    intro e _
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    exact (congrArg (fun p => p.coeff (e i)) (rootPoly_map (algebraMap C K) b)).symm.trans
      (Polynomial.coeff_map _ _)
  rw [hp, Finset.mul_sum]
  simp_rw [← mul_assoc, ← map_mul, map_sum, hE]
  let top : Fin r → Fin (s+1) := fun _ => ⟨s, by omega⟩
  rw [Finset.sum_eq_single top]
  · simp [rootPoly_coeff_top, top]
  · intro e _ he
    have hn : ¬∀ i, (e i : ℕ) = s := by
      intro h
      apply he
      funext i
      apply Fin.ext
      exact h i
    simp [hn]
  · simp

end RootExtraction

section RowField
variable {F L : Type*} [Field F] [Algebra F K]
variable {r s : ℕ}

/-- Coefficients containing precisely the variables outside a row support. -/
noncomputable def rowField (t : L → K) (a : Fin r → L) : IntermediateField F K :=
  IntermediateField.adjoin F (t '' (Set.range a)ᶜ)

/-- The variables of the labels of a row are algebraically independent over the field generated by
the other variables. -/
lemma rowField_independent (t : L → K) (ht : AlgebraicIndependent F t)
    (a : Fin r → L) (ha : Function.Injective a) :
    AlgebraicIndependent (rowField (F:=F) t a) (fun i => t (a i)) := by
  have hi := ht.adjoin_of_disjoint (s := (Set.range a)ᶜ) (t := Set.range a)
    (by exact Set.disjoint_left.mpr (fun _ h1 h2 => h1 h2))
  have hj := (IntermediateField.algebraicIndependent_adjoin_iff (F:=F)
    (E:=K) (s := t '' (Set.range a)ᶜ)).mpr hi
  let a' : Fin r → Set.range a := fun i => ⟨a i, ⟨i,rfl⟩⟩
  have ha' : Function.Injective a' := fun i j h => ha (congrArg Subtype.val h)
  exact hj.comp a' ha'

lemma rowField_contains_base (t : L → K) (a : Fin r → L) (c : F) :
    algebraMap F K c ∈ rowField (F:=F) t a :=
  IntermediateField.algebraMap_mem _ _

lemma rowField_contains_col (t : L → K) (a : Fin r → L) (b : Fin s → L)
    (hab : ∀ i j, a i ≠ b j) (j : Fin s) :
    t (b j) ∈ rowField (F:=F) t a := by
  apply IntermediateField.subset_adjoin
  refine ⟨b j, ?_, rfl⟩
  intro h
  obtain ⟨i, hi⟩ := h
  exact hab i j hi

lemma rowField_contains_feature (t : L → K) (a : Fin r → L) (b : Fin s → L)
    (hab : ∀ i j, a i ≠ b j) (w : Sym (Fin (s+1)) r) :
    colFeature (fun j => t (b j)) w ∈ rowField (F:=F) t a := by
  let S := rowField (F:=F) t a
  let b' : Fin s → S := fun j => ⟨t (b j), rowField_contains_col t a b hab j⟩
  have h := colFeature_map (algebraMap S K) b' w
  change ((colFeature b' w : S) : K) = colFeature (fun j => t (b j)) w at h
  rw [← h]
  exact (colFeature b' w).2

end RowField

section MatrixCompletion
variable {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι]

/-- A common finite expansion of the rows, together with row-dependent additive
extraction maps that commute with observed column factors, gives a low rank completion. -/
theorem rank_completion_from_expansion
    (X Y : Matrix m n K) (obs : m → n → Prop)
    (a : m → ι → K) (g : m → ι → n → K)
    (extract : m → K →+ K)
    (hY : ∀ r y, Y r y = ∑ j, a r j * g r j y)
    (hExtract : ∀ x y, obs x y → extract x (Y x y) = X x y)
    (hPull : ∀ x y, obs x y → ∀ r j c,
      extract x (c * g r j y) = extract x c * g r j y) :
    ∃ Z : Matrix m n K, (∀ x y, obs x y → Z x y = X x y) ∧
      Z.rank ≤ Fintype.card ι * Y.rank := by
  classical
  obtain ⟨f, hf, hspan, _⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq K (Set.range Y.row)
  have hrk : Module.finrank K (Submodule.span K (Set.range Y.row)) = Y.rank :=
    (Matrix.rank_eq_finrank_span_row Y).symm
  choose p hp using hf
  have hrows (x : m) : ∃ c : Fin (Module.finrank K (Submodule.span K (Set.range Y.row))) → K,
      ∑ r, c r • f r = Y.row x := by
    apply (Submodule.mem_span_range_iff_exists_fun K).mp
    rw [hspan]
    exact Submodule.subset_span ⟨x, rfl⟩
  choose u hu using hrows
  have hu' (x : m) (y : n) : Y x y = ∑ r, u x r * Y (p r) y := by
    have hh := congrFun (hu x) y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hh
    calc
      Y x y = ∑ r, u x r * f r y := hh.symm
      _ = ∑ r, u x r * Y (p r) y := by
        apply Finset.sum_congr rfl
        intro r _
        exact congrArg (u x r * ·) (congrFun (hp r).symm y)
  let L : Matrix m (Fin (Module.finrank K (Submodule.span K (Set.range Y.row))) × ι) K :=
    fun x rj => extract x (u x rj.1 * a (p rj.1) rj.2)
  let R : Matrix (Fin (Module.finrank K (Submodule.span K (Set.range Y.row))) × ι) n K :=
    fun rj y => g (p rj.1) rj.2 y
  refine ⟨L * R, ?_, ?_⟩
  · intro x y hxy
    rw [Matrix.mul_apply, Fintype.sum_prod_type, ← hExtract x y hxy, hu' x y]
    simp only [map_sum, hY, Finset.mul_sum, L, R]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc, hPull x y hxy]
  · calc
      (L * R).rank ≤ L.rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card (Fin (Module.finrank K (Submodule.span K (Set.range Y.row))) × ι) :=
        Matrix.rank_le_card_width _
      _ = Fintype.card ι * Y.rank := by simp [hrk, Nat.mul_comm]

end MatrixCompletion

section ResultantCompletion
variable {F L m n : Type*} [Field F] [Algebra F K] [Fintype m] [Fintype n]
variable {r s : ℕ}

/-- The masked matrix, with zeros automatically at intersecting supports. -/
noncomputable def masked (X : Matrix m n F) (t : L → K)
    (a : m → Fin r → L) (b : n → Fin s → L) : Matrix m n K :=
  fun x y => algebraMap F K (X x y) * ∏ i, ∏ j, (t (a x i) - t (b y j))

/-- Exact binomial-factor completion for an arbitrary algebraically independent family.
No assumption on characteristic. The unobserved entries of X are irrelevant. -/
theorem subset_resultant_completion (X : Matrix m n F) (t : L → K)
    (a : m → Fin r → L) (b : n → Fin s → L)
    (ha : ∀ x, Function.Injective (a x)) (ht : AlgebraicIndependent F t) :
    ∃ Z : Matrix m n K,
      (∀ x y, (∀ i j, a x i ≠ b y j) → Z x y = algebraMap F K (X x y)) ∧
      Z.rank ≤ (r+s).choose r * (masked X t a b).rank := by
  classical
  have h : ∀ x, ∃ E : K →ₗ[rowField (F:=F) t (a x)] K,
      ∀ c : rowField (F:=F) t (a x), ∀ b' : Fin s → rowField (F:=F) t (a x),
      E (algebraMap _ K c * ∏ i, ∏ j, (t (a x i) - algebraMap _ K (b' j))) =
        algebraMap _ K c := fun x =>
    exists_resultant_extract _ (rowField_independent t ht (a x) (ha x))
  choose E hE using h
  let aa : m → Sym (Fin (s+1)) r → K := fun x w => rowFeature (fun i => t (a x i)) w
  let gg : m → Sym (Fin (s+1)) r → n → K :=
    fun x w y => algebraMap F K (X x y) * colFeature (fun j => t (b y j)) w
  have hY : ∀ x y, masked X t a b x y = ∑ w, aa x w * gg x w y := by
    intro x y
    unfold masked
    rw [resultant_expansion, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    unfold aa gg
    ring
  have hExtract : ∀ x y, (∀ i j, a x i ≠ b y j) →
    E x (masked X t a b x y) = algebraMap F K (X x y) := by
    intro x y hxy
    let S := rowField (F:=F) t (a x)
    let c : S := ⟨algebraMap F K (X x y), rowField_contains_base t (a x) _⟩
    let b' : Fin s → S := fun j => ⟨t (b y j), rowField_contains_col t (a x) (b y) hxy j⟩
    exact hE x c b'
  have hPull : ∀ x y, (∀ i j, a x i ≠ b y j) → ∀ ρ w c,
      E x (c * gg ρ w y) = E x c * gg ρ w y := by
    intro x y hxy ρ w c
    let S := rowField (F:=F) t (a x)
    have hg : gg ρ w y ∈ S :=
      S.mul_mem (rowField_contains_base t (a x) _) (rowField_contains_feature t (a x) (b y) hxy w)
    let d : S := ⟨gg ρ w y, hg⟩
    have hh := (E x).map_smul d c
    change E x (d • c) = d • E x c at hh
    simpa [Algebra.smul_def, d, mul_comm] using hh
  obtain ⟨Z, hZ, hr⟩ := rank_completion_from_expansion
    (fun x y => algebraMap F K (X x y)) (masked X t a b)
    (fun x y => ∀ i j, a x i ≠ b y j) aa gg
    (fun x => (E x).toAddMonoidHom) hY hExtract hPull
  exact ⟨Z, hZ, by simpa only [feature_card] using hr⟩

end ResultantCompletion

section RankBounds
variable {I J W : Type*} [Fintype I] [Fintype J] [Fintype W]

omit [Fintype I] in
/-- Rank subadditivity. -/
theorem rank_add_le (M N : Matrix I J K) :
    (M + N).rank ≤ M.rank + N.rank := by
  rw [Matrix.rank, Matrix.mulVecLin_add]
  have h := Submodule.finrank_mono (LinearMap.range_add_le M.mulVecLin N.mulVecLin)
  have h' := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range M.mulVecLin) (LinearMap.range N.mulVecLin)
  unfold Matrix.rank
  omega

omit [Fintype I] [Fintype W] in
/-- The rank of a finite sum is at most the sum of the ranks. -/
theorem rank_sum_le (S : Finset W) (M : W → Matrix I J K) :
    (∑ w ∈ S, M w).rank ≤ ∑ w ∈ S, (M w).rank := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (rank_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Any separated expansion of a pointwise mask gives its dictionary-size rank bound. -/
theorem rank_hadamard_expansion (M : Matrix I J K) (u : I → W → K) (v : J → W → K) :
    Matrix.rank (fun x y => M x y * ∑ w, u x w * v y w : Matrix I J K)
        ≤ Fintype.card W * M.rank := by
  classical
  let N : W → Matrix I J K := fun w =>
    Matrix.diagonal (fun x => u x w) * M * Matrix.diagonal (fun y => v y w)
  have hN : (fun x y => M x y * ∑ w, u x w * v y w : Matrix I J K) = ∑ w, N w := by
    ext x y
    rw [Matrix.sum_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    simp [N, Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  rw [hN]
  calc
    _ ≤ ∑ w, (N w).rank := rank_sum_le _ _
    _ ≤ ∑ _w : W, M.rank := by
      apply Finset.sum_le_sum
      intro w _
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    _ = _ := by simp

end RankBounds

section MaskedRankBound
variable {F L m n : Type*} [Field F] [Algebra F K] [Fintype m] [Fintype n]
variable {r s : ℕ}

omit [Fintype m] [Fintype n] in
/-- Overlapping supports force a zero mask, so the mask ignores unspecified values. -/
lemma masked_eq_weighted_completion (X : Matrix m n F) (Z : Matrix m n K)
    (t : L → K) (a : m → Fin r → L) (b : n → Fin s → L)
    (hZ : ∀ x y, (∀ i j, a x i ≠ b y j) → Z x y = algebraMap F K (X x y)) :
    masked X t a b =
      (fun x y => Z x y * ∏ i, ∏ j, (t (a x i) - t (b y j)) : Matrix m n K) := by
  classical
  ext x y
  by_cases h : ∀ i j, a x i ≠ b y j
  · exact congrArg (fun c => c * ∏ i, ∏ j, (t (a x i) - t (b y j))) (hZ x y h).symm
  · push Not at h
    obtain ⟨i,j,hij⟩ := h
    have hh : ∏ i', ∏ j', (t (a x i') - t (b y j')) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [hij]
    simp [masked, hh]

/-- The other direction of the exact binomial-factor rank comparison. This does not require
injectivity of any support map or algebraic independence. -/
theorem masked_rank_le_of_completion (X : Matrix m n F) (Z : Matrix m n K)
    (t : L → K) (a : m → Fin r → L) (b : n → Fin s → L)
    (hZ : ∀ x y, (∀ i j, a x i ≠ b y j) → Z x y = algebraMap F K (X x y)) :
    (masked X t a b).rank ≤ (r+s).choose r * Z.rank := by
  rw [masked_eq_weighted_completion X Z t a b hZ]
  simp_rw [resultant_expansion]
  simpa only [feature_card] using rank_hadamard_expansion Z
    (fun x w => rowFeature (fun i => t (a x i)) w)
    (fun y w => colFeature (fun j => t (b y j)) w)

end MaskedRankBound

section Canonical
variable (F L : Type*) [Field F]
/-- The field of rational functions in one variable for every label. -/
abbrev GenericField := FractionRing (MvPolynomial L F)

/-- The variable of a label in the field of rational functions. -/
noncomputable def genericVar (l : L) : GenericField F L :=
  algebraMap (MvPolynomial L F) (GenericField F L) (MvPolynomial.X l)

/-- The variables of the field of rational functions are algebraically independent. -/
lemma genericVar_independent : AlgebraicIndependent F (genericVar F L) :=
  (MvPolynomial.algebraicIndependent_X L F).map'
    (f := IsScalarTower.toAlgHom F (MvPolynomial L F) (GenericField F L))
    (IsFractionRing.injective (MvPolynomial L F) (GenericField F L))

variable {m n : Type*} [Fintype m] [Fintype n]
variable {r s : ℕ}

/-- The completion theorem in the canonical rational function extension. -/
theorem subset_resultant_completion_generic (X : Matrix m n F)
    (a : m → Fin r → L) (b : n → Fin s → L)
    (ha : ∀ x, Function.Injective (a x)) :
    ∃ Z : Matrix m n (GenericField F L),
      (∀ x y, (∀ i j, a x i ≠ b y j) →
        Z x y = algebraMap F (GenericField F L) (X x y)) ∧
      Z.rank ≤ (r+s).choose r * (masked X (genericVar F L) a b).rank :=
  subset_resultant_completion X _ a b ha (genericVar_independent F L)

end Canonical

section ScalarExtension

lemma rank_identity_zero_blocks {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] :
    (Matrix.fromBlocks (1 : Matrix A A K) 0 0 (0 : Matrix B B K)).rank =
      Fintype.card A := by
  classical
  let D := Matrix.fromBlocks (1 : Matrix A A K) 0 0 (0 : Matrix B B K)
  change D.rank = _
  apply le_antisymm
  · have ht : Function.support D.row ⊆
        (Finset.univ.map Function.Embedding.inl : Finset (A ⊕ B)) := by
      intro x hx
      cases x with
      | inl a => simp
      | inr b =>
        exfalso
        apply hx
        funext y
        cases y <;> simp [D, Matrix.row]
    simpa using Matrix.rank_le_card_of_support_subset D _ ht
  · have hD : D.submatrix Sum.inl Sum.inl = (1 : Matrix A A K) := by
      ext a b
      simp [D]
    simpa only [hD, Matrix.rank_one] using Matrix.rank_submatrix_le D Sum.inl Sum.inl

/-- Scalar extension along a field homomorphism preserves square-matrix rank.
The proof uses rank normal form, so no separability assumption is necessary. -/
theorem square_rank_map {F : Type*} [Field F] {A : Type*} [Fintype A]
    [DecidableEq A] (f : F →+* K) (X : Matrix A A F) :
    (X.map f).rank = X.rank := by
  classical
  obtain ⟨V, U, e, hV, hU, hform⟩ := Matrix.exists_rank_normal_form X
  let D := Matrix.fromBlocks (1 : Matrix (Fin X.rank) (Fin X.rank) K)
      0 0 (0 : Matrix (Fin (Fintype.card A - X.rank)) (Fin (Fintype.card A - X.rank)) K)
  let D₀ := Matrix.fromBlocks (1 : Matrix (Fin X.rank) (Fin X.rank) F)
      0 0 (0 : Matrix (Fin (Fintype.card A - X.rank)) (Fin (Fintype.card A - X.rank)) F)
  change V * X * U = D₀.submatrix e e at hform
  have hmap : (D₀.submatrix e e).map f = D.submatrix e e := by
    ext i j
    cases hi : e i <;> cases hj : e j <;>
      simp [hi, hj, D, D₀, Matrix.one_apply, apply_ite]
  have hform' := congrArg (fun M : Matrix A A F => M.map f) hform
  simp only [Matrix.map_mul, hmap] at hform'
  have hVdet : IsUnit (V.map f).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det V).mp hV).map f
  have hUdet : IsUnit (U.map f).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det U).mp hU).map f
  calc
    (X.map f).rank = (V.map f * X.map f).rank :=
      (Matrix.rank_mul_eq_right_of_isUnit_det _ _ hVdet).symm
    _ = (V.map f * X.map f * U.map f).rank :=
      (Matrix.rank_mul_eq_left_of_isUnit_det _ _ hUdet).symm
    _ = (D.submatrix e e).rank := congrArg Matrix.rank hform'
    _ = D.rank := Matrix.rank_reindex e.symm e.symm D
    _ = X.rank := by simp [D, rank_identity_zero_blocks]

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Padding a rectangular matrix with zero rows and columns preserves rank. -/
def padded (X : Matrix m n K) : Matrix (m ⊕ n) (m ⊕ n) K :=
    Matrix.fromBlocks (0 : Matrix m m K) X 0 0

lemma padded_rank (X : Matrix m n K) : (padded X).rank = X.rank := by
  classical
  apply le_antisymm
  · let A : Matrix (m ⊕ n) m K := fun x y =>
      match x with
      | Sum.inl i => (1 : Matrix m m K) i y
      | Sum.inr _ => 0
    let B : Matrix n (m ⊕ n) K := fun x y =>
      match y with
      | Sum.inl _ => 0
      | Sum.inr j => (1 : Matrix n n K) x j
    have h : padded X = A * X * B := by
      ext x y
      rw [Matrix.mul_apply]
      simp_rw [Matrix.mul_apply]
      cases x <;> cases y <;> simp [padded, A, B, Matrix.one_apply]
    rw [h]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · have h : (padded X).submatrix Sum.inl Sum.inr = X := by ext; simp [padded]
    simpa only [h] using Matrix.rank_submatrix_le (padded X) Sum.inl Sum.inr

omit [Fintype m] [Fintype n] in
lemma padded_map {F : Type*} [Field F] (f : F →+* K) (X : Matrix m n F) :
    (padded X).map f = padded (X.map f) := by
  ext x y
  cases x <;> cases y <;> simp [padded]

/-- Scalar extension along any field homomorphism preserves arbitrary rectangular matrix rank. -/
theorem rank_map {F : Type*} [Field F] (f : F →+* K) (X : Matrix m n F) :
    (X.map f).rank = X.rank := by
  classical
  have h := square_rank_map f (padded X)
  rw [padded_map, padded_rank, padded_rank] at h
  exact h

end ScalarExtension

section ArbitraryExtension
variable {F E L : Type*} [Field F] [Field E]

/-- Extend a field homomorphism coefficientwise to the rational function fields. -/
noncomputable def genericMap (f : F →+* E) :
    GenericField F L →+* GenericField E L :=
  IsFractionRing.lift
    (g := (algebraMap (MvPolynomial L E) (GenericField E L)).comp (MvPolynomial.map f))
    ((IsFractionRing.injective (MvPolynomial L E) (GenericField E L)).comp
      (MvPolynomial.map_injective f f.injective))

lemma genericMap_var (f : F →+* E) (l : L) :
    genericMap f (genericVar F L l) = genericVar E L l := by
  unfold genericMap genericVar
  rw [IsFractionRing.lift_algebraMap]
  simp

lemma genericMap_base (f : F →+* E) (c : F) :
    genericMap (L:=L) f (algebraMap F (GenericField F L) c) =
      algebraMap E (GenericField E L) (f c) := by
  rw [IsScalarTower.algebraMap_apply F (MvPolynomial L F) (GenericField F L),
    IsScalarTower.algebraMap_apply E (MvPolynomial L E) (GenericField E L),
    MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
  unfold genericMap
  rw [IsFractionRing.lift_algebraMap]
  simp

variable {m n : Type*} [Fintype m] [Fintype n] {r s : ℕ}

omit [Fintype m] [Fintype n] in
lemma generic_mask_map (f : F →+* E) (X : Matrix m n F)
    (a : m → Fin r → L) (b : n → Fin s → L) :
    (masked X (genericVar F L) a b).map (genericMap f) =
      masked (X.map f) (genericVar E L) a b := by
  ext x y
  simp [masked, map_prod, map_sub, genericMap_var, genericMap_base]

/-- The canonical masked rank is independent of coefficient-field extension. -/
theorem generic_mask_rank_map (f : F →+* E) (X : Matrix m n F)
    (a : m → Fin r → L) (b : n → Fin s → L) :
    (masked (X.map f) (genericVar E L) a b).rank =
      (masked X (genericVar F L) a b).rank := by
  rw [← generic_mask_map, rank_map]

/-- Lower bound on the rank of *every* compatible completion over *any* extension field. -/
theorem generic_mask_rank_le_of_any_completion (f : F →+* E)
    (X : Matrix m n F) (Z : Matrix m n E)
    (a : m → Fin r → L) (b : n → Fin s → L)
    (hZ : ∀ x y, (∀ i j, a x i ≠ b y j) → Z x y = f (X x y)) :
    (masked X (genericVar F L) a b).rank ≤ (r+s).choose r * Z.rank := by
  have h : ∀ x y, (∀ i j, a x i ≠ b y j) →
      Z.map (algebraMap E (GenericField E L)) x y =
        algebraMap E (GenericField E L) ((X.map f) x y) := by
    intro x y hxy
    simp only [Matrix.map_apply, hZ x y hxy]
  have hh := masked_rank_le_of_completion (X.map f)
    (Z.map (algebraMap E (GenericField E L))) (genericVar E L) a b h
  rwa [generic_mask_rank_map, rank_map] at hh

end ArbitraryExtension

end TopComb.DisjointRank
