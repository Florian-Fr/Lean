module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.FieldTheory.MvRatFunc.Rank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic

/-!
# Generic completion of commutator-weighted matrices

Let `X` be a matrix with rows and columns indexed by `I → L` over a field `F`, with `I` and `L`
finite. Over the field `K = F(t_{i,a}, s_i)` of rational functions in one variable for every
coordinate and label and one fresh variable for every coordinate, let `W` be the matrix with
entries `X x y * ∏ i, (t_{i, x i} - t_{i, y i})`.

* `TopComb.Heawood.GenericCompletion.generic_rank_completion`: there is a matrix `Z` over `K`
  that agrees with `X` at all pairs `x, y` with `x i ≠ y i` for every `i`, and has
  `rank Z ≤ 2 ^ |I| * rank W`.
* `TopComb.Heawood.GenericCompletion.rank_completion_of_swaps`: the same bound over any field,
  given field endomorphisms that replace one variable by a fresh value.
* `TopComb.Heawood.GenericCompletion.square_rank_map`: a field homomorphism does not change the
  rank of a square matrix.
* `TopComb.Heawood.GenericCompletion.genericField_char_two`: `K` has characteristic two if `F`
  has.

The proof uses divided differences and a factorization through the span of the rows.
-/

@[expose] public section

open scoped BigOperators
open Matrix

namespace TopComb.Heawood.GenericCompletion
universe u v w z
variable {K : Type u} [Field K]
variable {m : Type v} {n : Type w} [Fintype m] [Fintype n]
variable {ι : Type z} [Fintype ι]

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

/-- Divided difference for a substitution fixing the desired column factors. -/
def dividedDiff (σ : K →+* K) (a b : K) : K →+ K where
  toFun z := (z - σ z) / (a - b)
  map_zero' := by simp
  map_add' x y := by
    simp only [map_add, ← add_div]
    congr 1
    ring

lemma dividedDiff_mul_fixed (σ : K →+* K) (a b z c : K)
    (hc : σ c = c) :
    dividedDiff σ a b (z * c) = dividedDiff σ a b z * c := by
  change (z * c - σ (z * c)) / (a - b) = (z - σ z) / (a - b) * c
  rw [map_mul, hc, ← sub_mul, div_mul_eq_mul_div]

lemma dividedDiff_extract (σ : K →+* K) (a b q : K)
    (ha : σ a = b) (hq : σ q = q) (hab : a ≠ b) :
    dividedDiff σ a b (a - q) = 1 := by
  change ((a - q) - σ (a - q)) / (a - b) = 1
  rw [map_sub, ha, hq]
  have he : (a - q) - (b - q) = a - b := by ring
  rw [he, div_self (sub_ne_zero.mpr hab)]

/-- A finite list of divided differences, applied in the listed order. -/
def listExtract {I : Type*} (σ : I → K →+* K) (a b : I → K) :
    List I → K →+ K
  | [] => AddMonoidHom.id K
  | i :: l => (listExtract σ a b l).comp (dividedDiff (σ i) (a i) (b i))

lemma listExtract_pull {I : Type*} (σ : I → K →+* K) (a b : I → K)
    (l : List I) (z c : K) (hc : ∀ i ∈ l, σ i c = c) :
    listExtract σ a b l (z * c) = listExtract σ a b l z * c := by
  induction l generalizing z with
  | nil => rfl
  | cons i l ih =>
    change listExtract σ a b l
        (dividedDiff (σ i) (a i) (b i) (z * c)) =
      listExtract σ a b l (dividedDiff (σ i) (a i) (b i) z) * c
    rw [dividedDiff_mul_fixed _ _ _ _ _ (hc i (by simp))]
    exact ih _ (fun j hj => hc j (by simp [hj]))

lemma listExtract_extract_product {I : Type*} (σ : I → K →+* K)
    (a b d : I → K) (l : List I) (hl : l.Nodup) (c : K)
    (hc : ∀ i, σ i c = c)
    (hd : ∀ i, dividedDiff (σ i) (a i) (b i) (d i) = 1)
    (hfix : ∀ i j, i ≠ j → σ i (d j) = d j) :
    listExtract σ a b l (c * (l.map d).prod) = c := by
  induction l with
  | nil => simp [listExtract]
  | cons i l ih =>
    obtain ⟨hi, hl'⟩ := List.nodup_cons.mp hl
    have hfixprod : σ i (c * (l.map d).prod) = c * (l.map d).prod := by
      rw [map_mul, hc, map_list_prod, List.map_map]
      congr 1
      apply congrArg List.prod
      apply List.map_congr_left
      intro j hj
      exact hfix i j (by intro he; subst j; exact hi hj)
    change listExtract σ a b l
       (dividedDiff (σ i) (a i) (b i) (c * (d i * (l.map d).prod))) = c
    rw [show c * (d i * (l.map d).prod) = d i * (c * (l.map d).prod) by ring]
    rw [dividedDiff_mul_fixed _ _ _ _ _ hfixprod, hd, one_mul]
    exact ih hl'

section Swaps
variable {F : Type*} [Field F]
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]

/-- Entrywise product of the coordinate commutator factors. -/
def weighted (f : F →+* K) (X : Matrix (I → L) (I → L) F)
    (t : I → L → K) : Matrix (I → L) (I → L) K :=
  fun x y => f (X x y) * ∏ i, (t i (x i) - t i (y i))

/-- Completion bound when a row-dependent substitution sends the selected
variable to a fresh value, fixes the coefficient field, and fixes all the
other variables. The substitutions need only be field endomorphisms. -/
theorem rank_completion_of_swaps
    (f : F →+* K) (X : Matrix (I → L) (I → L) F)
    (t : I → L → K) (s : I → K) (σ : (I → L) → I → K →+* K)
    (hsub : ∀ x i, σ x i (t i (x i)) = s i)
    (hne : ∀ (x : I → L) i, t i (x i) ≠ s i)
    (hfix : ∀ (x : I → L) i j a, i ≠ j ∨ a ≠ x i → σ x i (t j a) = t j a)
    (hbase : ∀ x i c, σ x i (f c) = f c) :
    ∃ Z : Matrix (I → L) (I → L) K,
      (∀ x y, (∀ i, x i ≠ y i) → Z x y = f (X x y)) ∧
      Z.rank ≤ 2 ^ Fintype.card I * (weighted f X t).rank := by
  classical
  let l : List I := (Finset.univ : Finset I).toList
  let E : (I → L) → K →+ K :=
    fun x => listExtract (σ x) (fun i => t i (x i)) s l
  let a : (I → L) → Finset I → K :=
    fun r J => (-1) ^ J.card * ∏ i ∈ Finset.univ \ J, t i (r i)
  let g : (I → L) → Finset I → (I → L) → K :=
    fun r J y => f (X r y) * ∏ i ∈ J, t i (y i)
  have hY : ∀ r y, weighted f X t r y = ∑ J, a r J * g r J y := by
    intro r y
    unfold weighted
    rw [Finset.prod_sub, Finset.powerset_univ, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro J _
    dsimp [a, g]
    ring
  have hE : ∀ x y, (∀ i, x i ≠ y i) → E x (weighted f X t x y) = f (X x y) := by
    intro x y hxy
    have hp : ∏ i, (t i (x i) - t i (y i)) =
        (l.map (fun i => t i (x i) - t i (y i))).prod := by
      have hh := List.prod_toFinset (fun i => t i (x i) - t i (y i))
        (Finset.nodup_toList (Finset.univ : Finset I))
      simpa only [l, Finset.toList_toFinset] using hh
    change E x (f (X x y) * ∏ i, (t i (x i) - t i (y i))) = f (X x y)
    rw [hp]
    exact listExtract_extract_product (σ x) (fun i => t i (x i)) s
      (fun i => t i (x i) - t i (y i)) l
      (Finset.nodup_toList _) (f (X x y))
      (fun i => hbase x i _)
      (fun i => dividedDiff_extract _ _ _ _ (hsub x i)
        (hfix x i i _ (Or.inr (hxy i).symm)) (hne x i))
      (fun i j hij => by rw [map_sub, hfix x i j _ (Or.inl hij),
        hfix x i j _ (Or.inl hij)])
  have hP : ∀ x y, (∀ i, x i ≠ y i) → ∀ r J c,
      E x (c * g r J y) = E x c * g r J y := by
    intro x y hxy r J c
    apply listExtract_pull
    intro i _
    dsimp [g]
    rw [map_mul, hbase, map_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    by_cases h : i = j
    · subst j
      exact hfix x i i _ (Or.inr (hxy i).symm)
    · exact hfix x i j _ (Or.inl h)
  obtain ⟨Z, hZ, hR⟩ := rank_completion_from_expansion
    (fun x y => f (X x y)) (weighted f X t) (fun x y => ∀ i, x i ≠ y i)
    a g E hY hE hP
  exact ⟨Z, hZ, by simpa only [Fintype.card_finset] using hR⟩

end Swaps

section RationalFunction
variable (F : Type*) [Field F] (I L : Type*)

/-- The polynomial ring in one variable for every coordinate and label, and one fresh variable for
every coordinate. -/
abbrev GenericPoly := MvPolynomial (I × Option L) F
/-- The field of rational functions in the variables of `GenericPoly`. -/
abbrev GenericField := FractionRing (GenericPoly F I L)

/-- The coefficient field inside the rational function field. -/
noncomputable def genericEmbed : F →+* GenericField F I L :=
  (algebraMap (GenericPoly F I L) (GenericField F I L)).comp MvPolynomial.C

/-- The variables indexed by coordinate and label, plus one fresh variable
for each coordinate (the label none). -/
noncomputable def genericVar (p : I × Option L) : GenericField F I L :=
  algebraMap (GenericPoly F I L) (GenericField F I L) (MvPolynomial.X p)

lemma genericVar_injective : Function.Injective (genericVar F I L) := by
  intro p q h
  exact MvPolynomial.X_injective
    (IsFractionRing.injective (GenericPoly F I L) (GenericField F I L) h)

/-- The automorphism of the field of rational functions given by a permutation of the variables. -/
noncomputable def genericRename (e : (I × Option L) ≃ (I × Option L)) :
    GenericField F I L →+* GenericField F I L :=
  IsFractionRing.lift
    (g := (algebraMap (GenericPoly F I L) (GenericField F I L)).comp
      (MvPolynomial.renameEquiv F e).toRingHom)
    ((IsFractionRing.injective (GenericPoly F I L) (GenericField F I L)).comp
      (MvPolynomial.renameEquiv F e).injective)

lemma genericRename_var (e : (I × Option L) ≃ (I × Option L)) (p : I × Option L) :
    genericRename F I L e (genericVar F I L p) = genericVar F I L (e p) := by
  unfold genericRename genericVar
  rw [IsFractionRing.lift_algebraMap]
  change algebraMap (GenericPoly F I L) (GenericField F I L)
    ((MvPolynomial.renameEquiv F e) (MvPolynomial.X p)) =
    algebraMap (GenericPoly F I L) (GenericField F I L) (MvPolynomial.X (e p))
  rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]

lemma genericRename_embed (e : (I × Option L) ≃ (I × Option L)) (c : F) :
    genericRename F I L e (genericEmbed F I L c) = genericEmbed F I L c := by
  unfold genericRename genericEmbed
  simp only [RingHom.comp_apply]
  rw [IsFractionRing.lift_algebraMap]
  change algebraMap (GenericPoly F I L) (GenericField F I L)
    ((MvPolynomial.renameEquiv F e) (MvPolynomial.C c)) =
    algebraMap (GenericPoly F I L) (GenericField F I L) (MvPolynomial.C c)
  rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C]

/-- Freshened rational-function variables. -/
noncomputable def genericT (i : I) (a : L) : GenericField F I L :=
  genericVar F I L (i, some a)

/-- The fresh variable of a coordinate. -/
noncomputable def genericS (i : I) : GenericField F I L :=
  genericVar F I L (i, none)

variable [Fintype I] [DecidableEq I] [Fintype L]

/-- Generic commutator completion, over the fraction field of the polynomial
ring in the coordinate/label variables and one fresh variable per coordinate.
No restriction on the original field's characteristic is needed. -/
theorem generic_rank_completion (X : Matrix (I → L) (I → L) F) :
    ∃ Z : Matrix (I → L) (I → L) (GenericField F I L),
      (∀ x y, (∀ i, x i ≠ y i) → Z x y = genericEmbed F I L (X x y)) ∧
      Z.rank ≤ 2 ^ Fintype.card I *
        (weighted (genericEmbed F I L) X (genericT F I L)).rank := by
  classical
  let e (x : I → L) (i : I) : (I × Option L) ≃ (I × Option L) :=
    Equiv.swap (i, some (x i)) (i, none)
  let σ (x : I → L) (i : I) := genericRename F I L (e x i)
  refine rank_completion_of_swaps (genericEmbed F I L) X
    (genericT F I L) (genericS F I L) σ ?_ ?_ ?_ ?_
  · intro x i
    simp only [genericT, genericS, σ, genericRename_var, e, Equiv.swap_apply_left]
  · intro x i h
    have hh := genericVar_injective F I L h
    exact Option.some_ne_none _ (congrArg Prod.snd hh)
  · intro x i j a hij
    have h₁ : (j, some a) ≠ (i, some (x i)) := by
      intro hh
      obtain hfst : j = i := congrArg Prod.fst hh
      obtain hsnd : a = x i := Option.some.inj (congrArg Prod.snd hh)
      exact hij.elim (fun h => h hfst.symm) (fun h => h hsnd)
    have h₂ : (j, some a) ≠ (i, none) := by
      intro hh
      exact Option.some_ne_none _ (congrArg Prod.snd hh)
    simp only [genericT, σ, genericRename_var, e, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  · intro x i c
    exact genericRename_embed F I L _ c

omit [Fintype I] [DecidableEq I] [Fintype L] in
/-- The generic completion field stays in characteristic two. -/
theorem genericField_char_two [CharP F 2] : CharP (GenericField F I L) 2 := by
  constructor
  intro n
  rw [← map_natCast (genericEmbed F I L), ← map_zero (genericEmbed F I L)]
  exact (genericEmbed F I L).injective.eq_iff.trans (CharP.cast_eq_zero_iff F 2 n)

end RationalFunction

section FieldExtension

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

end FieldExtension
end TopComb.Heawood.GenericCompletion
