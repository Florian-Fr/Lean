module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Basic
public import TopComb.AlgebraicShifting.GenericShift
public import TopComb.TuranGraphs.Permutations

/-!
# The theorem of Mantel and Turán with domination

Let `X` be the `n × n` matrix whose entries are independent variables over `ℚ`, and let `C_k(X)` be
its compound matrix, whose entries are the `k × k` minors of `X`. A family `F₁` of `k`-subsets of
`{1, …, n}` *dominates* a family `F₂` if the submatrix of `C_k(X)` with the rows in `F₂` and the
columns in `F₁` has rank `|F₂|` (G. Kalai and E. Nevo, *Turán, involution and shifting*,
arXiv:1802.03648). Then `|F₂| ≤ |F₁|`.

* `TopComb.TuranGraphs.Dominates`: domination of families of `k`-subsets of `Fin n`;
* `TopComb.TuranGraphs.dominates_thresholdPairs`: **if every set of three vertices of a graph `G` on
  `{1, …, n}` contains an edge, then `E(G)` dominates the family `B(n)` of the pairs `{a, b}` with
  `a + b ≤ n`** (Theorem 1.3);
* `TopComb.TuranGraphs.thresholdPairs_subset_exteriorShifting`: the exterior shifting of `E(G)` with
  respect to a linear order in which pairs with smaller sums come first contains `B(n)`
  (Theorem 3.1);
* `TopComb.TuranGraphs.card_thresholdPairs`: `B(n)` has as many elements as `T(n)` has edges.

## Main proof

The rank of a matrix of polynomials is at least the rank after the substitution of numbers for the
variables. So it suffices to find vectors `f_1, …, f_n` in `ℚ^V` such that the products `f_a ∧ f_b`
with `a + b ≤ n` are linearly independent in the span of the edges of `G`. This is an induction on
`n`. If `G` is complete, take the standard basis. If `u` and `v` are not adjacent, let
`f_2, …, f_{n-1}` be the vectors for the graph without `u` and `v`, and let `f_1 = e_u + e_v`. Every
other vertex is adjacent to `u` or `v`, and therefore the products `f_1 ∧ f_b` with `b < n` are
linearly independent modulo the other products.
-/

@[expose] public section

open Finset TopComb.AlgebraicShifting

namespace TopComb.TuranGraphs

/-! ### Independent products of vectors -/

section Products

variable {V : Type*}

open Classical in
/-- The product `f ∧ g` in the span of the edges of `G`, as an alternating function on pairs. -/
noncomputable def edgeWedge (G : SimpleGraph V) (f g : V → ℚ) : V × V → ℚ :=
  fun p => if G.Adj p.1 p.2 then f p.1 * g p.2 - f p.2 * g p.1 else 0

/-- The pairs `(a, b)` with `a < b` and `(a + 1) + (b + 1) ≤ n`. -/
def thresholdIndex (n : ℕ) : Finset (ℕ × ℕ) :=
  (range n ×ˢ range n).filter fun p => p.1 < p.2 ∧ p.1 + p.2 + 2 ≤ n

theorem mem_thresholdIndex {n : ℕ} {p : ℕ × ℕ} :
    p ∈ thresholdIndex n ↔ p.1 < p.2 ∧ p.1 + p.2 + 2 ≤ n := by
  rw [thresholdIndex, mem_filter, and_iff_right_iff_imp, mem_product, mem_range, mem_range]
  omega

theorem sum_thresholdIndex_add_two {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ × ℕ → M) :
    ∑ p ∈ thresholdIndex (n + 2), f p =
      ∑ b ∈ range n, f (0, b + 1) + ∑ p ∈ thresholdIndex n, f (p.1 + 1, p.2 + 1) := by
  classical
  rw [← sum_filter_add_sum_filter_not (thresholdIndex (n + 2)) fun p => p.1 = 0]
  congr 1
  · refine sum_bij' (fun p _ => p.2 - 1) (fun b _ => (0, b + 1)) (fun p hp => ?_) (fun b hb => ?_)
      (fun p hp => ?_) (fun b _ => rfl) fun p hp => ?_
    · rw [mem_filter, mem_thresholdIndex] at hp
      rw [mem_range]
      omega
    · rw [mem_range] at hb
      rw [mem_filter, mem_thresholdIndex]
      exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, rfl⟩
    · rw [mem_filter, mem_thresholdIndex] at hp
      exact Prod.ext hp.2.symm (by dsimp only; omega)
    · rw [mem_filter, mem_thresholdIndex] at hp
      exact congrArg f (Prod.ext hp.2 (by dsimp only; omega))
  · refine sum_bij' (fun p _ => (p.1 - 1, p.2 - 1)) (fun p _ => (p.1 + 1, p.2 + 1))
      (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_) (fun p _ => rfl) fun p hp => ?_
    · rw [mem_filter, mem_thresholdIndex] at hp
      rw [mem_thresholdIndex]
      dsimp only
      omega
    · rw [mem_thresholdIndex] at hp
      rw [mem_filter, mem_thresholdIndex]
      dsimp only
      omega
    · rw [mem_filter, mem_thresholdIndex] at hp
      exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
    · rw [mem_filter, mem_thresholdIndex] at hp
      exact congrArg f (Prod.ext (by dsimp only; omega) (by dsimp only; omega))

/-- Let `S` be a set of `n` vertices of `G`, such that every set of three vertices in `S` contains
an edge. There are linearly independent vectors `f_0, …, f_{n-1}` in `ℚ^S` whose products
`f_a ∧ f_b` with `a < b` and `(a + 1) + (b + 1) ≤ n` are linearly independent in the span of the
edges. -/
theorem exists_independent_wedges [DecidableEq V] (G : SimpleGraph V) {n : ℕ} {S : Finset V}
    (hS : #S = n) (h : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z →
      G.Adj x y ∨ G.Adj x z ∨ G.Adj y z) :
    ∃ A : ℕ → V → ℚ, (∀ a, ∀ x ∉ S, A a x = 0) ∧
      (∀ c : ℕ → ℚ, (∀ x, ∑ a ∈ range n, c a * A a x = 0) → ∀ a < n, c a = 0) ∧
      ∀ c : ℕ × ℕ → ℚ, (∀ q, ∑ p ∈ thresholdIndex n, c p * edgeWedge G (A p.1) (A p.2) q = 0) →
        ∀ p ∈ thresholdIndex n, c p = 0 := by
  induction n using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hc : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ¬ G.Adj u v
    · obtain ⟨u, hu, v, hv, hne, huv⟩ := hc
      let S' := (S.erase u).erase v
      have hvS : v ∈ S.erase u := mem_erase.mpr ⟨hne.symm, hv⟩
      have hc1 := card_erase_add_one hu
      have hc2 := card_erase_add_one hvS
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hS' : ∀ x ∈ S', x ∈ S ∧ x ≠ v ∧ x ≠ u := fun x hx =>
        ⟨(mem_erase.mp (mem_erase.mp hx).2).2, (mem_erase.mp hx).1,
          (mem_erase.mp (mem_erase.mp hx).2).1⟩
      obtain ⟨A, hA0, hA1, hA2⟩ := ih m (by omega) (S := S') (by simp only [S']; omega)
        fun x hx y hy z hz => h x (hS' x hx).1 y (hS' y hy).1 z (hS' z hz).1
      have huS' : u ∉ S' := fun h => (hS' u h).2.2 rfl
      have hvS' : v ∉ S' := fun h => (hS' v h).2.1 rfl
      have hadj : ∀ x ∈ S', G.Adj u x ∨ G.Adj v x := fun x hx => by
        have h1 := hS' x hx
        exact (h u hu v hv x h1.1 hne h1.2.2.symm h1.2.1.symm).resolve_left huv
      let e : V → V → ℚ := fun w x => if x = w then 1 else 0
      let A' : ℕ → V → ℚ := fun a => if a = 0 then e u + e v else
        if a = m + 1 then e u else A (a - 1)
      have hA'0 : A' 0 = e u + e v := rfl
      have hA's : ∀ a < m, A' (a + 1) = A a := fun a ha => by
        simp only [A', Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
          Nat.add_right_cancel_iff, ha.ne, Nat.add_sub_cancel]
      have hA'l : A' (m + 1) = e u := by simp [A']
      refine ⟨A', fun a x hx => ?_, fun c hc => ?_, fun c hc => ?_⟩
      · have h1 : x ≠ u := fun h => hx (h ▸ hu)
        have h2 : x ≠ v := fun h => hx (h ▸ hv)
        simp only [A']
        split_ifs
        · simp [e, h1, h2]
        · simp [e, h1]
        · exact hA0 _ x fun h => hx (hS' x h).1
      · have h1 : ∀ x, ∑ a ∈ range m, c (a + 1) * A a x + c 0 * (e u x + e v x) +
            c (m + 1) * e u x = 0 := fun x => by
          rw [← hc x, sum_range_succ, sum_range_succ', hA'0, hA'l]
          congr 2
          exact sum_congr rfl fun a ha => by rw [hA's a (mem_range.mp ha)]
        have h2 : c 0 = 0 := by
          have := h1 v
          rw [sum_eq_zero fun a _ => by rw [hA0 a v hvS', mul_zero]] at this
          simpa [e, hne.symm] using this
        have h3 : c (m + 1) = 0 := by
          have := h1 u
          rw [sum_eq_zero fun a _ => by rw [hA0 a u huS', mul_zero]] at this
          simpa [e, h2] using this
        have h4 := hA1 (fun a => c (a + 1)) fun x => by simpa [h2, h3] using h1 x
        intro a ha
        rcases a with _ | a
        · exact h2
        · rcases (Nat.lt_succ_iff.mp (Nat.lt_of_succ_lt_succ ha)).eq_or_lt with rfl | h5
          · exact h3
          · exact h4 a h5
      · have h1 : ∀ q, ∑ b ∈ range m, c (0, b + 1) * edgeWedge G (e u + e v) (A b) q +
            ∑ p ∈ thresholdIndex m, c (p.1 + 1, p.2 + 1) * edgeWedge G (A p.1) (A p.2) q = 0 :=
          fun q => by
            rw [← hc q, sum_thresholdIndex_add_two]
            congr 1
            · exact sum_congr rfl fun b hb => by
                rw [hA'0, hA's b (mem_range.mp hb)]
            · refine sum_congr rfl fun p hp => ?_
              rw [mem_thresholdIndex] at hp
              rw [hA's _ (by omega), hA's _ (by omega)]
        have h2 : ∀ p ∈ thresholdIndex m, c (p.1 + 1, p.2 + 1) = 0 := by
          refine hA2 (fun p => c (p.1 + 1, p.2 + 1)) fun q => ?_
          by_cases hq : q.1 ∈ S' ∧ q.2 ∈ S'
          · rw [← h1 q, right_eq_add]
            refine sum_eq_zero fun b _ => mul_eq_zero_of_right _ ?_
            have h3 := hS' _ hq.1
            have h4 := hS' _ hq.2
            simp [edgeWedge, e, h3.2.1, h3.2.2, h4.2.1, h4.2.2]
          · refine sum_eq_zero fun p _ => mul_eq_zero_of_right _ ?_
            rw [not_and_or] at hq
            rcases hq with hq | hq <;> simp [edgeWedge, hA0 _ _ hq]
        have h3 : ∀ b < m, c (0, b + 1) = 0 := by
          refine hA1 (fun b => c (0, b + 1)) fun x => ?_
          by_cases hx : x ∈ S'
          · have h4 := hS' x hx
            have key : ∀ w, w = u ∨ w = v → G.Adj w x →
                ∑ b ∈ range m, c (0, b + 1) * A b x = 0 := by
              intro w hw hwx
              have hwS : w ∉ S' := by
                rcases hw with rfl | rfl
                · exact huS'
                · exact hvS'
              have hew : e u w + e v w = 1 := by
                rcases hw with rfl | rfl
                · simp [e, hne]
                · simp [e, hne.symm]
              have h5 := h1 (w, x)
              rw [sum_eq_zero (s := thresholdIndex m) fun p hp => by rw [h2 p hp, zero_mul],
                add_zero] at h5
              rw [← h5]
              refine sum_congr rfl fun b _ => ?_
              simp only [edgeWedge, hwx, ite_true, Pi.add_apply, hew, hA0 b w hwS, one_mul,
                mul_zero, sub_zero]
            exact (hadj x hx).elim (key u (.inl rfl)) (key v (.inr rfl))
          · exact sum_eq_zero fun b _ => by rw [hA0 b x hx, mul_zero]
        intro p hp
        rw [mem_thresholdIndex] at hp
        obtain ⟨a, b⟩ := p
        obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        rcases a with _ | a
        · exact h3 b (by omega)
        · exact h2 (a, b) (mem_thresholdIndex.mpr (by dsimp only at hp ⊢; omega))
    · push Not at hc
      let σ := S.equivFin.trans (finCongr hS)
      let A : ℕ → V → ℚ := fun a x => if ∃ h : a < n, x = (σ.symm ⟨a, h⟩ : S) then 1 else 0
      have hval : ∀ a b (hb : b < n), A a (σ.symm ⟨b, hb⟩ : S) = if a = b then 1 else 0 := by
        intro a b hb
        refine if_congr ⟨fun ⟨ha, h⟩ => ?_, ?_⟩ rfl rfl
        · exact (Fin.mk.inj_iff.mp (σ.symm.injective (Subtype.ext h))).symm
        · rintro rfl
          exact ⟨hb, rfl⟩
      refine ⟨A, fun a x hx => ite_eq_right ?_, fun c hc a ha => ?_, fun c h1 p hp => ?_⟩
      · rintro ⟨ha, rfl⟩
        exact hx (σ.symm _).2
      · have := hc (σ.symm ⟨a, ha⟩ : S)
        simp only [hval, mul_ite, mul_one, mul_zero] at this
        rwa [sum_ite_eq' (range n) a, ite_eq_left (mem_range.mpr ha)] at this
      · obtain ⟨a, b⟩ := p
        have hp' := mem_thresholdIndex.mp hp
        dsimp only at hp'
        have ha : a < n := by omega
        have hb : b < n := by omega
        have h2 := h1 ((σ.symm ⟨a, ha⟩ : S), (σ.symm ⟨b, hb⟩ : S))
        have hab : G.Adj (σ.symm ⟨a, ha⟩ : S) (σ.symm ⟨b, hb⟩ : S) := by
          refine hc _ (σ.symm _).2 _ (σ.symm _).2 fun h => ?_
          have := Fin.mk.inj_iff.mp (σ.symm.injective (Subtype.ext h))
          omega
        rw [sum_eq_single_of_mem _ hp] at h2
        · simpa [edgeWedge, hab, hval, hp'.1.ne, hp'.1.ne'] using h2
        · rintro ⟨a', b'⟩ hq hne
          have hq' := mem_thresholdIndex.mp hq
          dsimp only at hq'
          refine mul_eq_zero_of_right _ ?_
          simp only [edgeWedge, hab, ite_true, hval]
          have h3 : ¬ (a' = a ∧ b' = b) := fun h => hne (Prod.ext h.1 h.2)
          split_ifs <;> first | (exfalso; omega) | norm_num

end Products

/-! ### Compound matrices and domination -/

section Compound

variable {n k : ℕ}

/-- The `k`-th compound matrix: its rows and columns are indexed by the sets with `k` elements, and
its entries are the `k × k` minors. -/
noncomputable def compoundMatrix {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    Matrix {S : Finset (Fin n) // #S = k} {S : Finset (Fin n) // #S = k} R :=
  Matrix.of fun S T => (A.submatrix (S.1.orderEmbOfFin S.2) (T.1.orderEmbOfFin T.2)).det

theorem compoundMatrix_map {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    (A : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    (compoundMatrix A k).map φ = compoundMatrix (A.map φ) k := by
  ext S T
  simp only [compoundMatrix, Matrix.map_apply, Matrix.of_apply, RingHom.map_det]
  rfl

/-- A family `F₁` of sets with `k` elements **dominates** a family `F₂` if the submatrix of the
compound matrix of the matrix of variables with the rows in `F₂` and the columns in `F₁` has rank
`|F₂|`. -/
def Dominates (F₁ F₂ : Finset {S : Finset (Fin n) // #S = k}) : Prop :=
  ((compoundMatrix (genericMatrix ℚ (Fin n)) k).submatrix (fun S : F₂ => S.1)
    fun T : F₁ => T.1).rank = #F₂

/-- A family is dominated only by families that are at least as large. -/
theorem Dominates.card_le {F₁ F₂ : Finset {S : Finset (Fin n) // #S = k}} (h : Dominates F₁ F₂) :
    #F₂ ≤ #F₁ := by
  rw [← h, ← Fintype.card_coe F₁]
  exact Matrix.rank_le_card_width _

/-- A matrix of polynomials whose rows are linearly independent after the substitution of numbers
has linearly independent rows over the field of rational functions. -/
theorem rank_map_eq_card_of_eval {σ m l : Type*} [Fintype m] [Fintype l] [DecidableEq m]
    (M : Matrix m l (MvPolynomial σ ℚ)) (x : σ → ℚ)
    (h : (M.map (MvPolynomial.eval x)).rank = Fintype.card m) :
    (M.map (algebraMap _ (FractionRing (MvPolynomial σ ℚ)))).rank = Fintype.card m := by
  classical
  obtain ⟨N, hN⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    (Matrix.mulVec_surjective_iff_rank_eq_card.mpr h)
  let N' : Matrix l m (MvPolynomial σ ℚ) := N.map MvPolynomial.C
  have h1 : (M * N').det ≠ 0 := by
    intro h0
    have h2 := congrArg (MvPolynomial.eval x) h0
    have h3 : N'.map (MvPolynomial.eval x) = N := by
      ext i j
      simp [N']
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, h3, hN, Matrix.det_one,
      map_zero] at h2
    exact one_ne_zero h2
  let φ := algebraMap (MvPolynomial σ ℚ) (FractionRing (MvPolynomial σ ℚ))
  have h2 : (M.map φ * N'.map φ).det ≠ 0 := by
    rw [← Matrix.map_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact fun h => h1 ((map_eq_zero_iff φ (IsFractionRing.injective _ _)).mp h)
  have h3 := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit h2))
  exact le_antisymm (Matrix.rank_le_card_height _) (h3 ▸ Matrix.rank_mul_le_left _ _)

/-- To prove domination it suffices to find rational numbers for the variables such that the rows
are linearly independent. -/
theorem dominates_of_matrix {F₁ F₂ : Finset {S : Finset (Fin n) // #S = k}}
    (A : Matrix (Fin n) (Fin n) ℚ)
    (h : LinearIndependent ℚ
      ((compoundMatrix A k).submatrix (fun S : F₂ => S.1) fun T : F₁ => T.1).row) :
    Dominates F₁ F₂ := by
  classical
  have h1 := rank_map_eq_card_of_eval
    ((compoundMatrix (Matrix.mvPolynomialX (Fin n) (Fin n) ℚ) k).submatrix (fun S : F₂ => S.1)
      fun T : F₁ => T.1)
    (fun p => A p.1 p.2) (by
      rw [← Matrix.submatrix_map, compoundMatrix_map,
        show (Matrix.mvPolynomialX (Fin n) (Fin n) ℚ).map (
          MvPolynomial.eval fun p => A p.1 p.2) = A by ext i j; simp [Matrix.mvPolynomialX]]
      exact h.rank_matrix)
  rw [← Matrix.submatrix_map, compoundMatrix_map, Fintype.card_coe] at h1
  exact h1

theorem compoundMatrix_one {R : Type*} [CommRing R] (n k : ℕ) :
    compoundMatrix (1 : Matrix (Fin n) (Fin n) R) k = 1 := by
  ext S T
  rw [compoundMatrix, Matrix.of_apply]
  by_cases h : S = T
  · subst h
    rw [Matrix.submatrix_one _ (S.1.orderEmbOfFin S.2).injective, Matrix.det_one,
      Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne h]
    obtain ⟨x, hxS, hxT⟩ : ∃ x ∈ S.1, x ∉ T.1 := by
      by_contra! h1
      exact h (Subtype.ext (eq_of_subset_of_card_le h1 (T.2.trans S.2.symm).le))
    obtain ⟨i, rfl⟩ : x ∈ Set.range (S.1.orderEmbOfFin S.2) := by
      rwa [range_orderEmbOfFin]
    refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
    rw [Matrix.submatrix_apply, Matrix.one_apply_ne]
    intro h1
    exact hxT (h1 ▸ orderEmbOfFin_mem T.1 T.2 j)

/-- A family dominates its subfamilies. -/
theorem dominates_of_subset {F₁ F₂ : Finset {S : Finset (Fin n) // #S = k}} (h : F₂ ⊆ F₁) :
    Dominates F₁ F₂ := by
  refine dominates_of_matrix 1 ?_
  rw [compoundMatrix_one, Fintype.linearIndependent_iff]
  intro c hc S
  have h1 := congrFun hc ⟨S.1, h S.2⟩
  rw [Finset.sum_apply, sum_eq_single S] at h1
  · simpa using h1
  · intro T _ hTS
    simp [Subtype.ext_iff.not.mp hTS]
  · exact fun h => (h (mem_univ S)).elim

/-! ### Pairs of vertices -/

/-- The family `B(n)` of the pairs `{a, b}` in `{1, …, n}` with `a + b ≤ n`. The element `i` of
`Fin n` stands for the number `i + 1`. -/
def thresholdPairs (n : ℕ) : Finset {S : Finset (Fin n) // #S = 2} :=
  univ.filter fun S => ∑ i ∈ S.1, ((i : ℕ) + 1) ≤ n

open Classical in
/-- The edges of a graph on `{1, …, n}` as a family of sets with two elements. -/
noncomputable def edgePairs (G : SimpleGraph (Fin n)) : Finset {S : Finset (Fin n) // #S = 2} :=
  univ.filter fun S => ∃ x ∈ S.1, ∃ y ∈ S.1, G.Adj x y

/-- The two elements of a pair in increasing order. -/
noncomputable def pairIndex (S : {S : Finset (Fin n) // #S = 2}) : ℕ × ℕ :=
  (S.1.orderEmbOfFin S.2 0, S.1.orderEmbOfFin S.2 1)

theorem orderEmbOfFin_pair {x y : Fin n} (h : x < y) (h2 : #({x, y} : Finset (Fin n)) = 2) :
    ({x, y} : Finset (Fin n)).orderEmbOfFin h2 0 = x ∧
      ({x, y} : Finset (Fin n)).orderEmbOfFin h2 1 = y := by
  have h3 := orderEmbOfFin_unique h2 (f := ![x, y]) (fun i => by fin_cases i <;> simp)
    (fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp_all)
  exact ⟨(congrFun h3 0).symm, (congrFun h3 1).symm⟩

theorem exists_lt_eq_pair (S : {S : Finset (Fin n) // #S = 2}) :
    ∃ x y : Fin n, ∃ h : x < y, S = ⟨{x, y}, card_pair h.ne⟩ := by
  obtain ⟨x, y, hxy, h⟩ := card_eq_two.mp S.2
  rcases hxy.lt_or_gt with h1 | h1
  · exact ⟨x, y, h1, Subtype.ext h⟩
  · exact ⟨y, x, h1, Subtype.ext (h.trans (pair_comm x y))⟩

theorem pairIndex_pair {x y : Fin n} (h : x < y) :
    pairIndex ⟨{x, y}, card_pair h.ne⟩ = ((x : ℕ), (y : ℕ)) := by
  have := orderEmbOfFin_pair h (card_pair h.ne)
  rw [pairIndex]
  dsimp only
  rw [this.1, this.2]

theorem pairIndex_injective : Function.Injective (pairIndex (n := n)) := by
  intro S T hST
  obtain ⟨x, y, h, rfl⟩ := exists_lt_eq_pair S
  obtain ⟨x', y', h', rfl⟩ := exists_lt_eq_pair T
  rw [pairIndex_pair h, pairIndex_pair h', Prod.mk.injEq, Fin.val_inj, Fin.val_inj] at hST
  obtain ⟨rfl, rfl⟩ := hST
  rfl

theorem image_pairIndex (n : ℕ) : (thresholdPairs n).image pairIndex = thresholdIndex n := by
  ext ⟨a, b⟩
  rw [mem_image, mem_thresholdIndex]
  constructor
  · rintro ⟨S, hS, h⟩
    obtain ⟨x, y, hxy, rfl⟩ := exists_lt_eq_pair S
    rw [thresholdPairs, mem_filter, sum_pair hxy.ne] at hS
    rw [pairIndex_pair hxy, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hxy, by dsimp only; omega⟩
  · intro h
    have h1 : a < b := h.1
    have h2 : a + b + 2 ≤ n := h.2
    have ha : a < n := by omega
    have hb : b < n := by omega
    have h3 : (⟨a, ha⟩ : Fin n) < ⟨b, hb⟩ := h1
    refine ⟨⟨{⟨a, ha⟩, ⟨b, hb⟩}, card_pair h3.ne⟩, ?_, by rw [pairIndex_pair h3]⟩
    rw [thresholdPairs, mem_filter, sum_pair h3.ne]
    refine ⟨mem_univ _, ?_⟩
    change a + 1 + (b + 1) ≤ n
    omega

/-- **The family `B(n)` has as many elements as the graph `T(n)` has edges.** -/
theorem card_thresholdPairs (n : ℕ) :
    #(thresholdPairs n) = #((SimpleGraph.turanGraph n 2)ᶜ).edgeFinset := by
  have h1 : ∀ n, 4 * #(thresholdIndex n) + n ^ 2 = 2 * (n * (n - 1)) + n % 2 := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => rfl
    | one => rfl
    | more n ih _ =>
      have h2 := sum_thresholdIndex_add_two n fun _ => 1
      simp only [sum_const, card_range, smul_eq_mul, mul_one] at h2
      rw [h2, Nat.add_mod_right, show n + 2 - 1 = n + 1 by omega]
      rcases n with _ | n
      · rfl
      · rw [Nat.add_sub_cancel] at ih
        nlinarith
  have h2 := h1 n
  have h3 := four_mul_card_edges_compl_turanGraph n
  rw [← image_pairIndex, card_image_of_injective _ pairIndex_injective] at h2
  omega

/-- **G. Kalai, E. Nevo, *Turán, involution and shifting* (arXiv:1802.03648), Theorem 1.3.** If
every set of three vertices of a graph `G` on `{1, …, n}` contains an edge, then `E(G)` dominates
the family `B(n)` of the pairs `{a, b}` with `a + b ≤ n`. -/
theorem dominates_thresholdPairs (G : SimpleGraph (Fin n))
    (h : ∀ S : Finset (Fin n), #S = 3 → ∃ x ∈ S, ∃ y ∈ S, G.Adj x y) :
    Dominates (edgePairs G) (thresholdPairs n) := by
  classical
  obtain ⟨A, -, -, hA⟩ := exists_independent_wedges G (card_fin n)
    fun x _ y _ z _ hxy hxz hyz => by
      obtain ⟨a, ha, b, hb, hab⟩ := h {x, y, z} (card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩)
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first
        | exact (hab.ne rfl).elim
        | simp [hab, hab.symm]
  refine dominates_of_matrix (Matrix.of fun i x => A i x) ?_
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let c' : ℕ × ℕ → ℚ := Function.extend (fun S : thresholdPairs n => pairIndex S.1) c 0
  have hinj : Function.Injective fun S : thresholdPairs n => pairIndex S.1 :=
    pairIndex_injective.comp Subtype.val_injective
  have hc' : ∀ S : thresholdPairs n, c' (pairIndex S.1) = c S := fun S => hinj.extend_apply c 0 S
  have hsum : ∀ f : ℕ × ℕ → ℚ, ∑ p ∈ thresholdIndex n, c' p * f p =
      ∑ S : thresholdPairs n, c S * f (pairIndex S.1) := by
    intro f
    rw [← image_pairIndex, sum_image fun S _ T _ h => pairIndex_injective h, ← sum_coe_sort]
    exact sum_congr rfl fun S _ => by rw [hc' S]
  have hentry : ∀ (S : {S : Finset (Fin n) // #S = 2}) (x y : Fin n) (hxy : x < y), G.Adj x y →
      edgeWedge G (A (pairIndex S).1) (A (pairIndex S).2) (x, y) =
        compoundMatrix (Matrix.of fun i x => A i x) 2 S ⟨{x, y}, card_pair hxy.ne⟩ := by
    intro S x y hxy hG
    have h1 := orderEmbOfFin_pair hxy (card_pair hxy.ne)
    rw [compoundMatrix, Matrix.of_apply, Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, Matrix.of_apply, h1.1, h1.2, edgeWedge, hG, ite_true,
      pairIndex]
  have hlt : ∀ x y : Fin n, x < y → G.Adj x y →
      ∑ p ∈ thresholdIndex n, c' p * edgeWedge G (A p.1) (A p.2) (x, y) = 0 := by
    intro x y hxy hG
    rw [hsum fun p => edgeWedge G (A p.1) (A p.2) (x, y)]
    have hT : (⟨{x, y}, card_pair hxy.ne⟩ : {S : Finset (Fin n) // #S = 2}) ∈ edgePairs G := by
      rw [edgePairs, mem_filter]
      exact ⟨mem_univ _, x, by simp, y, by simp, hG⟩
    have h1 := congrFun hc ⟨_, hT⟩
    rw [Finset.sum_apply] at h1
    refine Eq.trans ?_ h1
    exact sum_congr rfl fun S _ => by rw [hentry S.1 x y hxy hG]; rfl
  have h1 := hA c' fun q => by
    obtain ⟨x, y⟩ := q
    by_cases hG : G.Adj x y
    · rcases hG.ne.lt_or_gt with hxy | hxy
      · exact hlt x y hxy hG
      · rw [← neg_eq_zero, ← sum_neg_distrib, ← hlt y x hxy hG.symm]
        refine sum_congr rfl fun p _ => ?_
        simp only [edgeWedge, hG, hG.symm, ite_true]
        ring
    · exact sum_eq_zero fun p _ => by simp [edgeWedge, hG]
  intro S
  have h2 := h1 (pairIndex S.1) (image_pairIndex n ▸ mem_image_of_mem _ S.2)
  rwa [hc' S] at h2

/-! ### Exterior shifting -/

/-- The exterior shifting of a family `F` of sets with `k` elements with respect to a linear order
`o` on these sets: a set `S` belongs to it if the row of `S` in the submatrix of the compound matrix
with the columns in `F` is not a linear combination of the rows of the smaller sets. This is the
greedy description in Section 2 of the paper. -/
noncomputable def exteriorShifting (o : LinearOrder {S : Finset (Fin n) // #S = k})
    (F : Finset {S : Finset (Fin n) // #S = k}) : Set {S : Finset (Fin n) // #S = k} :=
  @greedySet _ (GenericField ℚ (Fin n)) _ o _ _ _
    (fun S => fun T : F => compoundMatrix (genericMatrix ℚ (Fin n)) k S T.1) ⊥

theorem mem_exteriorShifting {o : LinearOrder {S : Finset (Fin n) // #S = k}}
    {F : Finset {S : Finset (Fin n) // #S = k}} {S : {S : Finset (Fin n) // #S = k}} :
    S ∈ exteriorShifting o F ↔ (fun T : F => compoundMatrix (genericMatrix ℚ (Fin n)) k S T.1) ∉
      Submodule.span (GenericField ℚ (Fin n))
        ((fun S => fun T : F => compoundMatrix (genericMatrix ℚ (Fin n)) k S T.1) ''
          {T | o.lt T S}) := by
  rw [exteriorShifting, mem_greedySet, bot_sup_eq]

/-- **The exterior shifting of `F` has as many elements as `F`.** -/
theorem ncard_exteriorShifting (o : LinearOrder {S : Finset (Fin n) // #S = k})
    (F : Finset {S : Finset (Fin n) // #S = k}) : (exteriorShifting o F).ncard = #F := by
  let v : {S : Finset (Fin n) // #S = k} → F → GenericField ℚ (Fin n) :=
    fun S T => compoundMatrix (genericMatrix ℚ (Fin n)) k S T.1
  have h1 := @finrank_map_mkQ_span_eq_ncard _ (GenericField ℚ (Fin n)) _ o _ _ _ v ⊥ _
    Set.univ (@isLowerSet_univ _ o.toLE)
  rw [Set.inter_univ, Set.image_univ] at h1
  change _ = (exteriorShifting o F).ncard at h1
  rw [← h1, ← (Submodule.equivMapOfInjective _
    (LinearMap.ker_eq_bot.mp (Submodule.ker_mkQ ⊥)) _).finrank_eq]
  refine le_antisymm ((Submodule.finrank_le _).trans_eq (by simp)) ?_
  have h2 := dominates_of_subset (subset_refl F)
  rw [Dominates, Matrix.rank_eq_finrank_span_row] at h2
  rw [← h2]
  refine Submodule.finrank_mono (Submodule.span_mono ?_)
  rintro - ⟨S, rfl⟩
  exact ⟨S.1, rfl⟩

/-- A family that is dominated by `F` and contains with a set all smaller sets is contained in the
exterior shifting of `F`. -/
theorem Dominates.subset_exteriorShifting (o : LinearOrder {S : Finset (Fin n) // #S = k})
    {F B : Finset {S : Finset (Fin n) // #S = k}} (h : Dominates F B)
    (hB : ∀ S ∈ B, ∀ T, o.lt T S → T ∈ B) : ∀ S ∈ B, S ∈ exteriorShifting o F := by
  intro S hS
  let v : {S : Finset (Fin n) // #S = k} → F → GenericField ℚ (Fin n) :=
    fun S T => compoundMatrix (genericMatrix ℚ (Fin n)) k S T.1
  have hli : LinearIndependent (GenericField ℚ (Fin n)) fun S : B => v S.1 := by
    have h1 : ((compoundMatrix (genericMatrix ℚ (Fin n)) k).submatrix (fun S : B => S.1)
        fun T : F => T.1).rank = Fintype.card B := h.trans (Fintype.card_coe B).symm
    rw [Matrix.rank_eq_finrank_span_row] at h1
    exact linearIndependent_iff_card_eq_finrank_span.mpr h1.symm
  rw [mem_exteriorShifting]
  have h2 := hli.notMem_span_image (s := {T | o.lt T.1 S}) (x := ⟨S, hS⟩)
    (@lt_irrefl _ o.toPreorder S)
  refine fun h3 => h2 (Submodule.span_mono ?_ h3)
  rintro - ⟨T, hT, rfl⟩
  exact ⟨⟨T, hB S hS T hT⟩, hT, rfl⟩

/-- **G. Kalai, E. Nevo, *Turán, involution and shifting* (arXiv:1802.03648), Theorem 3.1.** Let the
pairs in `{1, …, n}` be linearly ordered such that `{a, b} < {a', b'}` whenever `a + b < a' + b'`.
If every set of three vertices of a graph `G` on `{1, …, n}` contains an edge, then the exterior
shifting of `E(G)` contains the family `B(n)` of the pairs `{a, b}` with `a + b ≤ n`. -/
theorem thresholdPairs_subset_exteriorShifting (o : LinearOrder {S : Finset (Fin n) // #S = 2})
    (hlt : ∀ S T : {S : Finset (Fin n) // #S = 2},
      ∑ i ∈ S.1, ((i : ℕ) + 1) < ∑ i ∈ T.1, ((i : ℕ) + 1) → o.lt S T)
    (G : SimpleGraph (Fin n))
    (h : ∀ S : Finset (Fin n), #S = 3 → ∃ x ∈ S, ∃ y ∈ S, G.Adj x y) :
    (thresholdPairs n : Set _) ⊆ exteriorShifting o (edgePairs G) := by
  refine (dominates_thresholdPairs G h).subset_exteriorShifting o fun S hS T hTS => ?_
  rw [thresholdPairs, mem_filter] at hS ⊢
  exact ⟨mem_univ _, (not_lt.mp fun h => @lt_asymm _ o.toPreorder _ _ (hlt S T h) hTS).trans hS.2⟩

end Compound

end TopComb.TuranGraphs
