module

public import TopComb.PartialMatrix.Rectangles

/-!
# Partial matrices with quotient close to four

For one class of labels, and for one label in every row and in every column, the quotient of the
smallest rank `μ` of a completion and the largest rank `D(X)` of a rectangle can be arbitrarily
close to four, over every field: `exists_quotient_four`.

The rows and the columns of the partial matrix are the edges of an acyclic directed graph with
multiple edges. The label of a row is the tail and the label of a column is the head of the edge,
and the prescribed entries are those of the identity matrix. Then every completion is triangular
with ones on the diagonal, and `D(X)` is at most the largest number of edges from a set of vertices
to its complement.

The graph with `2 ^ (k + 1)` vertices consists of two copies of the graph with `2 ^ k` vertices, in
which all edges are doubled, and of one edge from every vertex of the first copy to every vertex
of the second one. It has `k * 4 ^ k / 4` edges on `2 ^ k` vertices, and an induction shows that at
most a quarter of the edges leads from a set to its complement, up to a term of lower order.
-/

@[expose] public section

open scoped BigOperators
open Matrix TopComb.DisjointRank

namespace TopComb.PartialMatrix

section Graph

/-- Acyclic directed graphs with multiple edges in which every directed cut contains at most a
quarter of the edges, up to a term of lower order. Cuts are described by functions with values in
the unit interval. -/
theorem exists_acyclic_graph (k : ℕ) : ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E)
    (tail head : E → V) (ord : V → ℕ), (∀ e, ord (tail e) < ord (head e)) ∧
      Fintype.card V = 2 ^ k ∧ 4 * Fintype.card E = k * 4 ^ k ∧
      ∀ l : ℝ, 0 < l → ∀ f : V → ℝ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
        4 * ∑ e, f (tail e) * (1 - f (head e)) ≤
          k * 4 ^ k * (1 / 4 + 1 / (4 * l)) + (1 + l) * ((∑ v, f v) * (2 ^ k - ∑ v, f v)) := by
  induction k with
  | zero =>
    refine ⟨Unit, Empty, inferInstance, inferInstance, Empty.elim, Empty.elim, fun _ => 0,
      fun e => e.elim, by simp, by simp, fun l hl f hf => ?_⟩
    have := mul_nonneg (hf ()).1 (sub_nonneg.mpr (hf ()).2)
    simpa using mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + l) this
  | succ k ih =>
    obtain ⟨V, E, _, _, tail, head, ord, hord, hV, hE, hcut⟩ := ih
    refine ⟨V ⊕ V, ((E ⊕ E) ⊕ (E ⊕ E)) ⊕ (V × V), inferInstance, inferInstance,
      Sum.elim (Sum.elim (Sum.map tail tail) (Sum.map tail tail)) (fun p => Sum.inl p.1),
      Sum.elim (Sum.elim (Sum.map head head) (Sum.map head head)) (fun p => Sum.inr p.2),
      Sum.elim ord (fun v => ord v + (∑ w, ord w + 1)), ?_, ?_, ?_, ?_⟩
    · rintro (((e | e) | (e | e)) | ⟨v, w⟩)
      · exact hord e
      · exact Nat.add_lt_add_right (hord e) _
      · exact hord e
      · exact Nat.add_lt_add_right (hord e) _
      · have : ord v ≤ ∑ w, ord w :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
        change ord v < ord w + (∑ w, ord w + 1)
        omega
    · rw [Fintype.card_sum, hV, pow_succ]
      ring
    · simp only [Fintype.card_sum, Fintype.card_prod, hV]
      have h2 : 2 ^ k * 2 ^ k = 4 ^ k := by rw [← mul_pow]; norm_num
      rw [h2]
      calc _ = 4 * (4 * Fintype.card E) + 4 * 4 ^ k := by ring
        _ = _ := by rw [hE]; ring
    · intro l hl f hf
      have h0 := hcut l hl (fun v => f (Sum.inl v)) fun v => hf _
      have h1 := hcut l hl (fun v => f (Sum.inr v)) fun v => hf _
      have hp : ∑ p : V × V, f (Sum.inl p.1) * (1 - f (Sum.inr p.2)) =
          (∑ v, f (Sum.inl v)) * (2 ^ k - ∑ v, f (Sum.inr v)) := by
        rw [Fintype.sum_prod_type]
        simp only [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, hV, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr, hp]
      set S := ∑ v, f (Sum.inl v)
      set T := ∑ v, f (Sum.inr v)
      set c₀ := ∑ e, f (Sum.inl (tail e)) * (1 - f (Sum.inl (head e)))
      set c₁ := ∑ e, f (Sum.inr (tail e)) * (1 - f (Sum.inr (head e)))
      have h4 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
      set M : ℝ := 2 ^ k
      have key : 4 * (S * (M - T)) ≤ M * M * (1 + 1 / l) + (1 + l) * (S - T) ^ 2 := by
        have h : 0 ≤ (M - l * (S - T)) ^ 2 / l + (M - (S + T)) ^ 2 := by positivity
        have e : (M - l * (S - T)) ^ 2 / l + (M - (S + T)) ^ 2 =
            M * M * (1 + 1 / l) + (1 + l) * (S - T) ^ 2 - 4 * (S * (M - T)) := by
          field_simp
          ring
        linarith
      have e : ((k + 1 : ℕ) : ℝ) * 4 ^ (k + 1) * (1 / 4 + 1 / (4 * l)) =
          4 * (k * 4 ^ k * (1 / 4 + 1 / (4 * l))) + M * M * (1 + 1 / l) := by
        rw [pow_succ, h4]
        push_cast
        field_simp
      rw [e, pow_succ]
      nlinarith

end Graph

section IdentityPattern
variable {F V E : Type*} [Field F]

open Classical in
/-- The partial matrix whose rows and columns are the edges of a directed graph. The label of a
row is the tail, the label of a column is the head, and the prescribed entries are those of the
identity matrix. -/
noncomputable def edgeMatrix (F : Type*) [Field F] (tail head : E → V) :
    LabeledPartialMatrix F V Unit E E where
  cls _ := ()
  r _ := 1
  s _ := 1
  rowLabels e := {tail e}
  colLabels e := {head e}
  card_row e i := by simp
  card_col e i := by simp
  entry e e' _ := if e = e' then 1 else 0

variable {tail head : E → V}

lemma edgeMatrix_prescribed (e e' : E) :
    (edgeMatrix F tail head).Prescribed e e' ↔ tail e ≠ head e' := by
  simp [LabeledPartialMatrix.Prescribed, edgeMatrix]

variable [Fintype E]

/-- If the graph is acyclic, then every completion has full rank. -/
theorem card_le_minRank_edgeMatrix {ord : V → ℕ} (h : ∀ e, ord (tail e) < ord (head e)) :
    Fintype.card E ≤ (edgeMatrix F tail head).minRank := by
  classical
  obtain ⟨K, _, _, Z, hZ, hr⟩ := (edgeMatrix F tail head).exists_minRank
  have hentry (e e' : E) (he : tail e ≠ head e') : Z e e' = if e = e' then 1 else 0 := by
    rw [hZ e e' ((edgeMatrix_prescribed e e').mpr he)]
    change algebraMap F K (if e = e' then 1 else 0) = _
    split <;> simp
  let b (e : E) : ℕᵒᵈ := OrderDual.toDual (ord (tail e))
  have hb : Z.BlockTriangular b := by
    intro e e' hlt
    have hlt' : ord (tail e) < ord (tail e') := hlt
    rw [hentry e e', ite_eq_right]
    · rintro rfl
      exact lt_irrefl _ hlt'
    · intro he
      have := h e'
      rw [← he] at this
      exact lt_asymm this hlt'
  have hdet : Z.det = 1 := by
    rw [hb.det]
    refine Finset.prod_eq_one fun a _ => ?_
    have : Z.toSquareBlock b a = 1 := by
      ext ⟨e, he⟩ ⟨e', he'⟩
      have hee : ord (tail e) = ord (tail e') := OrderDual.toDual.injective (he.trans he'.symm)
      rw [Matrix.toSquareBlock_def, Matrix.of_apply, hentry e e', Matrix.one_apply]
      · simp
      · intro hh
        have := h e'
        rw [← hh, hee] at this
        exact lt_irrefl _ this
    rw [this, Matrix.det_one]
  rw [← hr, Matrix.rank_of_det_ne_zero (hdet ▸ one_ne_zero)]

/-- The rank of a rectangle is at most the size of a directed cut. -/
theorem maxRectangleRank_edgeMatrix_le {B : ℝ}
    (hB : ∀ f : V → ℝ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
      ∑ e, f (tail e) * (1 - f (head e)) ≤ B) :
    ((edgeMatrix F tail head).maxRectangleRank : ℝ) ≤ B := by
  classical
  have hB0 : 0 ≤ B := by simpa using hB (fun _ => 0) (by simp)
  suffices h : (edgeMatrix F tail head).maxRectangleRank ≤ ⌊B⌋₊ from
    (Nat.cast_le.mpr h).trans (Nat.floor_le hB0)
  refine LabeledPartialMatrix.maxRectangleRank_le _ fun R C hR => Nat.le_floor ?_
  have hrank : ((edgeMatrix F tail head).rectangle hR).rank ≤ (R ∩ C).card := by
    let P : Matrix R {e // e ∈ R ∩ C} F := fun x z => if x.1 = z.1 then 1 else 0
    let Q : Matrix {e // e ∈ R ∩ C} C F := fun z y => if z.1 = y.1 then 1 else 0
    have hPQ : (edgeMatrix F tail head).rectangle hR = P * Q := by
      ext x y
      rw [Matrix.mul_apply]
      change (if x.1 = y.1 then (1 : F) else 0) = _
      by_cases hxy : x.1 = y.1
      · have hx : x.1 ∈ R ∩ C := Finset.mem_inter.mpr ⟨x.2, hxy ▸ y.2⟩
        rw [ite_eq_left hxy, Fintype.sum_eq_single ⟨x.1, hx⟩]
        · simp [P, Q, hxy]
        · intro z hz
          have : x.1 ≠ z.1 := fun h => hz (Subtype.ext h.symm)
          simp [P, this]
      · rw [ite_eq_right hxy]
        refine (Finset.sum_eq_zero fun z _ => ?_).symm
        by_cases hz : x.1 = z.1
        · have : z.1 ≠ y.1 := fun h => hxy (hz.trans h)
          simp [Q, this]
        · simp [P, hz]
    rw [hPQ]
    refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans_eq ?_)
    exact Fintype.card_coe _
  let U : Finset V := (R ∩ C).image tail
  let f (v : V) : ℝ := if v ∈ U then 1 else 0
  have hf (v : V) : 0 ≤ f v ∧ f v ≤ 1 := by
    unfold f
    split <;> norm_num
  calc (((edgeMatrix F tail head).rectangle hR).rank : ℝ) ≤ ((R ∩ C).card : ℝ) :=
        Nat.cast_le.mpr hrank
    _ = ∑ e ∈ R ∩ C, f (tail e) * (1 - f (head e)) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum]
        refine Finset.sum_congr rfl fun e he => ?_
        have h1 : tail e ∈ U := Finset.mem_image_of_mem _ he
        have h2 : head e ∉ U := fun hh => by
          obtain ⟨e', he', hee⟩ := Finset.mem_image.mp hh
          exact (edgeMatrix_prescribed e' e).mp
            (hR e' (Finset.mem_inter.mp he').1 e (Finset.mem_inter.mp he).2) hee
        simp [f, h1, h2]
    _ ≤ ∑ e, f (tail e) * (1 - f (head e)) :=
        Finset.sum_le_univ_sum_of_nonneg fun e =>
          mul_nonneg (hf _).1 (sub_nonneg.mpr (hf _).2)
    _ ≤ B := hB f hf

end IdentityPattern

/-- **Quotient four.** For every `ε > 0` and every field `F` there is a partial matrix over `F`
with one class of labels, and with one label in every row and in every column, for which the
smallest rank `μ` of a completion over any extension field and the largest rank `D(X) > 0` of a
rectangle satisfy `(4 - ε) * D(X) ≤ μ`. -/
theorem exists_quotient_four {ε : ℝ} (hε : 0 < ε) (F : Type*) [Field F] :
    ∃ (L m n : Type) (_ : Fintype L) (_ : Fintype m) (_ : Fintype n)
      (X : LabeledPartialMatrix F L Unit m n), (∀ i, X.r i = 1) ∧ (∀ i, X.s i = 1) ∧
        0 < X.maxRectangleRank ∧ (4 - ε) * X.maxRectangleRank ≤ X.minRank := by
  obtain ⟨k, hk⟩ := exists_nat_gt (8 * (1 + 8 / ε) / ε)
  have hl : 0 < 8 / ε := by positivity
  have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk
  obtain ⟨V, E, _, _, tail, head, ord, hord, hV, hE, hcut⟩ := exists_acyclic_graph k
  let X := edgeMatrix F tail head
  have hμ : Fintype.card E ≤ X.minRank := card_le_minRank_edgeMatrix hord
  have hEpos : 0 < Fintype.card E := by
    have : 0 < k * 4 ^ k := Nat.mul_pos (Nat.cast_pos.mp hk0) (by positivity)
    omega
  refine ⟨V, E, E, inferInstance, inferInstance, inferInstance, X, fun _ => rfl, fun _ => rfl,
    ?_, ?_⟩
  · refine Nat.pos_of_ne_zero fun h0 => ?_
    have := X.rectangle_bounds.2
    rw [h0, mul_zero] at this
    omega
  · have hD : (X.maxRectangleRank : ℝ) ≤ 4 ^ k / 4 *
        (k * (1 / 4 + ε / 32) + (1 + 8 / ε) / 4) := by
      refine maxRectangleRank_edgeMatrix_le fun f hf => ?_
      have h := hcut (8 / ε) hl f hf
      have h4 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
      have hS : (∑ v, f v) * (2 ^ k - ∑ v, f v) ≤ 4 ^ k / 4 := by
        rw [h4]
        nlinarith [sq_nonneg (2 ^ k - 2 * ∑ v, f v)]
      have h2 := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 1 + 8 / ε)
      have h3 : 1 / (4 * (8 / ε)) = ε / 32 := by
        field_simp
        norm_num
      rw [h3] at h
      linarith
    have hcard : (Fintype.card E : ℝ) = 4 ^ k / 4 * k := by
      have : (4 : ℝ) * Fintype.card E = k * 4 ^ k := by exact_mod_cast hE
      linarith
    have hμ' : (Fintype.card E : ℝ) ≤ X.minRank := Nat.cast_le.mpr hμ
    rcases le_or_gt (4 - ε) 0 with h0 | h0
    · exact (mul_nonpos_of_nonpos_of_nonneg h0 (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)
    · refine (mul_le_mul_of_nonneg_left hD h0.le).trans (le_trans ?_ hμ')
      rw [hcard, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hk' : 8 * (1 + 8 / ε) < k * ε := (div_lt_iff₀ hε).mp hk
      nlinarith [mul_pos hε hl, mul_pos hk0 (mul_pos hε hε)]

end TopComb.PartialMatrix
