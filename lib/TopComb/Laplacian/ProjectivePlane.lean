module

public import TopComb.Laplacian.Garland
public import Mathlib.Combinatorics.Configuration

/-!
# Complexes whose vertex links are projective planes

The incidence graph of a finite projective plane of order `q` has spectral gap at least
`1 - √q / (q + 1)` (`hasGap_incidenceGraph`). This number is larger than `1 / 2`. By Garland's
method a finite pure two-dimensional complex in which the link of every vertex is the incidence
graph of a projective plane, of order possibly depending on the vertex, has `H̃_1(S; ℚ) = 0`
(`hZero_of_projectivePlane_links`), and if all orders are at least `q`, the eigenvalues of the
Laplacian in degree `1`, for the weight that counts the triangles, are at least `1 - 2 √q / (q + 1)`
(`hasSpectralBound_of_projectivePlane_links`).

The finite quotients of buildings of type `Ã₂` by groups that act freely and such that the quotient
is a simplicial complex have this property. This is the case of dimension two of the theorem of
H. Garland, *p-adic curvature and the cohomology of discrete subgroups of p-adic groups*, Ann. of
Math. 97 (1973); the eigenvalues of the incidence graphs are due to W. Feit, G. Higman, *The
nonexistence of certain generalized polygons*, J. Algebra 1 (1964).
-/

@[expose] public section

noncomputable section

open Module Finset Configuration

namespace TopComb.Laplacian

open SetChain

/-! ### The incidence graph -/

section Plane

variable (P L : Type*) [Membership P L]

/-- The graph of points and lines, in which a point is adjacent to the lines that contain it. -/
def incidenceGraph : SimpleGraph (P ⊕ L) where
  Adj x y := (∃ p l, x = Sum.inl p ∧ y = Sum.inr l ∧ p ∈ l) ∨
    ∃ p l, x = Sum.inr l ∧ y = Sum.inl p ∧ p ∈ l
  symm := ⟨fun _ _ h => by
    rcases h with ⟨p, l, h1, h2, h3⟩ | ⟨p, l, h1, h2, h3⟩
    · exact Or.inr ⟨p, l, h2, h1, h3⟩
    · exact Or.inl ⟨p, l, h2, h1, h3⟩⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨p, l, h1, h2, -⟩ | ⟨p, l, h1, h2, -⟩ <;> simp [h1] at h2⟩

variable {P L}

@[simp] theorem incidenceGraph_inl_inr {p : P} {l : L} :
    (incidenceGraph P L).Adj (Sum.inl p) (Sum.inr l) ↔ p ∈ l := by simp [incidenceGraph]

@[simp] theorem incidenceGraph_inr_inl {p : P} {l : L} :
    (incidenceGraph P L).Adj (Sum.inr l) (Sum.inl p) ↔ p ∈ l := by simp [incidenceGraph]

@[simp] theorem incidenceGraph_inl_inl {p p' : P} :
    ¬ (incidenceGraph P L).Adj (Sum.inl p) (Sum.inl p') := by simp [incidenceGraph]

@[simp] theorem incidenceGraph_inr_inr {l l' : L} :
    ¬ (incidenceGraph P L).Adj (Sum.inr l) (Sum.inr l') := by simp [incidenceGraph]

variable [Fintype P] [Fintype L] [ProjectivePlane P L]

open Classical in
/-- `∑_l (∑_{p ∈ l} f p)² = q ∑ f² + (∑ f)²` for a projective plane of order `q`. -/
theorem sum_sq_sum_line (f : P → ℝ) :
    ∑ l : L, (∑ p, if p ∈ l then f p else 0) ^ 2 =
      ProjectivePlane.order P L * ∑ p, f p ^ 2 + (∑ p, f p) ^ 2 := by
  have h1 : ∀ p p' : P, (∑ l : L, if p ∈ l ∧ p' ∈ l then (1 : ℝ) else 0) =
      (if p = p' then (ProjectivePlane.order P L : ℝ) else 0) + 1 := by
    intro p p'
    rw [Finset.sum_boole]
    by_cases hp : p = p'
    · subst hp
      have h2 := ProjectivePlane.lineCount_eq (L := L) p
      rw [lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype] at h2
      simp only [and_self]
      rw [h2, ite_eq_left trivial]
      push_cast; ring
    · have h2 : (univ.filter fun l : L => p ∈ l ∧ p' ∈ l) = {HasLines.mkLine hp} := by
        ext l
        rw [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨-, h3, h4⟩
          have h5 := HasLines.mkLine_ax (P := P) (L := L) hp
          exact (Nondegenerate.eq_or_eq h3 h4 h5.1 h5.2).resolve_left hp
        · rintro rfl
          exact ⟨Finset.mem_univ _, HasLines.mkLine_ax hp⟩
      rw [h2, Finset.card_singleton, ite_eq_right hp]
      norm_num
  have h2 : ∀ l : L, (∑ p, if p ∈ l then f p else 0) ^ 2 =
      ∑ p, ∑ p', f p * f p' * if p ∈ l ∧ p' ∈ l then (1 : ℝ) else 0 := by
    intro l
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
    by_cases h3 : p ∈ l <;> by_cases h4 : p' ∈ l <;> simp [h3, h4]
  simp_rw [h2]
  rw [Finset.sum_comm]
  have h3 : ∀ p, ∑ l : L, ∑ p', f p * f p' * (if p ∈ l ∧ p' ∈ l then (1 : ℝ) else 0) =
      ProjectivePlane.order P L * f p ^ 2 + f p * ∑ p', f p' := by
    intro p
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, h1, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ p), Finset.mul_sum]
    simp only [mul_one]
    ring
  rw [Finset.sum_congr rfl fun p _ => h3 p, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, sq (∑ p, f p)]

theorem deg_incidenceGraph (x : P ⊕ L) :
    Spectral.deg (incidenceGraph P L) x = ProjectivePlane.order P L + 1 := by
  classical
  rw [Spectral.deg, Fintype.sum_sum_type]
  rcases x with p | l
  · have h2 := ProjectivePlane.lineCount_eq (L := L) p
    rw [lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype] at h2
    simp only [incidenceGraph_inl_inl, ite_false, Finset.sum_const_zero, zero_add,
      incidenceGraph_inl_inr]
    rw [Finset.sum_boole, h2]
    push_cast; ring
  · have h2 := ProjectivePlane.pointCount_eq (P := P) l
    rw [pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype] at h2
    simp only [incidenceGraph_inr_inr, ite_false, Finset.sum_const_zero, add_zero,
      incidenceGraph_inr_inl]
    rw [Finset.sum_boole, h2]
    push_cast; ring

/-- **The spectral gap of a projective plane** (Feit, Higman): the incidence graph of a projective
plane of order `q` has spectral gap at least `1 - √q / (q + 1)`. -/
theorem hasGap_incidenceGraph :
    Spectral.HasGap (incidenceGraph P L)
      (1 - √(ProjectivePlane.order P L) / (ProjectivePlane.order P L + 1)) := by
  classical
  intro h hh
  set q : ℝ := (ProjectivePlane.order P L : ℝ) with hq
  have hq0 : 0 < q := by
    rw [hq]; exact Nat.cast_pos.2 (zero_lt_one.trans (ProjectivePlane.one_lt_order P L))
  set f : P → ℝ := fun p => h (Sum.inl p) with hf
  set g : L → ℝ := fun l => h (Sum.inr l) with hg
  set A : L → ℝ := fun l => ∑ p, if p ∈ l then f p else 0 with hA
  set s := ∑ p, f p with hs
  have hdeg : ∀ x : P ⊕ L, Spectral.deg (incidenceGraph P L) x = q + 1 := deg_incidenceGraph
  have hgs : ∑ l, g l = -s := by
    simp only [hdeg, ← Finset.mul_sum, Fintype.sum_sum_type] at hh
    have := (mul_eq_zero.1 hh).resolve_left (by positivity)
    linarith
  have hnorm : Spectral.degNormSq (incidenceGraph P L) h =
      (q + 1) * (∑ p, f p ^ 2 + ∑ l, g l ^ 2) := by
    simp only [Spectral.degNormSq, hdeg, ← Finset.mul_sum, Fintype.sum_sum_type]
    rfl
  have hadj : Spectral.adjForm (incidenceGraph P L) h = 2 * ∑ l, A l * g l := by
    have h1 : ∑ l, A l * g l = ∑ l, ∑ p, if p ∈ l then f p * g l else 0 := by
      simp only [hA, Finset.sum_mul, ite_mul, zero_mul]
    rw [Spectral.adjForm, Fintype.sum_sum_type]
    simp only [Fintype.sum_sum_type, incidenceGraph_inl_inl, incidenceGraph_inl_inr,
      incidenceGraph_inr_inl, incidenceGraph_inr_inr, ite_false, Finset.sum_const_zero, zero_add,
      add_zero]
    rw [Finset.sum_comm, h1, two_mul]
    congr 1
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun p _ => by
      split_ifs
      · exact mul_comm _ _
      · rfl
  have hA2 : ∑ l, A l ^ 2 = q * ∑ p, f p ^ 2 + s ^ 2 := sum_sq_sum_line f
  have hAs : ∑ l, A l = (q + 1) * s := by
    simp only [hA]
    rw [Finset.sum_comm, hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h2 := hdeg (Sum.inl p)
    simp only [Spectral.deg, Fintype.sum_sum_type, incidenceGraph_inl_inl, ite_false,
      Finset.sum_const_zero, zero_add, incidenceGraph_inl_inr] at h2
    rw [← h2, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by rw [ite_mul, one_mul, zero_mul]
  set n : ℝ := (Fintype.card L : ℝ) with hn
  have hnq : n = q ^ 2 + q + 1 := by
    rw [hn, ProjectivePlane.card_lines P L]; push_cast; rfl
  have hr : √q ^ 2 = q := Real.sq_sqrt hq0.le
  have hr0 : 0 < √q := Real.sqrt_pos.2 hq0
  set r := √q with hrdef
  -- the square of `A f - √q g + c` for a suitable constant `c`
  have hsq : ∀ c : ℝ, ∑ l, (A l - r * g l + c) ^ 2 = q * ∑ p, f p ^ 2 + s ^ 2 +
      q * ∑ l, g l ^ 2 - 2 * r * ∑ l, A l * g l + n * c ^ 2 + 2 * c * s * (q + 1 + r) := by
    intro c
    have h1 : ∀ l, (A l - r * g l + c) ^ 2 = A l ^ 2 + r ^ 2 * g l ^ 2 - 2 * r * (A l * g l) +
        c ^ 2 + 2 * c * A l - 2 * c * r * g l := fun l => by ring
    simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hA2, hAs, hgs,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hr]
    ring
  have hn0 : 0 < n := by rw [hnq]; positivity
  have h1 := hsq (-(s * (q + 1 + r) / n))
  have h2 : 0 ≤ ∑ l, (A l - r * g l + -(s * (q + 1 + r) / n)) ^ 2 :=
    Finset.sum_nonneg fun l _ => sq_nonneg _
  have h3 : s ^ 2 + n * (-(s * (q + 1 + r) / n)) ^ 2 +
      2 * (-(s * (q + 1 + r) / n)) * s * (q + 1 + r) ≤ 0 := by
    have h4 : s ^ 2 + n * (-(s * (q + 1 + r) / n)) ^ 2 +
        2 * (-(s * (q + 1 + r) / n)) * s * (q + 1 + r) =
        s ^ 2 * ((n - (q + 1 + r) ^ 2) / n) := by
      field_simp; ring
    rw [h4]
    refine mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (div_nonpos_of_nonpos_of_nonneg ?_ hn0.le)
    rw [hnq]
    nlinarith
  have h4 : 2 * r * ∑ l, A l * g l ≤ r * (r * (∑ p, f p ^ 2 + ∑ l, g l ^ 2)) := by
    have h5 : r * (r * (∑ p, f p ^ 2 + ∑ l, g l ^ 2)) =
        q * ∑ p, f p ^ 2 + q * ∑ l, g l ^ 2 := by
      rw [← mul_assoc, ← sq, hr]; ring
    rw [h5]
    linarith
  have h5 : 2 * ∑ l, A l * g l ≤ r * (∑ p, f p ^ 2 + ∑ l, g l ^ 2) :=
    le_of_mul_le_mul_left (by linarith) hr0
  rw [Spectral.energy_eq, hnorm, hadj]
  have h6 : (1 - r / (q + 1)) * ((q + 1) * (∑ p, f p ^ 2 + ∑ l, g l ^ 2)) =
      (q + 1) * (∑ p, f p ^ 2 + ∑ l, g l ^ 2) - r * (∑ p, f p ^ 2 + ∑ l, g l ^ 2) := by
    field_simp
  rw [h6]
  linarith

end Plane

/-! ### Complexes of dimension two -/

variable {α : Type*} [LinearOrder α] [Fintype α] {S : Set (Finset α)}

/-- For the weight that counts the facets, the weighted link graphs of the faces of codimension two
are the link graphs with the weights `0` and `1`. -/
theorem linkWeight_topWeight_one (hS : IsLowerSet S) {N : ℕ}
    (hN : ∀ s ∈ S, ∃ t ∈ S, s ⊆ t ∧ #t = N) {σ : Finset α} (hσ : #σ + 2 = N) :
    linkWeight (topWeight hS hN (fun _ => 1) fun _ => one_pos) σ =
      WeightedGraph.ofGraph (linkGraph S σ) := by
  funext u v
  by_cases h : (linkGraph S σ).Adj u v
  · rw [WeightedGraph.ofGraph, ite_eq_left h, linkWeight, ite_eq_left ⟨h.1, h.2.1, h.2.2.1⟩]
    refine topWeight_of_card hS hN _ _ h.2.2.2 ?_
    rw [Finset.card_insert_of_notMem (by simp [h.1, h.2.1]),
      Finset.card_insert_of_notMem h.2.2.1, hσ]
  · rw [WeightedGraph.ofGraph, ite_eq_right h]
    by_contra h1
    exact h (linkWeight_ne_zero_iff.1 h1)

/-- The number `1 - √q / (q + 1)` is larger than `1 / 2` for `q > 1`. -/
theorem half_lt_planeGap {q : ℝ} (hq : 1 < q) : 1 / 2 < 1 - √q / (q + 1) := by
  have h1 : √q ^ 2 = q := Real.sq_sqrt (by linarith)
  have h2 : 1 < √q := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hq
  have h3 : √q / (q + 1) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by linarith) two_pos]
    nlinarith [sq_pos_of_pos (sub_pos.2 h2)]
  linarith

/-- **Garland's theorem in dimension two**: let `S` be a finite complex in which every edge lies in
a triangle and the link of every vertex is the incidence graph of a projective plane. Then `H̃_1(S;
ℚ) = 0`. The vertices of `α` outside of the link are isolated vertices of `linkGraph S {v}`, so that
the hypothesis is that this graph is the image of the incidence graph under an embedding. -/
theorem hZero_of_projectivePlane_links (hS : IsLowerSet S)
    (hpure : ∀ s ∈ S, #s = 2 → ∃ t ∈ S, s ⊆ t ∧ #t = 3)
    (hlink : ∀ v, {v} ∈ S → ∃ (P L : Type) (_ : Fintype P) (_ : Fintype L) (_ : Membership P L)
      (_ : ProjectivePlane P L) (f : P ⊕ L ↪ α), linkGraph S {v} = (incidenceGraph P L).map f) :
    HZero ℚ S 1 := by
  refine garland S (fun s hs t ht => hS ht hs) 2 one_le_two hpure fun σ hσ hc => ?_
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hc
  obtain ⟨P, L, _, _, _, _, f, hf⟩ := hlink v hσ
  refine ⟨_, ?_, hf ▸ Spectral.hasGap_map f (hasGap_incidenceGraph (P := P) (L := L))⟩
  have h1 := half_lt_planeGap (q := ProjectivePlane.order P L)
    (by exact_mod_cast ProjectivePlane.one_lt_order P L)
  norm_num at h1 ⊢
  linarith

/-- The spectral form: in a pure two-dimensional complex in which the link of every vertex is the
incidence graph of a projective plane of order at least `q ≥ 1`, all eigenvalues of the Laplacian in
degree `1` are at least `1 - 2 √q / (q + 1)`, for the balanced weight that is `1` on the triangles.
-/
theorem hasSpectralBound_of_projectivePlane_links (hS : IsLowerSet S)
    (hN : ∀ s ∈ S, ∃ t ∈ S, s ⊆ t ∧ #t = 3) {q : ℕ} (hq : 1 ≤ q)
    (hlink : ∀ v, {v} ∈ S → ∃ (P L : Type) (_ : Fintype P) (_ : Fintype L) (_ : Membership P L)
      (_ : ProjectivePlane P L) (f : P ⊕ L ↪ α), q ≤ ProjectivePlane.order P L ∧
        linkGraph S {v} = (incidenceGraph P L).map f) :
    HasSpectralBound (topWeight hS hN (fun _ => 1) fun _ => one_pos) 2
      (1 - 2 * √q / (q + 1)) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hB := fun n (hn : n < 3) => isBalanced_topWeight hS hN (fun _ => 1) (fun _ => one_pos) hn
  have key := hasSpectralBound_of_linkGap (k := 1) (hB 1 (by norm_num)) (hB 2 (by norm_num))
    (μ := 1 - √q / (q + 1)) (fun σ hσ hc => ?_) (by
      have : 0 ≤ √(q : ℝ) / (q + 1) := by positivity
      linarith)
  · refine key.mono (le_of_eq ?_)
    push_cast; ring
  · rw [linkWeight_topWeight_one hS hN (by omega), WeightedGraph.hasGap_ofGraph_iff]
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hc
    obtain ⟨P, L, _, _, _, _, f, hqP, hf⟩ := hlink v hσ
    rw [hf]
    refine (Spectral.hasGap_map f (hasGap_incidenceGraph (P := P) (L := L))).mono ?_
    have h1 : (q : ℝ) ≤ ProjectivePlane.order P L := by exact_mod_cast hqP
    set Q : ℝ := (ProjectivePlane.order P L : ℝ)
    have h2 : √(q : ℝ) ^ 2 = q := Real.sq_sqrt (by linarith)
    have h3 : √Q ^ 2 = Q := Real.sq_sqrt (by linarith)
    have h4 : √(q : ℝ) ≤ √Q := Real.sqrt_le_sqrt h1
    have h5 : 1 ≤ √(q : ℝ) := Real.one_le_sqrt.2 hq1
    have h6 : √Q / (Q + 1) ≤ √q / (q + 1) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 (one_le_mul_of_one_le_of_one_le h5
        (h5.trans h4)))]
    linarith

end TopComb.Laplacian
