module

public import TopComb.EmbeddedComplexes.AlmostEmbedding
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

/-!
# The crossing number inequality for simplicial complexes

Let `K` be a finite simplicial complex with `f_d ≥ (d + 3) f_{d-1}` and `f : |K| → ℝ^{2d}` a
continuous map, `d ≥ 3`. Then at least

`f_d^{d+2} / ((d + 3)^{d+2} f_{d-1}^{d+1})`

unordered pairs of disjoint `d`-faces of `K` have images with a common point. For maps that are
affine on every face this holds for every `d ≥ 1`. For `d = 1` it is the crossing number inequality
for graphs of M. Ajtai, V. Chvátal, M. Newborn, E. Szemerédi and of F. T. Leighton, for straight
line drawings and with the constant `4^{-3}`.

The proof is the usual one. By `faceCount_le_add_crossingPairs` the number of crossing pairs of any
complex is at least `f_d - (d + 2) f_{d-1}`. This is applied to the subcomplex induced on a random
set of vertices, which contains each vertex independently with probability `p`. The expected numbers
of `d`-faces, of `(d-1)`-faces and of crossing pairs of this subcomplex are `p^{d+1} f_d`,
`p^d f_{d-1}` and `p^{2d+2}` times the number of crossing pairs, since a pair of disjoint `d`-faces
has `2 d + 2` vertices. The value `p = (d + 3) f_{d-1} / f_d` gives the inequality. The expectation
is a finite sum over the sets of vertices.

## What is counted

The inequality is stated in Section 1.6 of K. Adiprasito, *Combinatorial Lefschetz theorems beyond
positivity*, arXiv:1812.10454, for the number of pairs of `d`-faces that intersect. The text there
leaves open whether pairs of faces with a common vertex count. Here only pairs of disjoint faces
count, each pair once. This is the smallest of the possible readings, so the lower bound holds for
the other readings as well.

## Main declarations

* `TopComb.EmbeddedComplexes.faceCount_pow_le_crossingPairs`: **the crossing number inequality** for
  continuous maps to `ℝ^{2d}`, `d ≥ 3`, without denominators;
  `TopComb.EmbeddedComplexes.div_le_ncard_crossingPairs` with the quotient.
* `TopComb.EmbeddedComplexes.faceCount_pow_le_crossingPairs_affMap`,
  `TopComb.EmbeddedComplexes.div_le_ncard_crossingPairs_affMap`: the inequality for maps that are
  affine on every face, `d ≥ 1`.
* `TopComb.EmbeddedComplexes.pow_mul_card_le_of_forall_subset`: the average over random sets of
  vertices.

## References

* K. Adiprasito, *Combinatorial Lefschetz theorems beyond positivity*, arXiv:1812.10454.
* M. Ajtai, V. Chvátal, M. M. Newborn, E. Szemerédi, *Crossing-free subgraphs*, Theory and practice
  of combinatorics, North-Holland Math. Stud. 60 (1982), 9–12.
* F. T. Leighton, *Complexity issues in VLSI*, MIT Press, 1983.
-/

@[expose] public section

open Finset

namespace TopComb.EmbeddedComplexes

/-! ### The average over random sets of vertices -/

section Average

variable {V : Type*} [Fintype V] [DecidableEq V] {p : ℝ}

/-- A random subset of `V` that contains each element independently with probability `p` contains
`A` with probability `p ^ #A`. -/
theorem sum_pow_mul_pow_of_subset (p : ℝ) (A : Finset V) :
    ∑ W : Finset V, (if A ⊆ W then p ^ #W * (1 - p) ^ #Wᶜ else 0) = p ^ #A := by
  have h := Finset.prod_add (fun _ => p) (fun i => if i ∈ A then 0 else 1 - p) (univ : Finset V)
  have h1 : ∏ i : V, (p + if i ∈ A then 0 else 1 - p) = p ^ #A := by
    rw [← prod_const, ← prod_subset (subset_univ A)]
    · exact prod_congr rfl fun i hi => by simp [hi]
    · exact fun i _ hi => by simp [hi]
  rw [h1, powerset_univ] at h
  rw [h]
  refine sum_congr rfl fun W _ => ?_
  rw [prod_const, ← compl_eq_univ_sdiff]
  split_ifs with hA
  · rw [prod_congr rfl fun i hi => ite_eq_right fun hiA => mem_compl.1 hi (hA hiA), prod_const]
  · obtain ⟨i, hiA, hiW⟩ := not_subset.1 hA
    have h0 : ∏ i ∈ Wᶜ, (if i ∈ A then (0 : ℝ) else 1 - p) = 0 :=
      prod_eq_zero (mem_compl.2 hiW) (by simp [hiA])
    rw [h0, mul_zero]

/-- The expected number of members of a family of `a`-element sets that lie in a random subset. -/
theorem sum_pow_mul_pow_mul_card_filter {α : Type*} (p : ℝ) (S : Finset α) (v : α → Finset V)
    {a : ℕ} (hv : ∀ s ∈ S, #(v s) = a) :
    ∑ W : Finset V, p ^ #W * (1 - p) ^ #Wᶜ * (#{s ∈ S | v s ⊆ W} : ℝ) = p ^ a * #S := by
  simp_rw [card_filter, Nat.cast_sum, mul_sum]
  rw [sum_comm, mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun s hs => ?_
  rw [← hv s hs, ← sum_pow_mul_pow_of_subset p (v s)]
  refine sum_congr rfl fun W _ => ?_
  split_ifs <;> simp

/-- **The average over random sets of vertices.** Let `A`, `B`, `C` be finite families with vertex
sets of `a`, `b`, `c` elements. If for every set `W` of vertices the number of members of `A` in `W`
is at most `k` times the number of members of `B` in `W` plus the number of members of `C` in `W`,
then `p^a #A ≤ k p^b #B + p^c #C` for all `p ∈ [0, 1]`. -/
theorem pow_mul_card_le_of_forall_subset {α β γ : Type*} {A : Finset α} {B : Finset β}
    {C : Finset γ} {u : α → Finset V} {v : β → Finset V} {w : γ → Finset V} {a b c k : ℕ}
    (hu : ∀ s ∈ A, #(u s) = a) (hv : ∀ s ∈ B, #(v s) = b) (hw : ∀ s ∈ C, #(w s) = c)
    (h : ∀ W : Finset V,
      #{s ∈ A | u s ⊆ W} ≤ k * #{s ∈ B | v s ⊆ W} + #{s ∈ C | w s ⊆ W})
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : p ^ a * #A ≤ k * (p ^ b * #B) + p ^ c * #C := by
  rw [← sum_pow_mul_pow_mul_card_filter p A u hu, ← sum_pow_mul_pow_mul_card_filter p B v hv,
    ← sum_pow_mul_pow_mul_card_filter p C w hw, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun W _ => ?_
  have h1 : (#{s ∈ A | u s ⊆ W} : ℝ) ≤ k * #{s ∈ B | v s ⊆ W} + #{s ∈ C | w s ⊆ W} := by
    exact_mod_cast h W
  have h2 : 0 ≤ p ^ #W * (1 - p) ^ #Wᶜ :=
    mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.2 hp1) _)
  calc _ ≤ p ^ #W * (1 - p) ^ #Wᶜ * (k * #{s ∈ B | v s ⊆ W} + #{s ∈ C | w s ⊆ W}) :=
        mul_le_mul_of_nonneg_left h1 h2
    _ = _ := by ring

/-- The choice of the probability: if `p^{d+1} x ≤ (d + 2) p^d y + p^{2d+2} c` for all
`p ∈ [0, 1]` and `(d + 3) y ≤ x`, then `x^{d+2} ≤ (d + 3)^{d+2} y^{d+1} c`. -/
theorem pow_le_of_forall_pow_mul_le {d x y c : ℕ} (hxy : (d + 3) * y ≤ x) (hy : y = 0 → x = 0)
    (h : ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      p ^ (d + 1) * x ≤ (d + 2 : ℕ) * (p ^ d * y) + p ^ (2 * d + 2) * c) :
    x ^ (d + 2) ≤ (d + 3) ^ (d + 2) * y ^ (d + 1) * c := by
  rcases Nat.eq_zero_or_pos y with hy0 | hy0
  · simp [hy hy0]
  have hx0 : 0 < x := lt_of_lt_of_le (Nat.mul_pos (by omega) hy0) hxy
  have hx : (0 : ℝ) < x := by exact_mod_cast hx0
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy0
  set p : ℝ := (d + 3) * y / x with hp
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 := (div_le_one hx).2 (by exact_mod_cast hxy)
  have hpx : p * x = (d + 3) * y := div_mul_cancel₀ _ hx.ne'
  have h1 : (y : ℝ) ≤ p ^ (d + 2) * c := by
    refine le_of_mul_le_mul_left (a := p ^ d) ?_ (pow_pos hp0 d)
    have h2 := h p hp0.le hp1
    have h3 : p ^ (d + 1) * x = p ^ d * ((d + 3) * y) := by rw [pow_succ, mul_assoc, hpx]
    have h4 : p ^ (2 * d + 2) * (c : ℝ) = p ^ d * (p ^ (d + 2) * c) := by ring
    rw [h3, h4] at h2
    push_cast at h2
    linarith
  have h5 : (y : ℝ) * x ^ (d + 2) ≤ y * ((d + 3) ^ (d + 2) * y ^ (d + 1) * c) := by
    calc (y : ℝ) * x ^ (d + 2) ≤ p ^ (d + 2) * c * x ^ (d + 2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (p * x) ^ (d + 2) * c := by rw [mul_pow]; ring
      _ = _ := by rw [hpx, mul_pow]; ring
  exact_mod_cast le_of_mul_le_mul_left h5 hy'

end Average

/-! ### The crossing number inequality -/

section Crossing

variable {N d m : ℕ} {K : Cx N} {f : (Fin (N + 1) → ℝ) → Fin m → ℝ}

/-- The set of vertices of a pair of faces. -/
def pairVertices (e : Sym2 (Finset (Fin (N + 1)))) : Finset (Fin (N + 1)) :=
  Sym2.lift ⟨fun σ τ => σ ∪ τ, fun σ τ => union_comm σ τ⟩ e

/-- **From the bound with crossing pairs to the crossing number inequality.** Assume that
`f_d(L) ≤ (d + 2) f_{d-1}(L) + #(crossing pairs of f on L)` for all subcomplexes `L` of `K`. If
`(d + 3) f_{d-1}(K) ≤ f_d(K)`, then `f_d^{d+2} ≤ (d + 3)^{d+2} f_{d-1}^{d+1} #(crossing pairs)`. -/
theorem faceCount_pow_le_of_forall_subcomplex (hd : 1 ≤ d)
    (h : ∀ L : Cx N, L.faces ⊆ K.faces → L.toPre.faceCount d ≤
      (d + 2) * L.toPre.faceCount (d - 1) + (crossingPairs L d f).ncard)
    (hK : (d + 3) * K.toPre.faceCount (d - 1) ≤ K.toPre.faceCount d) :
    K.toPre.faceCount d ^ (d + 2) ≤ (d + 3) ^ (d + 2) * K.toPre.faceCount (d - 1) ^ (d + 1) *
      (crossingPairs K d f).ncard := by
  classical
  have hcount (L : Cx N) (j : ℕ) :
      L.toPre.faceCount j = #{σ : Finset (Fin (N + 1)) | σ ∈ L.faces ∧ #σ = j + 1} := by
    rw [PreAbstractSimplicialComplex.faceCount_def, ← Set.ncard_coe_finset]
    congr 1
    ext σ
    simp
  have hpairs (L : Cx N) : (crossingPairs L d f).ncard =
      #{e : Sym2 (Finset (Fin (N + 1))) | e ∈ crossingPairs L d f} := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext σ
    simp
  refine pow_le_of_forall_pow_mul_le hK (fun h0 => ?_) fun p hp0 hp1 => ?_
  · -- a complex without `(d-1)`-faces has no `d`-faces
    rw [hcount, card_eq_zero, filter_eq_empty_iff] at h0 ⊢
    rintro σ - ⟨hσ, hc⟩
    obtain ⟨τ, hτ, hτc⟩ := exists_subset_card_eq (show d - 1 + 1 ≤ #σ by omega)
    exact h0 (mem_univ τ) ⟨K.down_closed σ hσ τ hτ (card_pos.1 (by omega)), hτc⟩
  rw [hcount K d, hcount K (d - 1), hpairs K]
  refine pow_mul_card_le_of_forall_subset (u := id) (v := id) (w := pairVertices)
    (fun s hs => (mem_filter.1 hs).2.2) (fun s hs => ?_) (fun s hs => ?_) (fun W => ?_) hp0 hp1
  · have := (mem_filter.1 hs).2.2
    simp only [id]
    omega
  · obtain ⟨σ, -, τ, -, rfl, h1, h2, h3, -⟩ := (mem_filter.1 hs).2
    change #(σ ∪ τ) = _
    rw [card_union_of_disjoint h3, h1, h2]
    ring
  · let L : Cx N :=
      { faces := {σ | σ ∈ K.faces ∧ σ ⊆ W}
        nonempty_of_mem := fun σ hσ => K.nonempty_of_mem σ hσ.1
        down_closed := fun σ hσ τ hτ hne => ⟨K.down_closed σ hσ.1 τ hτ hne, hτ.trans hσ.2⟩ }
    have hL := h L fun σ hσ => hσ.1
    rw [hcount, hcount, hpairs] at hL
    rw [filter_filter, filter_filter, filter_filter]
    refine le_trans (le_of_eq ?_) (hL.trans (le_of_eq ?_))
    · congr 1
      ext σ
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
    · congr 1
      · congr 2
        ext σ
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
      · congr 1
        ext e
        simp only [mem_filter, mem_univ, true_and]
        induction e using Sym2.ind with | _ σ τ => ?_
        rw [mk_mem_crossingPairs, mk_mem_crossingPairs]
        change _ ↔ _ ∧ σ ∪ τ ⊆ W
        rw [union_subset_iff]
        change ((σ ∈ K.faces ∧ σ ⊆ W) ∧ (τ ∈ K.faces ∧ τ ⊆ W) ∧ _) ↔ _
        tauto

/-- The quotient form of the crossing number inequality. -/
theorem div_le_of_pow_le {x y c : ℕ} (h : x ^ (d + 2) ≤ (d + 3) ^ (d + 2) * y ^ (d + 1) * c) :
    (x : ℝ) ^ (d + 2) / ((d + 3) ^ (d + 2) * y ^ (d + 1)) ≤ c := by
  refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
  rw [mul_comm (c : ℝ)]
  exact_mod_cast h

/-- **The crossing number inequality for simplicial complexes**, without denominators. Let `K` be a
finite simplicial complex, `d ≥ 3`, with `f_d ≥ (d + 3) f_{d-1}`, and let `f : |K| → ℝ^{2d}` be
continuous. Then `f_d^{d+2} ≤ (d + 3)^{d+2} f_{d-1}^{d+1} cr`, where `cr` is the number of unordered
pairs of disjoint `d`-faces of `K` whose images have a common point (`crossingPairs`).

The inequality is due to K. Adiprasito, arXiv:1812.10454, Section 1.6. The text there leaves open
whether pairs of `d`-faces with a common vertex count; they do not count here, and the inequality
with these pairs added follows. The case of dimension `d = 2` is not included for continuous maps,
because the completeness of the van Kampen obstruction needs `d ≥ 3`; for maps that are affine on
every face see `faceCount_pow_le_crossingPairs_affMap`. -/
theorem faceCount_pow_le_crossingPairs (hd : 3 ≤ d) {f : (Fin (N + 1) → ℝ) → Fin (2 * d) → ℝ}
    (hf : ContinuousOn f K.space)
    (hK : (d + 3) * K.toPre.faceCount (d - 1) ≤ K.toPre.faceCount d) :
    K.toPre.faceCount d ^ (d + 2) ≤ (d + 3) ^ (d + 2) * K.toPre.faceCount (d - 1) ^ (d + 1) *
      (crossingPairs K d f).ncard :=
  faceCount_pow_le_of_forall_subcomplex (by omega)
    (fun _ hL => faceCount_le_add_crossingPairs hd (hf.mono (Cx.space_mono hL))) hK

/-- **The crossing number inequality for simplicial complexes** (K. Adiprasito, arXiv:1812.10454,
Section 1.6): for `d ≥ 3`, `f_d ≥ (d + 3) f_{d-1}` and a continuous map `f : |K| → ℝ^{2d}`, at least
`f_d^{d+2} / ((d + 3)^{d+2} f_{d-1}^{d+1})` unordered pairs of disjoint `d`-faces of `K` have images
with a common point. See `faceCount_pow_le_crossingPairs` for the pairs that are counted. -/
theorem div_le_ncard_crossingPairs (hd : 3 ≤ d) {f : (Fin (N + 1) → ℝ) → Fin (2 * d) → ℝ}
    (hf : ContinuousOn f K.space)
    (hK : (d + 3) * K.toPre.faceCount (d - 1) ≤ K.toPre.faceCount d) :
    (K.toPre.faceCount d : ℝ) ^ (d + 2) /
      ((d + 3) ^ (d + 2) * (K.toPre.faceCount (d - 1) : ℝ) ^ (d + 1)) ≤
        (crossingPairs K d f).ncard :=
  div_le_of_pow_le (faceCount_pow_le_crossingPairs hd hf hK)

/-- **The crossing number inequality for maps that are affine on every face**, `d ≥ 1`, without
denominators. Let `p_0, …, p_N ∈ ℝ^{2d}` be any points, and let `cr` be the number of unordered
pairs of disjoint `d`-faces `σ, τ` of `K` for which the convex hulls of the points of `σ` and of `τ`
have a common point. If `f_d ≥ (d + 3) f_{d-1}`, then
`f_d^{d+2} ≤ (d + 3)^{d+2} f_{d-1}^{d+1} cr`. -/
theorem faceCount_pow_le_crossingPairs_affMap (hd : 1 ≤ d) (K : Cx N)
    (p : Fin (N + 1) → Fin (2 * d) → ℝ)
    (hK : (d + 3) * K.toPre.faceCount (d - 1) ≤ K.toPre.faceCount d) :
    K.toPre.faceCount d ^ (d + 2) ≤ (d + 3) ^ (d + 2) * K.toPre.faceCount (d - 1) ^ (d + 1) *
      (crossingPairs K d (affMap p)).ncard :=
  faceCount_pow_le_of_forall_subcomplex hd
    (fun L _ => faceCount_le_add_crossingPairs_affMap hd L p) hK

/-- **The crossing number inequality for maps that are affine on every face**, `d ≥ 1`: at least
`f_d^{d+2} / ((d + 3)^{d+2} f_{d-1}^{d+1})` unordered pairs of disjoint `d`-faces of `K` have images
with a common point, if `f_d ≥ (d + 3) f_{d-1}`. -/
theorem div_le_ncard_crossingPairs_affMap (hd : 1 ≤ d) (K : Cx N)
    (p : Fin (N + 1) → Fin (2 * d) → ℝ)
    (hK : (d + 3) * K.toPre.faceCount (d - 1) ≤ K.toPre.faceCount d) :
    (K.toPre.faceCount d : ℝ) ^ (d + 2) /
      ((d + 3) ^ (d + 2) * (K.toPre.faceCount (d - 1) : ℝ) ^ (d + 1)) ≤
        (crossingPairs K d (affMap p)).ncard :=
  div_le_of_pow_le (faceCount_pow_le_crossingPairs_affMap hd K p hK)

end Crossing

end TopComb.EmbeddedComplexes
