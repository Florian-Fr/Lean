module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TopComb.Combinatorics.CyclicTriples
public import TopComb.Combinatorics.MultipartiteCopies
import TopComb.Convex.SecondSelection

/-!
# Chapter 9: The second selection lemma

J. Matoušek, *Lectures on Discrete Geometry*, Section 9.2, pp. 210–215.

The `X`-simplices of a finite set `X ⊆ ℝ^d` are given by the subsets of `d + 1` points of `X`. A
`k`-uniform hypergraph is given by the finite set of its edges. The copies of the complete
`k`-partite hypergraph with `t` vertices in each class are the elements of
`TopComb.multipartiteCopies F k t`; they are counted by their sets of edges.
-/

public section

open Finset TopComb

namespace LecturesOnDiscreteGeometry

variable {d : ℕ}

/-- Subsets of `X` as sets of elements of the type `X`. -/
private theorem exists_family (X : Finset (EuclideanSpace ℝ (Fin d)))
    {F : Finset (Finset (EuclideanSpace ℝ (Fin d)))} (hF : F ⊆ X.powersetCard (d + 1)) :
    ∃ F' : Finset (Finset X), #F' = #F ∧ (∀ S ∈ F', #S = d + 1) ∧
      ∀ a, {S | S ∈ F' ∧ a ∈ convexHull ℝ
          (((↑) : X → EuclideanSpace ℝ (Fin d)) '' (S : Set X))}.ncard ≤
        {S | S ∈ F ∧ a ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))}.ncard := by
  classical
  let e : Finset X ↪ Finset (EuclideanSpace ℝ (Fin d)) :=
    ⟨fun s => s.map (Function.Embedding.subtype _), map_injective _⟩
  let F' : Finset (Finset X) := {s | e s ∈ F}
  have hmap : F'.map e = F := by
    ext S
    simp only [mem_map, F', mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact hs
    · intro hS
      have h : e (S.subtype (· ∈ X)) = S :=
        subtype_map_of_mem fun x hx => (mem_powersetCard.1 (hF hS)).1 hx
      exact ⟨_, h.symm ▸ hS, h⟩
  refine ⟨F', by rw [← hmap, card_map], fun s hs => ?_, fun a => ?_⟩
  · have h1 := (mem_powersetCard.1 (hF (mem_filter.1 hs).2)).2
    rwa [show e s = s.map (Function.Embedding.subtype _) from rfl, card_map] at h1
  · refine Set.ncard_le_ncard_of_injOn e (fun s hs => ⟨(mem_filter.1 hs.1).2, ?_⟩)
      e.injective.injOn (F.finite_toSet.subset fun S hS => hS.1)
    have h1 : ((e s : Finset _) : Set (EuclideanSpace ℝ (Fin d))) = (↑) '' (s : Set X) := by
      simp [e]
    rw [h1]
    exact hs.2

/-- **Theorem 9.2.1** (p. 211), the second selection lemma. For every `d` there are `c > 0` and `s`
such that the following holds for every finite set `X ⊆ ℝ^d` of `n` points: if `F` is a family of
`α C(n, d + 1)` of the `X`-simplices, then some point lies in at least `c α^s C(n, d + 1)` simplices
of `F`. One can take `s ≤ (2 d + 1)^(d + 1)`. -/
theorem theorem_9_2_1 (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ s : ℕ, 0 < s ∧ s ≤ (2 * d + 1) ^ (d + 1) ∧
      ∀ (X : Finset (EuclideanSpace ℝ (Fin d))), ∀ F ⊆ X.powersetCard (d + 1),
        ∀ α : ℝ, 0 ≤ α → (#F : ℝ) = α * (#X).choose (d + 1) →
        ∃ a : EuclideanSpace ℝ (Fin d), c * α ^ s * (#X).choose (d + 1) ≤
          {S | S ∈ F ∧ a ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))}.ncard := by
  obtain ⟨c, hc, s, hs, hs', h⟩ := exists_second_selection.{0, 0} d
  refine ⟨c, hc, s, hs, hs', fun X F hF α hα hcard => ?_⟩
  obtain ⟨F', h1, h2, h3⟩ := exists_family X hF
  obtain ⟨a, ha⟩ := h (by simp) ((↑) : X → EuclideanSpace ℝ (Fin d)) F' h2 α hα
    (by rw [h1, hcard, Fintype.card_coe])
  rw [Fintype.card_coe] at ha
  exact ⟨a, ha.trans (Nat.cast_le.2 (h3 a))⟩

/-- **Exponents in the second selection lemma** (p. 211). The number `s = t^(d + 1) - d` is an
exponent for which the second selection lemma holds in `ℝ^d` if `t ≥ d + 1` and `t` or `t + 1` is a
prime number. For `d = 1, 2, 3` this gives `s = 3, 25, 253`. -/
theorem page_211_exponent {d t : ℕ} (hdt : d + 1 ≤ t) (ht : t.Prime ∨ (t + 1).Prime) :
    ∃ c : ℝ, 0 < c ∧ ∀ (X : Finset (EuclideanSpace ℝ (Fin d))), ∀ F ⊆ X.powersetCard (d + 1),
      ∀ α : ℝ, 0 ≤ α → (#F : ℝ) = α * (#X).choose (d + 1) →
      ∃ a : EuclideanSpace ℝ (Fin d), c * α ^ (t ^ (d + 1) - d) * (#X).choose (d + 1) ≤
        {S | S ∈ F ∧ a ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))}.ncard := by
  have hC := selectionConstant_pos hdt
  refine ⟨1 / (selectionConstant d t * ((d + 1 : ℝ) ^ (d + 1)) ^ (t ^ (d + 1) - d)), by positivity,
    fun X F hF α hα hcard => ?_⟩
  obtain ⟨F', h1, h2, h3⟩ := exists_family X hF
  obtain ⟨a, ha⟩ := exists_div_mul_le_ncard_mem_convexHull (by simp) hdt ht
    ((↑) : X → EuclideanSpace ℝ (Fin d)) h2 hα (by rw [h1, hcard, Fintype.card_coe])
  rw [Fintype.card_coe] at ha
  refine ⟨a, le_trans (le_of_eq ?_) (ha.trans (Nat.cast_le.2 (h3 a)))⟩
  rw [div_pow]
  field_simp

/-- **Dense hypergraphs without complete subhypergraphs** (p. 212). For every `n ≥ 3` there is a
system of more than half of all triples of an `n`-element set such that no set of four or more
elements has all its triples in the system. The system contains at least `(5 / 9) C(n, 3)` triples.
-/
theorem page_212_triples {n : ℕ} (hn : 3 ≤ n) :
    ∃ F ⊆ powersetCard 3 (univ : Finset (Fin n)), n.choose 3 < 2 * #F ∧
      5 * n.choose 3 ≤ 9 * #F ∧ ∀ T : Finset (Fin n), 4 ≤ #T → ¬ powersetCard 3 T ⊆ F := by
  obtain ⟨F, hF, h1, h2⟩ := exists_dense_triples (Fin n)
  rw [Fintype.card_fin] at h1
  have := Nat.choose_pos hn
  exact ⟨F, hF, by omega, h1, h2⟩

/-- **Theorem 9.2.2** (p. 213), the theorem of Erdős and Simonovits. For all `d` and `t ≥ 1` there
are constants `C` and `c > 0` such that every `(d + 1)`-uniform hypergraph with `n` vertices and
`α C(n, d + 1)` edges, where `C n^(-1 / t^d) ≤ α ≤ 1`, contains at least
`c α^(t^(d + 1)) n^((d + 1) t)` copies of the complete `(d + 1)`-partite hypergraph with `t`
vertices in each class. -/
theorem theorem_9_2_2 (d : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (F : Finset (Finset V)), (∀ S ∈ F, #S = d + 1) → ∀ α : ℝ, α ≤ 1 →
      (#F : ℝ) = α * (Fintype.card V).choose (d + 1) →
      C * (Fintype.card V : ℝ) ^ (-1 / (t : ℝ) ^ d) ≤ α →
      c * α ^ t ^ (d + 1) * (Fintype.card V : ℝ) ^ ((d + 1) * t) ≤
        #(multipartiteCopies F (d + 1) t) := by
  have hB := boxConstant_pos d t
  have hB' := boxConstant_pos (d + 1) t
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  set K : ℝ := (((d + 1 : ℕ) : ℝ) ^ (d + 1)) with hK
  have hK0 : 0 < K := by positivity
  set C : ℝ := (d + 1) + 2 * t * boxConstant d t * K ^ t ^ d with hC
  have hC1 : (d + 1 : ℝ) ≤ C := by
    rw [hC]
    exact le_add_of_nonneg_right (by positivity)
  have hC0 : 0 < C := by positivity
  refine ⟨C, hC0, 1 / (K ^ t ^ (d + 1) * (boxConstant (d + 1) t * ((d + 1) * t).factorial)),
    by positivity, fun {V} _ _ F hF α hα1 hcard hα => ?_⟩
  rcases (Fintype.card V).eq_zero_or_pos with hn | hn
  · rw [hn, Nat.cast_zero, zero_pow (Nat.mul_ne_zero (Nat.succ_ne_zero d) (by omega)), mul_zero]
    positivity
  have hn' : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have hα0 : 0 ≤ α := le_trans (by positivity) hα
  have h1 : C ≤ α ^ t ^ d * Fintype.card V := by
    have h2 : (C * (Fintype.card V : ℝ) ^ (-1 / (t : ℝ) ^ d)) ^ t ^ d ≤ α ^ t ^ d := by gcongr
    have h3 : ((Fintype.card V : ℝ) ^ (-1 / (t : ℝ) ^ d)) ^ t ^ d = (Fintype.card V : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le, Nat.cast_pow,
        div_mul_cancel₀ _ (by positivity), Real.rpow_neg_one]
    rw [mul_pow, h3, ← div_eq_mul_inv, div_le_iff₀ hn'] at h2
    refine le_trans (le_self_pow₀ ?_ (pow_pos ht d).ne') h2
    linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hdn : d + 1 ≤ Fintype.card V := by
    have h2 : α ^ t ^ d * Fintype.card V ≤ 1 * Fintype.card V := by
      gcongr
      exact pow_le_one₀ hα0 hα1
    have h3 : ((d + 1 : ℕ) : ℝ) ≤ Fintype.card V := by
      push_cast
      linarith
    exact_mod_cast h3
  have h := pow_div_le_card_multipartiteCopies (t := t) (by omega) hF hα0 hdn hcard.ge (by
    rw [Nat.add_sub_cancel, ← hK, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine le_trans ?_ h1
    rw [hC]
    exact le_add_of_nonneg_left (by positivity))
  refine le_trans (le_of_eq ?_) h
  rw [← hK, div_pow]
  field_simp

/-- **Hypergraphs with many edges contain complete multipartite hypergraphs** (p. 212). For all `d`
and `t ≥ 1` there is a constant `C` such that every `(d + 1)`-uniform hypergraph with `n ≥ 1`
vertices and at least `C n^(d + 1 - 1 / t^d)` edges contains a complete `(d + 1)`-partite hypergraph
with `t` vertices in each class. -/
theorem page_212_multipartite (d : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
      (F : Finset (Finset V)), (∀ S ∈ F, #S = d + 1) →
      C * (Fintype.card V : ℝ) ^ ((d + 1 : ℕ) - 1 / (t : ℝ) ^ d) ≤ #F →
      ∃ E ⊆ F, IsCompleteMultipartite (d + 1) t E := by
  obtain ⟨C, hC, c, hc, h⟩ := theorem_9_2_2 d ht
  refine ⟨C, hC, fun {V} _ _ _ F hF hcard => ?_⟩
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hFpos : (0 : ℝ) < #F := lt_of_lt_of_le (by positivity) hcard
  have hFle : #F ≤ (Fintype.card V).choose (d + 1) := by
    rw [← card_univ, ← card_powersetCard]
    exact card_le_card fun S hS => mem_powersetCard.2 ⟨subset_univ _, hF S hS⟩
  have hch : (0 : ℝ) < (Fintype.card V).choose (d + 1) :=
    lt_of_lt_of_le hFpos (by exact_mod_cast hFle)
  have h1 := h F hF (#F / (Fintype.card V).choose (d + 1))
    ((div_le_one hch).2 (by exact_mod_cast hFle)) (div_mul_cancel₀ _ hch.ne').symm (by
      rw [le_div_iff₀ hch]
      refine le_trans ?_ hcard
      have h2 : ((Fintype.card V).choose (d + 1) : ℝ) ≤ (Fintype.card V : ℝ) ^ (d + 1) := by
        exact_mod_cast Nat.choose_le_pow _ _
      rw [mul_assoc, sub_eq_neg_add, Real.rpow_add hn, Real.rpow_natCast, neg_div]
      gcongr)
  have h3 : (0 : ℝ) < #(multipartiteCopies F (d + 1) t) := lt_of_lt_of_le (by positivity) h1
  obtain ⟨E, hE⟩ := card_pos.1 (Nat.cast_pos.1 h3)
  exact ⟨E, mem_multipartiteCopies.1 hE⟩

/-- **Hypergraphs of positive density** (p. 213). For all `d`, `t ≥ 1` and `β > 0` there are `γ > 0`
and `n₀` such that every `(d + 1)`-uniform hypergraph with `n ≥ n₀` vertices and at least
`β C(n, d + 1)` edges contains at least the fraction `γ` of all copies of the complete
`(d + 1)`-partite hypergraph with `t` vertices in each class that the complete hypergraph on the
same vertices contains. -/
theorem page_213_density (d : ℕ) {t : ℕ} (ht : 1 ≤ t) {β : ℝ} (hβ : 0 < β) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (F : Finset (Finset V)), (∀ S ∈ F, #S = d + 1) → n₀ ≤ Fintype.card V →
      β * (Fintype.card V).choose (d + 1) ≤ #F →
      γ * #(multipartiteCopies (powersetCard (d + 1) (univ : Finset V)) (d + 1) t) ≤
        #(multipartiteCopies F (d + 1) t) := by
  have hB' := boxConstant_pos (d + 1) t
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  set K : ℝ := (((d + 1 : ℕ) : ℝ) ^ (d + 1)) with hK
  have hK0 : 0 < K := by positivity
  have hδ : 0 < (β / K) ^ t ^ d := by positivity
  obtain ⟨m, hm⟩ := exists_nat_ge (2 * t * (boxConstant d t : ℝ) / (β / K) ^ t ^ d)
  refine ⟨(β / K) ^ t ^ (d + 1) / (boxConstant (d + 1) t * ((d + 1) * t).factorial),
    by positivity, max m (d + 1), fun {V} _ _ F hF hn hcard => ?_⟩
  refine le_trans ?_ (pow_div_le_card_multipartiteCopies (t := t) (by omega) hF hβ.le
    ((le_max_right _ _).trans hn) hcard ?_)
  · gcongr
    exact_mod_cast card_multipartiteCopies_le _ _ _
  · rw [div_le_iff₀ hδ, mul_comm (m : ℝ)] at hm
    refine hm.trans ?_
    have : (m : ℝ) ≤ Fintype.card V := by exact_mod_cast (le_max_left _ _).trans hn
    rw [Nat.add_sub_cancel]
    gcongr

end LecturesOnDiscreteGeometry
