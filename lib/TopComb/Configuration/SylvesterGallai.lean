module

public import TopComb.Configuration.CollinearTriples
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Theorems of Sylvester–Gallai type over fields of characteristic zero

Let `S` be a finite set of points of an affine space over a field of characteristic zero. A line is
special if it contains at least three points of `S`, and ordinary if it contains exactly two.

## Main results

* `finrank_vectorSpan_add_one_mul_le`: if for each point of `S` at least `s` other points are on
  special lines with it, then `(s + 4) (dim S + 1) ≤ 4 |S|` for the affine dimension `dim S`.
* `finrank_vectorSpan_add_one_lt`: `dim S + 1 < 4 / δ` for `δ`-Sylvester–Gallai configurations.
* `coplanar_of_forall_exists_collinear` (**Kelly's theorem**): if every line through two points of
  `S` contains a third point of `S`, the points of `S` are coplanar.
* `exists_ordinary_line`: the dual form of Kelly's theorem.
* `exists_subset_finrank_vectorSpan_lt`: if at least `δ |S| ^ 2` pairs of points are on special
  lines, at least `δ |S|` of the points have an affine span of dimension less than `8 / δ`.

## References

* L. M. Kelly, *A resolution of the Sylvester–Gallai problem of J.-P. Serre*, Discrete Comput.
  Geom. 1 (1986), 101–104.
* Z. Dvir, S. Saraf, A. Wigderson, *Improved rank bounds for design matrices and a new proof of
  Kelly's theorem*, Forum of Mathematics, Sigma 2 (2014), e4, arXiv:1211.0330.
-/

@[expose] public section

open Finset Module

namespace TopComb.Configuration

variable {K E P : Type*} [Field K] [AddCommGroup E] [Module K E] [AddTorsor E P]

section Homogenize

variable (K) in
/-- The vector `(1, p - o)` of a point `p` with respect to an origin `o`. -/
def homogenize (o p : P) : K × E := (1, p -ᵥ o)

theorem homogenize_ne_smul (o : P) (p q : P) (hpq : p ≠ q) (c : K) :
    homogenize K o p ≠ c • homogenize K o q := by
  intro h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [homogenize, Prod.smul_mk, smul_eq_mul, mul_one] at h1 h2
  rw [← h1, one_smul] at h2
  exact hpq (vsub_left_injective o h2)

/-- Collinear points have linearly dependent vectors `(1, p - o)`. -/
theorem isTriple_homogenize (o : P) {p q r : P} (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q)
    (h : Collinear K {p, q, r}) : IsTriple K (homogenize K o) p q r := by
  refine ⟨hpq, hrp, hrq, ?_⟩
  have h1 : r ∈ line[K, p, q] := h.mem_affineSpan_of_mem_of_ne (p₁ := p) (p₂ := q) (p₃ := r)
    (by simp) (by simp) (by simp) hpq
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 h1
  refine Submodule.mem_span_pair.2 ⟨1 - t, t, ?_⟩
  simp only [homogenize, Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk_add_mk, sub_add_cancel,
    AffineMap.lineMap_apply, vadd_vsub_assoc]
  refine Prod.ext rfl ?_
  dsimp only
  rw [show q -ᵥ o = (q -ᵥ p) + (p -ᵥ o) from (vsub_add_vsub_cancel q p o).symm]
  module

/-- The affine dimension of a finite set is one less than the dimension of the span of its vectors
`(1, p - o)`. -/
theorem finrank_vectorSpan_add_one_le (o : P) {S : Set P} (hS : S.Finite) (hne : S.Nonempty) :
    finrank K (vectorSpan K S) + 1 ≤ finrank K (Submodule.span K (homogenize K o '' S)) := by
  set W := Submodule.span K (homogenize K o '' S) with hW
  have hWfin : FiniteDimensional K W := FiniteDimensional.span_of_finite K (hS.image _)
  let φ : W →ₗ[K] K := (LinearMap.fst K K E).domRestrict W
  have hrange : finrank K (LinearMap.range φ) = 1 := by
    obtain ⟨p, hp⟩ := hne
    have h1 : LinearMap.range φ = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro c
      refine ⟨c • ⟨homogenize K o p, Submodule.subset_span ⟨p, hp, rfl⟩⟩, ?_⟩
      simp [φ, homogenize]
    rw [h1, finrank_top, finrank_self]
  have hmem : ∀ v ∈ vectorSpan K S, ((0, v) : K × E) ∈ W := by
    intro v hv
    have h1 : vectorSpan K S ≤ W.comap (LinearMap.inr K K E) := by
      rw [vectorSpan, Submodule.span_le]
      rintro _ ⟨p, hp, q, hq, rfl⟩
      have h2 := W.sub_mem (Submodule.subset_span ⟨p, hp, rfl⟩)
        (Submodule.subset_span (s := homogenize K o '' S) ⟨q, hq, rfl⟩)
      simpa [homogenize] using h2
    exact h1 hv
  let ψ : vectorSpan K S →ₗ[K] LinearMap.ker φ :=
    LinearMap.codRestrict _ (LinearMap.codRestrict W
      ((LinearMap.inr K K E).domRestrict (vectorSpan K S)) fun v => hmem v v.2) fun v => by
        rw [LinearMap.mem_ker]
        rfl
  have hψ : Function.Injective ψ := by
    intro v w h
    have h1 : ((0, (v : E)) : K × E) = (0, (w : E)) :=
      congrArg (fun z : LinearMap.ker φ => ((z : W) : K × E)) h
    exact Subtype.ext (congrArg Prod.snd h1)
  have h1 := LinearMap.finrank_le_finrank_of_injective hψ
  have h2 := φ.finrank_range_add_finrank_ker
  omega

end Homogenize

open scoped Classical in
variable (K) in
/-- The points `q ≠ p` of `S` such that the line through `p` and `q` contains a third point of
`S`. -/
noncomputable def specialNeighbors (S : Finset P) (p : P) : Finset P :=
  S.filter fun q => q ≠ p ∧ ∃ r ∈ S, r ≠ p ∧ r ≠ q ∧ Collinear K {p, q, r}

theorem specialNeighbors_subset (o : P) (S : Finset P) (p : P) :
    specialNeighbors K S p ⊆ specialIn K (homogenize K o) S p := by
  classical
  intro q hq
  obtain ⟨hqS, hqp, r, hr, hrp, hrq, h⟩ := Finset.mem_filter.1 hq
  exact mem_specialIn.2 ⟨hqS, r, hr, isTriple_homogenize o hqp.symm hrp hrq h⟩

/-- **Many points on special lines force a small dimension** (Theorem 1.9 of arXiv:1211.0330, with
the constant `4` in place of `12`): let `S` be a nonempty finite set of points of an affine space
over a field of characteristic zero. If for each `p ∈ S` at least `s` other points of `S` are on
lines through `p` with at least three points of `S`, then `(s + 4) (dim S + 1) ≤ 4 |S|`. -/
theorem finrank_vectorSpan_add_one_mul_le [CharZero K] {S : Finset P} (hS : S.Nonempty) {s : ℕ}
    (hs : ∀ p ∈ S, s ≤ (specialNeighbors K S p).card) :
    (s + 4) * (finrank K (vectorSpan K (S : Set P)) + 1) ≤ 4 * S.card := by
  obtain ⟨o, ho⟩ := hS
  exact (Nat.mul_le_mul_left _ (finrank_vectorSpan_add_one_le o S.finite_toSet ⟨o, ho⟩)).trans
    (finrank_span_image_mul_le (homogenize_ne_smul o) S fun p hp =>
      (hs p hp).trans (Finset.card_le_card (specialNeighbors_subset o S p)))

/-- **`δ`-Sylvester–Gallai configurations** (Theorem 1.9 of arXiv:1211.0330, with the constant `4`
in place of `12`): if for each `p ∈ S` at least `δ (|S| - 1)` other points of `S` are on lines
through `p` with at least three points of `S`, the affine dimension of `S` is less than `4 / δ - 1`.
-/
theorem finrank_vectorSpan_add_one_lt [CharZero K] {S : Finset P} {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hs : ∀ p ∈ S, δ * (S.card - 1) ≤ (specialNeighbors K S p).card) :
    (finrank K (vectorSpan K (S : Set P)) : ℝ) + 1 < 4 / δ := by
  rw [lt_div_iff₀ hδ]
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [Finset.coe_empty, vectorSpan_empty, finrank_bot]
    simp only [Nat.cast_zero, zero_add, one_mul]
    linarith
  have h := finrank_vectorSpan_add_one_mul_le hS (s := ⌈δ * (S.card - 1)⌉₊)
    fun p hp => Nat.ceil_le.2 (hs p hp)
  have h1 : ((⌈δ * ((S.card : ℝ) - 1)⌉₊ : ℝ) + 4) *
      ((finrank K (vectorSpan K (S : Set P)) : ℝ) + 1) ≤ 4 * S.card := by exact_mod_cast h
  have h2 := Nat.le_ceil (δ * ((S.card : ℝ) - 1))
  have hn : (1 : ℝ) ≤ S.card := Nat.one_le_cast.2 hS.card_pos
  set d : ℝ := (finrank K (vectorSpan K (S : Set P)) : ℝ) + 1
  have hd : (1 : ℝ) ≤ d := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have h3 : (δ * ((S.card : ℝ) - 1) + 4) * d ≤ 4 * S.card :=
    (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans h1
  by_contra hc
  rw [not_lt] at hc
  nlinarith

/-- **Kelly's theorem** (L. M. Kelly, Discrete Comput. Geom. 1 (1986), 101–104; the case `δ = 1` of
Theorem 1.9 of arXiv:1211.0330): if each line through two points of a finite set `S` of points of an
affine space over a field of characteristic zero contains a third point of `S`, the points of `S`
are coplanar. -/
theorem coplanar_of_forall_exists_collinear [CharZero K] {S : Finset P}
    (h : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∃ r ∈ S, r ≠ p ∧ r ≠ q ∧ Collinear K {p, q, r}) :
    Coplanar K (S : Set P) := by
  classical
  have h1 := finrank_vectorSpan_add_one_lt (K := K) (S := S) one_pos le_rfl fun p hp => by
    have h2 : specialNeighbors K S p = S.erase p := by
      ext q
      simp only [specialNeighbors, Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun h' => ⟨h'.2.1, h'.1⟩, fun h' => ⟨h'.2, h'.1, h p hp q h'.2 h'.1.symm⟩⟩
    rw [h2, one_mul, Finset.card_erase_of_mem hp, Nat.cast_sub (Finset.card_pos.2 ⟨p, hp⟩),
      Nat.cast_one]
  have h3 : finrank K (vectorSpan K (S : Set P)) ≤ 2 := by
    have h4 : ((finrank K (vectorSpan K (S : Set P)) + 1 : ℕ) : ℝ) < (4 : ℕ) := by
      push_cast
      linarith
    have := Nat.cast_lt.1 h4
    omega
  have : FiniteDimensional K (vectorSpan K (S : Set P)) :=
    finiteDimensional_vectorSpan_of_finite K S.finite_toSet
  exact coplanar_iff_finrank_le_two.2 h3

/-- **Existence of ordinary lines** (Kelly's theorem): a finite set of points of an affine space
over a field of characteristic zero that is not contained in a plane has two points such that the
line through them contains no further point of the set. -/
theorem exists_ordinary_line [CharZero K] {S : Finset P} (h : ¬ Coplanar K (S : Set P)) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ ∀ r ∈ S, Collinear K {p, q, r} → r = p ∨ r = q := by
  by_contra hc
  push Not at hc
  exact h (coplanar_of_forall_exists_collinear fun p hp q hq hpq => by
    obtain ⟨r, hr, h1, h2, h3⟩ := hc p hp q hq hpq
    exact ⟨r, hr, h2, h3, h1⟩)

open scoped Classical in
/-- **Many collinear triples on average** (Corollary 1.11 of arXiv:1211.0330, with explicit
constants): if at least `δ |S| ^ 2` pairs of points of `S`, that is, at least `2 δ |S| ^ 2` ordered
pairs, are on lines with at least three points of `S`, then `S` has a subset of at least `δ |S|`
points whose affine dimension is less than `8 / δ`. -/
theorem exists_subset_finrank_vectorSpan_lt [CharZero K] {S : Finset P} {δ : ℝ} (hδ : 0 < δ)
    (hs : 2 * δ * (S.card : ℝ) ^ 2 ≤
      ((S ×ˢ S).filter fun p => p.2 ∈ specialNeighbors K S p.1).card) :
    ∃ S' ⊆ S, δ * S.card ≤ S'.card ∧
      (finrank K (vectorSpan K (S' : Set P)) : ℝ) < 8 / δ := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · refine ⟨∅, Finset.Subset.refl _, by simp, ?_⟩
    rw [Finset.coe_empty, vectorSpan_empty, finrank_bot, Nat.cast_zero]
    positivity
  obtain ⟨o, ho⟩ := hS
  have hn1 : (1 : ℝ) ≤ S.card := Nat.one_le_cast.2 (Finset.card_pos.2 ⟨o, ho⟩)
  -- delete points on few special lines
  have hy : 0 < δ * S.card / 2 := by positivity
  obtain ⟨r, hr⟩ : ∃ r, ⌈δ * S.card / 2⌉₊ = r + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (Nat.ceil_pos.2 hy)).symm⟩
  have hr1 : (r : ℝ) < δ * S.card / 2 := Nat.lt_ceil.1 (by omega)
  have hr2 : δ * S.card / 2 ≤ r + 1 := by
    have := Nat.le_ceil (δ * (S.card : ℝ) / 2)
    rw [hr] at this
    exact_mod_cast this
  obtain ⟨T, hTS, hT, hcard⟩ := exists_subset_forall_le_card
    (homogenize_ne_smul (K := K) o) r Set.univ S
  have h1 : ((S ×ˢ S).filter fun p => p.2 ∈ specialNeighbors K S p.1).card ≤
      Set.ncard {p ∈ (Set.univ : Set (P × P)) | p.1 ∈ S ∧
        p.2 ∈ specialIn K (homogenize K o) S p.1} := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun p hp => ?_) ((S ×ˢ S).finite_toSet.subset fun p hp =>
      Finset.mem_product.2 ⟨hp.2.1, (mem_specialIn.1 hp.2.2).1⟩)
    have hp' := Finset.mem_filter.1 hp
    exact ⟨trivial, (Finset.mem_product.1 hp'.1).1, specialNeighbors_subset o S _ hp'.2⟩
  have h2 : Set.ncard {p ∈ (Set.univ : Set (P × P)) | p.1 ∈ T ∧
      p.2 ∈ specialIn K (homogenize K o) T p.1} ≤ T.card * T.card := by
    rw [← Finset.card_product, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun p hp =>
      Finset.mem_product.2 ⟨hp.2.1, (mem_specialIn.1 hp.2.2).1⟩) (Finset.finite_toSet _)
  have h3 : ((S ×ˢ S).filter fun p => p.2 ∈ specialNeighbors K S p.1).card ≤ S.card * S.card :=
    (Finset.card_filter_le _ _).trans (Finset.card_product _ _).le
  have h4 : (((S ×ˢ S).filter fun p => p.2 ∈ specialNeighbors K S p.1).card : ℝ) ≤
      T.card * T.card + 3 * r * S.card := by exact_mod_cast h1.trans (hcard.trans (by omega))
  have h3' : (((S ×ˢ S).filter fun p => p.2 ∈ specialNeighbors K S p.1).card : ℝ) ≤
      S.card * S.card := by exact_mod_cast h3
  have hTn : (T.card : ℝ) ≤ S.card := Nat.cast_le.2 (Finset.card_le_card hTS)
  set n : ℝ := (S.card : ℝ)
  have hδ2 : 2 * δ ≤ 1 := by
    have : 2 * δ * n ^ 2 ≤ 1 * n ^ 2 := by nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
  have h5 : δ * n ^ 2 / 2 ≤ (T.card : ℝ) ^ 2 := by nlinarith
  have h6 : δ * n ≤ T.card := by
    refine le_of_sq_le_sq ?_ (Nat.cast_nonneg _)
    refine le_trans ?_ h5
    have : 0 ≤ δ * n ^ 2 * (1 - 2 * δ) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  have hTne : T.Nonempty := Finset.card_pos.1 (Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) h6))
  refine ⟨T, hTS, h6, ?_⟩
  have h7 := (Nat.mul_le_mul_left _ (finrank_vectorSpan_add_one_le (K := K) o T.finite_toSet
    hTne)).trans (finrank_span_image_mul_le (homogenize_ne_smul o) T hT)
  have h8 : ((r : ℝ) + 1 + 4) * ((finrank K (vectorSpan K (T : Set P)) : ℝ) + 1) ≤
      4 * T.card := by exact_mod_cast h7
  set d : ℝ := (finrank K (vectorSpan K (T : Set P)) : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  rw [lt_div_iff₀ hδ]
  have h9 : δ * n / 2 * (d + 1) ≤ 4 * n :=
    (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans (h8.trans (by linarith))
  have h10 : n * (δ * (d + 1)) ≤ n * 8 := by nlinarith
  have := le_of_mul_le_mul_left h10 (by linarith)
  nlinarith

end TopComb.Configuration
