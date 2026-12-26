module

public import TopComb.GTheorem.Compression
public import TopComb.SimplicialPolytopes.Cascade

/-!
# The growth of strongly stable sets of monomials

Macaulay's bound for the number of elements of an order ideal of monomials in consecutive degrees.

* `TopComb.SimplicialPolytopes.quotientBy A v`: the monomials `w` with `w x_v ∈ A`.
* `TopComb.SimplicialPolytopes.IsStableFrom.card_le`: a finite set `A` of monomials of degree
  `i + 1` that is strongly stable in the variables `x_s, x_{s+1}, …` satisfies
  `|A| ≤ |{w | w x_s ∈ A}|^{<i>}`.
* `TopComb.SimplicialPolytopes.IsStableFrom.divisorBound_le`: the equivalent lower bound for the
  number of the elements of `A` that are multiples of `x_s`.
* `TopComb.SimplicialPolytopes.card_succ_le_pseudopower`: **Macaulay's inequality**: a finite order
  ideal with `h_i` elements of degree `i` satisfies `h_{i+1} ≤ h_i^{<i>}` for `i ≥ 1`.

The proof is an induction on the degree and on the number of variables. The bound for the number of
monomials that are not multiples of `x_s` corresponds to a theorem of M. Green on restrictions to
hyperplanes; see M. Green, *Restrictions of linear series to hyperplanes, and some results of
Macaulay and Gotzmann*, in: Algebraic Curves and Projective Geometry, Lecture Notes in Math. 1389,
Springer (1989), 76–86.
-/

@[expose] public section

open Finset TopComb.GTheorem

namespace TopComb.SimplicialPolytopes

variable {r : ℕ}

/-- The monomials `w` with `w x_v ∈ A`. -/
noncomputable def quotientBy (A : Finset (Fin r →₀ ℕ)) (v : Fin r) : Finset (Fin r →₀ ℕ) :=
  A.preimage (· + Finsupp.single v 1) (add_left_injective _).injOn

@[simp] theorem mem_quotientBy {A : Finset (Fin r →₀ ℕ)} {v : Fin r} {w : Fin r →₀ ℕ} :
    w ∈ quotientBy A v ↔ w + Finsupp.single v 1 ∈ A := mem_preimage

theorem exists_eq_add_single {u : Fin r →₀ ℕ} {v : Fin r} (h : u v ≠ 0) :
    ∃ w, u = w + Finsupp.single v 1 :=
  ⟨u - Finsupp.single v 1, (tsub_add_cancel_of_le
    (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h))).symm⟩

theorem card_quotientBy (A : Finset (Fin r →₀ ℕ)) (v : Fin r) :
    (quotientBy A v).card = (A.filter fun u => u v ≠ 0).card := by
  classical
  rw [← card_image_of_injective (quotientBy A v) (add_left_injective (Finsupp.single v 1))]
  congr 1
  ext u
  rw [mem_image, mem_filter]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨mem_quotientBy.mp hw, by simp⟩
  · rintro ⟨hu, h⟩
    obtain ⟨w, rfl⟩ := exists_eq_add_single h
    exact ⟨w, mem_quotientBy.mpr hu, rfl⟩

/-- A set of monomials of degree `i` in the variables `x_s, x_{s+1}, …` that contains with `w x_b`
the monomials `w x_a` for `s ≤ a < b`. -/
structure IsStableFrom (A : Finset (Fin r →₀ ℕ)) (s i : ℕ) : Prop where
  degree_eq : ∀ u ∈ A, u.degree = i
  eq_zero : ∀ u ∈ A, ∀ v : Fin r, (v : ℕ) < s → u v = 0
  mem_of_lt : ∀ (w : Fin r →₀ ℕ) (a b : Fin r), s ≤ a → a < b →
    w + Finsupp.single b 1 ∈ A → w + Finsupp.single a 1 ∈ A

namespace IsStableFrom

variable {A : Finset (Fin r →₀ ℕ)} {s i : ℕ}

theorem eq_empty (h : IsStableFrom A s (i + 1)) (hs : r ≤ s) : A = ∅ := by
  refine eq_empty_of_forall_notMem fun u hu => ?_
  have h1 : u = 0 := Finsupp.ext fun v => h.eq_zero u hu v (by omega)
  have h2 := h.degree_eq u hu
  rw [h1, map_zero] at h2
  omega

theorem quotientBy (h : IsStableFrom A s (i + 1)) (v : Fin r) :
    IsStableFrom (quotientBy A v) s i where
  degree_eq w hw := by
    have := h.degree_eq _ (mem_quotientBy.mp hw)
    rw [map_add, Finsupp.degree_single] at this
    omega
  eq_zero w hw u hu := by
    have := h.eq_zero _ (mem_quotientBy.mp hw) u hu
    rw [Finsupp.add_apply] at this
    omega
  mem_of_lt w a b ha hab hw := by
    rw [mem_quotientBy, add_right_comm] at hw ⊢
    exact h.mem_of_lt _ a b ha hab hw

theorem filter (h : IsStableFrom A s i) {v : Fin r} (hv : (v : ℕ) = s) :
    IsStableFrom (A.filter fun u => u v = 0) (s + 1) i where
  degree_eq u hu := h.degree_eq u (mem_filter.mp hu).1
  eq_zero u hu w hw := by
    obtain ⟨h1, h2⟩ := mem_filter.mp hu
    rcases Nat.lt_succ_iff_lt_or_eq.mp hw with h3 | h3
    · exact h.eq_zero u h1 w h3
    · rwa [show w = v from Fin.ext (h3.trans hv.symm)]
  mem_of_lt w a b ha hab hw := by
    obtain ⟨h1, h2⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨h.mem_of_lt w a b (by omega) hab h1, ?_⟩
    rw [Finsupp.add_apply, Nat.add_eq_zero_iff] at h2 ⊢
    refine ⟨h2.1, Finsupp.single_eq_of_ne ?_⟩
    intro h3
    rw [← h3] at ha
    omega

theorem card_add_card (A : Finset (Fin r →₀ ℕ)) (v : Fin r) :
    A.card = (SimplicialPolytopes.quotientBy A v).card + (A.filter fun u => u v = 0).card := by
  rw [card_quotientBy, add_comm]
  exact (card_filter_add_card_filter_not fun u : Fin r →₀ ℕ => u v = 0).symm

/-- The induction step in the proof of Macaulay's inequality: the bound in degree `i + 2` follows
from the bound for the multiples of the smallest variable in degree `i + 1`. -/
theorem card_le_of_divisorBound_le
    (hG : ∀ (s : ℕ) (B : Finset (Fin r →₀ ℕ)) (v : Fin r), (v : ℕ) = s → IsStableFrom B s (i + 1) →
      divisorBound (i + 1) B.card ≤ (SimplicialPolytopes.quotientBy B v).card)
    (h : IsStableFrom A s (i + 2)) {v : Fin r} (hv : (v : ℕ) = s) :
    A.card ≤ pseudopower (i + 1) (SimplicialPolytopes.quotientBy A v).card := by
  induction hk : r - s generalizing s A v with
  | zero => omega
  | succ k ih =>
    set B := SimplicialPolytopes.quotientBy A v with hB
    set A₁ := A.filter fun u => u v = 0 with hA₁
    have h1 : IsStableFrom A₁ (s + 1) (i + 2) := h.filter hv
    have h2 : A.card = B.card + A₁.card := card_add_card A v
    have h3 := hG s B v hv (h.quotientBy v)
    have h4 := card_add_card B v
    rw [pseudopower_eq_add, h2]
    refine Nat.add_le_add_left ?_ _
    by_cases hs : s + 1 < r
    · have h5 := ih h1 (v := ⟨s + 1, hs⟩) rfl (by omega)
      refine h5.trans (pseudopower_mono _ ?_)
      have h6 : SimplicialPolytopes.quotientBy A₁ ⟨s + 1, hs⟩ ⊆ B.filter fun u => u v = 0 := by
        intro w hw
        obtain ⟨h7, h8⟩ := mem_filter.mp (mem_quotientBy.mp hw)
        rw [Finsupp.add_apply, Nat.add_eq_zero_iff] at h8
        refine mem_filter.mpr ⟨mem_quotientBy.mpr ?_, h8.1⟩
        exact h.mem_of_lt w v _ hv.ge (Fin.lt_def.mpr (by simp [hv])) h7
      have := card_le_card h6
      omega
    · rw [h1.eq_empty (by omega), card_empty]
      exact Nat.zero_le _

/-- **The number of multiples of the smallest variable** in a strongly stable set of monomials of
degree `i + 1` is at least `divisorBound (i + 1) |A|`. -/
theorem divisorBound_le (h : IsStableFrom A s (i + 1)) {v : Fin r} (hv : (v : ℕ) = s) :
    divisorBound (i + 1) A.card ≤ (SimplicialPolytopes.quotientBy A v).card := by
  induction i generalizing s A v with
  | zero =>
    rcases A.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · rw [card_empty, divisorBound_zero_right]
      exact Nat.zero_le _
    have h1 : divisorBound 1 A.card ≤ 1 := by
      have := divisorBound_le_choose (r := 0) (t := A.card + 1) (x := A.card) (by simp)
      rwa [Nat.choose_zero_right] at this
    refine h1.trans (card_pos.mpr ⟨0, mem_quotientBy.mpr ?_⟩)
    have h2 := h.degree_eq u hu
    have h3 : u ≠ 0 := by
      rintro rfl
      rw [map_zero] at h2
      omega
    obtain ⟨b, hb⟩ := Finsupp.ne_iff.mp h3
    obtain ⟨w, rfl⟩ := exists_eq_add_single hb
    rw [map_add, Finsupp.degree_single] at h2
    obtain rfl : w = 0 := (Finsupp.degree_eq_zero_iff w).mp (by omega)
    have h4 : s ≤ b := by
      by_contra h4
      exact hb (h.eq_zero _ hu b (not_le.mp h4))
    rcases h4.lt_or_eq with h4 | h4
    · exact h.mem_of_lt 0 v b hv.ge (Fin.lt_def.mpr (by omega)) hu
    · rwa [show v = b from Fin.ext (by omega)]
  | succ i ih =>
    exact divisorBound_le_of_le_pseudopower
      (h.card_le_of_divisorBound_le (fun s B v hv hB => ih hB hv) hv)

/-- **Macaulay's inequality for strongly stable sets.** A strongly stable set `A` of monomials of
degree `i + 1` in the variables `x_s, x_{s+1}, …`, `i ≥ 1`, satisfies
`|A| ≤ |{w | w x_s ∈ A}|^{<i>}`. -/
theorem card_le (h : IsStableFrom A s (i + 2)) {v : Fin r} (hv : (v : ℕ) = s) :
    A.card ≤ pseudopower (i + 1) (SimplicialPolytopes.quotientBy A v).card :=
  h.card_le_of_divisorBound_le (fun _ _ _ hv hB => hB.divisorBound_le hv) hv

end IsStableFrom

theorem isStableFrom_filter {M : Finset (Fin r →₀ ℕ)}
    (hs : IsStronglyStable (M : Set (Fin r →₀ ℕ))) (i : ℕ) :
    IsStableFrom (M.filter fun m => m.degree = i) 0 i where
  degree_eq u hu := (mem_filter.mp hu).2
  eq_zero u _ v hv := absurd hv (Nat.not_lt_zero _)
  mem_of_lt w a b _ hab hw := by
    obtain ⟨h1, h2⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨?_, ?_⟩
    · have := hs _ h1 a b hab (by simp)
      rwa [add_tsub_cancel_right] at this
    · rw [map_add, Finsupp.degree_single] at h2 ⊢
      exact h2

/-- **Macaulay's inequality** (F. S. Macaulay, *Some properties of enumeration in the theory of
modular systems*, 1927). Let `h_i` be the number of elements of degree `i` in a finite order ideal
of monomials. Then `h_{i+1} ≤ h_i^{<i>}` for `i ≥ 1`. -/
theorem card_succ_le_pseudopower {M : Finset (Fin r →₀ ℕ)}
    (hM : IsLowerSet (M : Set (Fin r →₀ ℕ))) {i : ℕ} (hi : i ≠ 0) :
    (M.filter fun m => m.degree = i + 1).card ≤
      pseudopower i (M.filter fun m => m.degree = i).card := by
  obtain ⟨M', h1, h2, h3⟩ := exists_isStronglyStable M hM
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  rw [← h3, ← h3]
  have h4 := isStableFrom_filter h2 (i + 2)
  rcases Nat.eq_zero_or_pos r with hr | hr
  · change (M'.filter fun m => m.degree = i + 2).card ≤ _
    rw [h4.eq_empty hr.le, card_empty]
    exact Nat.zero_le _
  refine (h4.card_le (v := ⟨0, hr⟩) rfl).trans (pseudopower_mono _ (card_le_card fun w hw => ?_))
  obtain ⟨h5, h6⟩ := mem_filter.mp (mem_quotientBy.mp hw)
  refine mem_filter.mpr ⟨h1 le_self_add h5, ?_⟩
  rw [map_add, Finsupp.degree_single] at h6
  omega

end TopComb.SimplicialPolytopes
