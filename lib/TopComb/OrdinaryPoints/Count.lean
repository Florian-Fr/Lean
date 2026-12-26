module

public import TopComb.OrdinaryPoints.SquareLines
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Set.Card

/-!
# The number of ordinary vertices of an arrangement of pseudolines

Let `𝒱` be a sign system, i.e. an arrangement of `n` pseudolines that do not all pass through one
point. The vertices of `𝒱` come in pairs `X`, `-X`, so that the number of ordinary vertices of the
arrangement is one half of the number of ordinary sign vectors.

* `IsSignSystem.kelly_moser`: there are at least `3 n / 7` ordinary vertices.
* `IsSignSystem.csima_sawyer`: there are at least `6 n / 13` ordinary vertices, unless `n = 7`.

**Proof.** Consider for each line the number of the ordinary vertices on it plus the number of the
vertices attached to it. This is at least three, except for bad lines, where it is two. Each
ordinary vertex is on two lines, and it is attached to at most four lines
(`IsSignSystem.card_isAttached_le`). Each bad line contains two ordinary vertices, and if there are
not seven lines, then an ordinary vertex is on at most one bad line.

## References

* L. M. Kelly, W. O. J. Moser, *On the number of ordinary lines determined by n points*, 1958.
* J. Csima, E. T. Sawyer, *There exist 6n/13 ordinary points*, 1993.
-/

@[expose] public section

namespace TopComb.OrdinaryPoints

open Finset

variable {E : Type*} {𝒱 : Set (E → SignType)}

/-- A set that is closed under `X ↦ -X` has at least twice as many elements as a subset without
opposite elements. -/
theorem two_mul_card_le {A F : Finset (E → SignType)} (hA : ∀ X ∈ A, -X ∈ A) (hF : F ⊆ A)
    (hn : ∀ X ∈ F, -X ∉ F) : 2 * #F ≤ #A := by
  classical
  have h1 : Disjoint F (F.image Neg.neg) := by
    rw [Finset.disjoint_left]
    intro X hX h2
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 h2
    exact hn Y hY hX
  have h2 : F ∪ F.image Neg.neg ⊆ A := by
    refine Finset.union_subset hF fun X hX => ?_
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hX
    exact hA Y (hF hY)
  have h3 := Finset.card_le_card h2
  rw [Finset.card_union_of_disjoint h1, Finset.card_image_of_injective _ neg_injective] at h3
  omega

namespace IsSignSystem

variable {g : E}

theorem isOrdinary_neg (h : IsSignSystem 𝒱) {X : E → SignType} (hX : IsOrdinary 𝒱 X) :
    IsOrdinary 𝒱 (-X) := by
  obtain ⟨h1, i, j, h2, h3⟩ := hX
  refine ⟨h.neg_mem h1, i, j, h2, fun e => ?_⟩
  rw [← h3, Pi.neg_apply]
  exact ⟨sign_eq_zero_of_neg, fun h4 => by rw [h4, sign_neg_zero]⟩

theorem isAttached_neg (h : IsSignSystem 𝒱) {X : E → SignType} (hX : IsAttached 𝒱 g X) :
    IsAttached 𝒱 g (-X) := by
  obtain ⟨h1, h2, h3⟩ := hX
  refine ⟨h.isOrdinary_neg h1, fun h4 => h2 (sign_eq_zero_of_neg h4), fun i hi => ?_⟩
  obtain ⟨Z, hZ, h4, h5, h6⟩ := h3 i (sign_eq_zero_of_neg hi)
  exact ⟨-Z, h.neg_mem hZ, by simp [h4], by simp [h5], h6.neg⟩

/-- The common vertex of `g` and `s` if it is ordinary. -/
theorem _root_.TopComb.OrdinaryPoints.IsSingle.exists_isOrdinary {s : E} (hs : IsSingle 𝒱 g s)
    (h : IsSignSystem 𝒱) : ∃ X, IsOrdinary 𝒱 X ∧ ∀ e, X e = 0 ↔ e = g ∨ e = s := by
  obtain ⟨X, hX, h1, h2⟩ := h.exists_meet hs.1.symm
  have h3 : ∀ e, X e = 0 ↔ e = g ∨ e = s := fun e =>
    ⟨hs.2 X hX h1 h2 e, by rintro (rfl | rfl) <;> assumption⟩
  exact ⟨X, ⟨hX, g, s, hs.1.symm, h3⟩, h3⟩

/-- An ordinary vertex is the only vertex on its two lines. -/
theorem isSingle_of_isOrdinary (h : IsSignSystem 𝒱) {X : E → SignType} {i j : E} (hX : X ∈ 𝒱)
    (hij : i ≠ j) (h1 : ∀ e, X e = 0 ↔ e = i ∨ e = j) : IsSingle 𝒱 i j := by
  refine ⟨hij.symm, fun Y hY h2 h3 e he => ?_⟩
  rcases h.eq_or_eq_neg hX hY hij ((h1 i).2 (by simp)) ((h1 j).2 (by simp)) h2 h3 with rfl | rfl
  · exact (h1 e).1 he
  · exact (h1 e).1 (sign_eq_zero_of_neg he)

section Card

open Classical in
/-- **An ordinary vertex is attached to at most four lines.** The two neighbours on `g` determine
the line `g`, and there are two choices for each of them. -/
theorem card_isAttached_le [Fintype E] (h : IsSignSystem 𝒱) {X : E → SignType}
    (hX : IsOrdinary 𝒱 X) : #{g | IsAttached 𝒱 g X} ≤ 4 := by
  obtain ⟨h1, i, j, hij, h2⟩ := hX
  have hi : X i = 0 := (h2 i).2 (by simp)
  have hj : X j = 0 := (h2 j).2 (by simp)
  have key : ∀ g, IsAttached 𝒱 g X → ∃ Z ∈ 𝒱, ∃ W ∈ 𝒱, (Z i = 0 ∧ Z g = 0 ∧ Conf X Z ∧ Z j ≠ 0) ∧
      (W j = 0 ∧ W g = 0 ∧ Conf X W ∧ W i ≠ 0) := fun g hg => by
    obtain ⟨Z, hZ, a1, a2, a3⟩ := hg.2.2 i hi
    obtain ⟨W, hW, b1, b2, b3⟩ := hg.2.2 j hj
    refine ⟨Z, hZ, W, hW, ⟨a1, a2, a3, fun h3 => ?_⟩, b1, b2, b3, fun h3 => ?_⟩
    · rcases h.eq_or_eq_neg hZ h1 hij a1 h3 hi hj with rfl | rfl
      · exact hg.2.1 a2
      · exact hg.2.1 (by simp [a2])
    · rcases h.eq_or_eq_neg hW h1 hij h3 b1 hi hj with rfl | rfl
      · exact hg.2.1 b2
      · exact hg.2.1 (by simp [b2])
  choose! Z hZ W hW hZ' hW' using key
  have hmem : ∀ x : SignType, x ≠ 0 → x ∈ ({1, -1} : Finset SignType) := by decide
  refine (Finset.card_le_card_of_injOn (t := ({1, -1} : Finset SignType) ×ˢ {1, -1})
    (fun g => (Z g j, W g i)) (fun g hg => ?_) fun g hg g' hg' h3 => ?_).trans (by decide)
  · have hg := (Finset.mem_filter.1 hg).2
    exact Finset.mem_product.2 ⟨hmem _ (hZ' g hg).2.2.2, hmem _ (hW' g hg).2.2.2⟩
  · have hg := (Finset.mem_filter.1 hg).2
    have hg' := (Finset.mem_filter.1 hg').2
    obtain ⟨a1, a2, a3, a4⟩ := hZ' g hg
    obtain ⟨b1, b2, b3, b4⟩ := hW' g hg
    obtain ⟨a1', a2', a3', a4'⟩ := hZ' g' hg'
    obtain ⟨b1', b2', b3', b4'⟩ := hW' g' hg'
    obtain ⟨h4, h5⟩ := Prod.ext_iff.1 h3
    have h6 := h.next_unique h1 (hZ g hg) (hZ g' hg') hij hi a1 a1' hj a4 h4.symm a3 a3'
    have h7 := h.next_unique h1 (hW g hg) (hW g' hg') hij.symm hj b1 b1' hi b4 h5.symm b3 b3'
    by_contra hne
    rcases h.eq_or_eq_neg (hZ g hg) (hW g hg) hne a2 (h6 ▸ a2') b2 (h7 ▸ b2') with h8 | h8
    · exact b4 (by rw [h8, a1])
    · exact b4 (by rw [h8, Pi.neg_apply, a1, neg_zero])

variable [Fintype E]

open Classical in
/-- The number of ordinary vertices on a line and of attached vertices, with both signs. -/
theorem six_le_card (h : IsSignSystem 𝒱) {a : E} (hag : a ≠ g) :
    6 ≤ #{X | IsOrdinary 𝒱 X ∧ X g = 0} + #{X | IsAttached 𝒱 g X} +
      if ∃ s t, IsBad 𝒱 g s t then 2 else 0 := by
  have hI : ∀ X ∈ ({X | IsOrdinary 𝒱 X ∧ X g = 0} : Finset (E → SignType)),
      -X ∈ ({X | IsOrdinary 𝒱 X ∧ X g = 0} : Finset (E → SignType)) := fun X hX => by
    rw [Finset.mem_filter_univ] at hX ⊢
    exact ⟨h.isOrdinary_neg hX.1, by simp [hX.2]⟩
  have hO : ∀ X ∈ ({X | IsAttached 𝒱 g X} : Finset (E → SignType)),
      -X ∈ ({X | IsAttached 𝒱 g X} : Finset (E → SignType)) := fun X hX => by
    rw [Finset.mem_filter_univ] at hX ⊢
    exact h.isAttached_neg hX
  -- the ordinary vertices on `g`
  have hS : 2 * #{s | IsSingle 𝒱 g s} ≤ #{X | IsOrdinary 𝒱 X ∧ X g = 0} := by
    have h1 : ∀ s, IsSingle 𝒱 g s → ∃ X, IsOrdinary 𝒱 X ∧ ∀ e, X e = 0 ↔ e = g ∨ e = s :=
      fun s hs => hs.exists_isOrdinary h
    choose! X hX hX' using h1
    have h2 : ∀ s t, IsSingle 𝒱 g s → IsSingle 𝒱 g t → X t s = 0 → s = t := fun s t hs ht h3 =>
      ((hX' t ht s).1 h3).resolve_left hs.1
    have h3 : Set.InjOn X {s | IsSingle 𝒱 g s} := fun s hs t ht h3 =>
      h2 s t hs ht (h3 ▸ (hX' s hs s).2 (by simp))
    have h4 := two_mul_card_le (F := ({s | IsSingle 𝒱 g s} : Finset E).image X) hI
      (fun Y hY => ?_) fun Y hY hY' => ?_
    · rwa [Finset.card_image_of_injOn (by simpa using h3)] at h4
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hY
      have hs := (Finset.mem_filter.1 hs).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hX s hs, (hX' s hs g).2 (by simp)⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hY
      obtain ⟨t, ht, h5⟩ := Finset.mem_image.1 hY'
      have hs := (Finset.mem_filter.1 hs).2
      have ht := (Finset.mem_filter.1 ht).2
      have h6 : s = t := h2 s t hs ht (by rw [h5, Pi.neg_apply, (hX' s hs s).2 (by simp), neg_zero])
      subst h6
      obtain ⟨e, he⟩ := h.exists_ne_zero (hX s hs).1
      have h7 := congrFun h5 e
      rw [Pi.neg_apply] at h7
      exact he (sign_eq_zero_of_eq_neg h7)
  -- attached vertices
  have hF : ∀ F : Finset (E → SignType), (∀ X ∈ F, IsAttached 𝒱 g X ∧ X g = 1) →
      2 * #F ≤ #{X | IsAttached 𝒱 g X} := fun F hF => by
    refine two_mul_card_le hO (fun X hX => ?_) fun X hX hX' => ?_
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hF X hX).1⟩
    · have h1 := (hF _ hX').2
      rw [Pi.neg_apply, (hF X hX).2] at h1
      exact absurd h1 (by decide)
  obtain h0 | h0 | h0 | h0 : #{s | IsSingle 𝒱 g s} = 0 ∨ #{s | IsSingle 𝒱 g s} = 1 ∨
      #{s | IsSingle 𝒱 g s} = 2 ∨ 3 ≤ #{s | IsSingle 𝒱 g s} := by omega
  · have h1 : ∀ i, ¬IsSingle 𝒱 g i := fun i =>
      Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 h0) (Finset.mem_univ i)
    obtain ⟨e₁, e₂, e₃, a1, a2, a3, b1, b2, b3, c1, c2, c3⟩ := h.exists_three_attached hag h1
    have h2 := hF {e₁, e₂, e₃} (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro X (rfl | rfl | rfl)
      exacts [⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩])
    rw [Finset.card_eq_three.2 ⟨e₁, e₂, e₃, c1, c2, c3, rfl⟩] at h2
    omega
  · obtain ⟨s, hs⟩ := Finset.card_eq_one.1 h0
    have h1 : ∀ i, IsSingle 𝒱 g i ↔ i = s := fun i => by
      rw [← Finset.mem_singleton, ← hs, Finset.mem_filter_univ]
    obtain ⟨e₁, e₂, a1, a2, b1, b2, c1⟩ :=
      h.exists_two_attached ((h1 s).2 rfl) fun i hi => (h1 i).1 hi
    have h2 := hF {e₁, e₂} (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro X (rfl | rfl)
      exacts [⟨a1, b1⟩, ⟨a2, b2⟩])
    rw [Finset.card_pair c1] at h2
    omega
  · obtain ⟨s, t, hst, hs⟩ := Finset.card_eq_two.1 h0
    have h1 : ∀ i, IsSingle 𝒱 g i ↔ i = s ∨ i = t := fun i => by
      rw [← Finset.mem_filter_univ (p := IsSingle 𝒱 g), hs]
      simp
    by_cases h2 : ∃ X, IsAttached 𝒱 g X
    · obtain ⟨X, hX⟩ := h2
      obtain ⟨Y, hY, hY'⟩ : ∃ Y, IsAttached 𝒱 g Y ∧ Y g = 1 := by
        rcases sign_eq_or_eq_neg (by decide : (1 : SignType) ≠ 0) hX.2.1 with h3 | h3
        · exact ⟨X, hX, h3⟩
        · exact ⟨-X, h.isAttached_neg hX, by rw [Pi.neg_apply, h3, neg_neg]⟩
      have h3 := hF {Y} (by
        simp only [Finset.mem_singleton]
        rintro X rfl
        exact ⟨hY, hY'⟩)
      rw [Finset.card_singleton] at h3
      omega
    · have h3 : ∃ s t, IsBad 𝒱 g s t :=
        ⟨s, t, (h1 s).2 (by simp), (h1 t).2 (by simp), hst, fun i => (h1 i).1, not_exists.1 h2⟩
      rw [ite_eq_left h3]
      omega
  · omega

open Classical in
/-- Two ordinary vertices on each bad line, with both signs. -/
theorem _root_.TopComb.OrdinaryPoints.IsBad.four_le_card {s t : E} (hb : IsBad 𝒱 g s t)
    (h : IsSignSystem 𝒱) : 4 ≤ #{X | IsOrdinary 𝒱 X ∧ X g = 0} := by
  obtain ⟨X, hX, h1⟩ := hb.left.exists_isOrdinary h
  obtain ⟨Y, hY, h2⟩ := hb.right.exists_isOrdinary h
  have h3 : X t ≠ 0 := fun h3 => ((h1 t).1 h3).elim hb.right.1 hb.ne.symm
  have h4 : Y t = 0 := (h2 t).2 (by simp)
  have h5 : ∀ {Z}, IsOrdinary 𝒱 Z → ∀ e, Z e = (-Z) e → Z e = 0 := fun _ e h6 =>
    sign_eq_zero_of_eq_neg h6
  have h6 : ∀ {Z}, IsOrdinary 𝒱 Z → Z ≠ -Z := fun hZ h7 => by
    obtain ⟨e, he⟩ := h.exists_ne_zero hZ.1
    exact he (h5 hZ e (congrFun h7 e))
  have h7 := two_mul_card_le (A := {X | IsOrdinary 𝒱 X ∧ X g = 0}) (F := {X, Y}) (fun Z hZ => ?_)
    (fun Z hZ => ?_) fun Z hZ hZ' => ?_
  · rwa [Finset.card_pair (fun h8 : X = Y => h3 (by rw [h8, h4]))] at h7
  · rw [Finset.mem_filter_univ] at hZ ⊢
    exact ⟨h.isOrdinary_neg hZ.1, by simp [hZ.2]⟩
  · rw [Finset.mem_filter_univ]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
    rcases hZ with rfl | rfl
    exacts [⟨hX, (h1 g).2 (by simp)⟩, ⟨hY, (h2 g).2 (by simp)⟩]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hZ hZ'
    rcases hZ with rfl | rfl <;> rcases hZ' with h8 | h8
    · exact h6 hX h8.symm
    · exact h3 (sign_eq_zero_of_neg ((congrFun h8 t).trans h4))
    · exact h3 (by rw [← h8, Pi.neg_apply, h4, neg_zero])
    · exact h6 hY h8.symm

open Classical in
/-- The two inequalities for the number `b` of bad lines, if each ordinary vertex is on at most `c`
bad lines. -/
theorem card_le_of_bad [Nontrivial E] (h : IsSignSystem 𝒱) {c : ℕ}
    (hc : ∀ X, IsOrdinary 𝒱 X → #{g | (∃ s t, IsBad 𝒱 g s t) ∧ X g = 0} ≤ c) :
    ∃ b, 6 * Nat.card E ≤ 6 * {X | IsOrdinary 𝒱 X}.ncard + 2 * b ∧
      4 * b ≤ c * {X | IsOrdinary 𝒱 X}.ncard := by
  have hcard : {X | IsOrdinary 𝒱 X}.ncard = #{X | IsOrdinary 𝒱 X} := by
    rw [← Set.ncard_coe_finset, Finset.coe_filter_univ]
  rw [hcard, Nat.card_eq_fintype_card]
  refine ⟨#{g | ∃ s t, IsBad 𝒱 g s t}, ?_, ?_⟩
  · have h1 : ∑ g : E, #{X | IsOrdinary 𝒱 X ∧ X g = 0} = 2 * #{X | IsOrdinary 𝒱 X} := by
      have h2 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := (Finset.univ : Finset E)) (t := ({X | IsOrdinary 𝒱 X} : Finset (E → SignType)))
        (fun g X => X g = 0)
      simp only [Finset.bipartiteAbove, Finset.bipartiteBelow, Finset.filter_filter] at h2
      rw [h2, Finset.sum_const_nat (m := 2), mul_comm]
      intro X hX
      obtain ⟨-, i, j, hij, h3⟩ := (Finset.mem_filter.1 hX).2
      rw [← Finset.card_pair hij]
      congr 1
      ext e
      simp [h3 e]
    have h2 : ∑ g : E, #{X | IsAttached 𝒱 g X} ≤ 4 * #{X | IsOrdinary 𝒱 X} := by
      have h2 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := (Finset.univ : Finset E)) (t := ({X | IsOrdinary 𝒱 X} : Finset (E → SignType)))
        (fun g X => IsAttached 𝒱 g X)
      simp only [Finset.bipartiteAbove, Finset.bipartiteBelow, Finset.filter_filter] at h2
      have h3 : ∀ g X, IsOrdinary 𝒱 X ∧ IsAttached 𝒱 g X ↔ IsAttached 𝒱 g X := fun g X =>
        ⟨And.right, fun h4 => ⟨h4.1, h4⟩⟩
      simp only [h3] at h2
      rw [h2, mul_comm, ← Nat.nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun X hX =>
        h.card_isAttached_le (Finset.mem_filter.1 hX).2
    have h3 : ∑ _g : E, 6 ≤ ∑ g : E, (#{X | IsOrdinary 𝒱 X ∧ X g = 0} + #{X | IsAttached 𝒱 g X} +
        if ∃ s t, IsBad 𝒱 g s t then 2 else 0) := Finset.sum_le_sum fun g _ =>
      (_root_.exists_ne g).elim fun a hag => h.six_le_card hag
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, ← Finset.sum_filter, Finset.sum_const,
      Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, Nat.nsmul_eq_mul] at h3
    omega
  · have h2 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := ({g | ∃ s t, IsBad 𝒱 g s t} : Finset E))
      (t := ({X | IsOrdinary 𝒱 X} : Finset (E → SignType))) (fun g X => X g = 0)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow, Finset.filter_filter] at h2
    have h3 := Finset.card_nsmul_le_sum ({g | ∃ s t, IsBad 𝒱 g s t} : Finset E)
      (fun g => #{X | IsOrdinary 𝒱 X ∧ X g = 0}) 4 fun g hg => by
        obtain ⟨s, t, hb⟩ := (Finset.mem_filter.1 hg).2
        exact hb.four_le_card h
    have h4 := Finset.sum_le_card_nsmul ({X | IsOrdinary 𝒱 X} : Finset (E → SignType))
      (fun X => #{g | (∃ s t, IsBad 𝒱 g s t) ∧ X g = 0}) c fun X hX =>
        hc X (Finset.mem_filter.1 hX).2
    rw [Nat.nsmul_eq_mul] at h3 h4
    rw [mul_comm 4, mul_comm c]
    exact (h3.trans h2.le).trans h4

end Card

/-- **The theorem of Kelly and Moser.** An arrangement of `n` pseudolines that do not all pass
through one point has at least `3 n / 7` ordinary vertices. The ordinary vertices are counted with
both signs. -/
theorem kelly_moser [Finite E] [Nontrivial E] (h : IsSignSystem 𝒱) :
    6 * Nat.card E ≤ 7 * {X | IsOrdinary 𝒱 X}.ncard := by
  classical
  have := Fintype.ofFinite E
  obtain ⟨b, h1, h2⟩ := h.card_le_of_bad (c := 2) fun X hX => by
    obtain ⟨-, i, j, hij, h3⟩ := hX
    rw [← Finset.card_pair hij]
    refine Finset.card_le_card fun e he => ?_
    have := (h3 e).1 (Finset.mem_filter.1 he).2.2
    simpa using this
  omega

/-- **The theorem of Csima and Sawyer.** An arrangement of `n ≠ 7` pseudolines that do not all pass
through one point has at least `6 n / 13` ordinary vertices. The ordinary vertices are counted with
both signs. -/
theorem csima_sawyer [Finite E] [Nontrivial E] (h : IsSignSystem 𝒱) (h7 : Nat.card E ≠ 7) :
    12 * Nat.card E ≤ 13 * {X | IsOrdinary 𝒱 X}.ncard := by
  classical
  have := Fintype.ofFinite E
  obtain ⟨b, h1, h2⟩ := h.card_le_of_bad (c := 1) fun X hX => by
    rw [Finset.card_le_one]
    intro i hi j hj
    obtain ⟨⟨s, t, hb⟩, hi⟩ := (Finset.mem_filter.1 hi).2
    obtain ⟨⟨s', t', hb'⟩, hj⟩ := (Finset.mem_filter.1 hj).2
    by_contra hij
    have h3 : ∀ e, X e = 0 ↔ e = i ∨ e = j := by
      obtain ⟨-, k, l, hkl, h3⟩ := hX
      intro e
      have h4 := (h3 i).1 hi
      have h5 := (h3 j).1 hj
      rw [h3]
      grind
    have h4 : IsSingle 𝒱 i j := h.isSingle_of_isOrdinary hX.1 hij h3
    have h5 : IsSingle 𝒱 j i := h.isSingle_of_isOrdinary hX.1 (Ne.symm hij) fun e =>
      (h3 e).trans or_comm
    obtain ⟨u, hu⟩ : ∃ u, IsBad 𝒱 i j u := by
      rcases hb.eq_or_eq j h4 with rfl | rfl
      exacts [⟨_, hb⟩, ⟨_, hb.symm⟩]
    obtain ⟨u', hu'⟩ : ∃ u, IsBad 𝒱 j i u := by
      rcases hb'.eq_or_eq i h5 with rfl | rfl
      exacts [⟨_, hb'⟩, ⟨_, hb'.symm⟩]
    exact h7 (h.card_eq_seven_of_isBad hu hu')
  omega

end IsSignSystem

end TopComb.OrdinaryPoints
