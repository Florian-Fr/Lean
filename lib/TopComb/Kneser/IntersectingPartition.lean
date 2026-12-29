module

public import TopComb.Kneser.TransversalChromatic

/-!
# Partitioning the k-subsets into r-wise intersecting families

A violation of the intersection condition is a nonempty collection of at most `r` sets
with empty intersection. Repeating entries gives an `r`-tuple in which every point occurs
at most `r - 1` times. This identifies the partition problem of N. Alon, arXiv:2107.12741,
with the constant-multiplicity case of the theorem of Azarpendar and Jafari.
-/

@[expose] public section

open Finset
open scoped Hypergraph

namespace TopComb

variable {n k r m : ℕ}

/-- Every nonempty subfamily of at most `r` members of a single colour has a common point.
A surjective colouring gives a partition with exactly `m` nonempty parts. -/
def IsRWiseIntersectingColoring (r : ℕ) (c : ↥(kSets n k) → Fin m) : Prop :=
  ∀ j, ∀ S : Finset ↥(kSets n k), S.Nonempty → S.card ≤ r →
    (∀ A ∈ S, c A = j) → ∃ i, ∀ A ∈ S, i ∈ A.val

private theorem filter_card_le_iff {A : Fin r → Finset (Fin n)} (hr : 0 < r) (i : Fin n) :
    (univ.filter fun j => i ∈ A j).card ≤ r - 1 ↔ ¬ ∀ j, i ∈ A j := by
  constructor
  · intro h ha
    simp [ha] at h
    omega
  · intro h
    have hs : (univ.filter fun j => i ∈ A j) ⊂ univ := by
      refine ⟨subset_univ _, fun he => h fun j => ?_⟩
      exact (mem_filter.mp (he (mem_univ j))).2
    have := card_lt_card hs
    rw [card_univ, Fintype.card_fin] at this
    omega

/-- Proper vertex colourings at constant multiplicity `r - 1` are precisely the colourings
by `r`-wise intersecting classes, as used in Theorem 1.1 of arXiv:2107.12741. -/
theorem hypergraphVertexColorable_iff_exists_rWiseIntersecting (hr : 0 < r) :
    HypergraphVertexColorable
      (multiplicityKneserHypergraph r k fun _ : Fin n => r - 1) m ↔
    ∃ c : ↥(kSets n k) → Fin m, IsRWiseIntersectingColoring r c := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun j S hs hcard hj => ?_⟩
    obtain ⟨a, ha⟩ := hs
    obtain ⟨e⟩ : Nonempty (↥S ↪ Fin r) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hcard)
    let : Nonempty ↥S := ⟨⟨a, ha⟩⟩
    let f := Function.invFun e
    have hf : Function.Surjective f := Function.invFun_surjective e.injective
    let A (l : Fin r) := (f l).val.val
    by_contra hn
    have hmult (i : Fin n) : (univ.filter fun l => i ∈ A l).card ≤ r - 1 := by
      apply (filter_card_le_iff hr i).mpr
      intro h
      refine hn ⟨i, fun B hB => ?_⟩
      obtain ⟨l, hl⟩ := hf ⟨B, hB⟩
      simpa only [A, hl] using h l
    obtain ⟨x, y, ⟨l, hl⟩, ⟨p, hp⟩, hne⟩ :=
      hc _ ⟨A, fun l => (f l).val.property, hmult, rfl⟩
    apply hne
    exact (congrArg c (Subtype.ext hl.symm)).trans
      ((hj _ (f l).property).trans
        ((hj _ (f p).property).symm.trans (congrArg c (Subtype.ext hp))))
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rintro _ ⟨A, hA, hmult, rfl⟩
    by_contra! hmono
    let f (l : Fin r) : ↥(kSets n k) := ⟨A l, hA l⟩
    let l₀ : Fin r := ⟨0, hr⟩
    have hf (l) : c (f l) = c (f l₀) :=
      hmono (f l) (f l₀) ⟨l, rfl⟩ ⟨l₀, rfl⟩
    obtain ⟨i, hi⟩ := hc (c (f l₀)) (univ.image f)
      ⟨_, mem_image_of_mem f (mem_univ l₀)⟩
      (card_image_le.trans (by simp)) (by
        intro B hB
        obtain ⟨l, _, rfl⟩ := mem_image.mp hB
        exact hf l)
    exact (filter_card_le_iff hr i).mp (hmult i) fun l => hi _ (mem_image_of_mem f (mem_univ l))

private theorem least_partition {M : ℕ} (hr : 0 < r)
    (h : hypergraphChromaticNumber
      (multiplicityKneserHypergraph r k fun _ : Fin n => r - 1) = M) :
    IsLeast {t : ℕ | ∃ c : ↥(kSets n k) → Fin t,
      Function.Surjective c ∧ IsRWiseIntersectingColoring r c} M := by
  classical
  have lower {t : ℕ} {c : ↥(kSets n k) → Fin t} (hc : IsRWiseIntersectingColoring r c) :
      M ≤ t := by
    apply Nat.cast_le (α := ℕ∞) |>.mp
    rw [← h]
    exact iInf₂_le t ((hypergraphVertexColorable_iff_exists_rWiseIntersecting hr).mpr ⟨c, hc⟩)
  refine ⟨?_, fun t ⟨_, _, hc⟩ => lower hc⟩
  have hex : ∃ c : ↥(kSets n k) → Fin M, IsRWiseIntersectingColoring r c := by
    by_contra hn
    have hl : ((M+1 : ℕ) : ℕ∞) ≤ (M : ℕ∞) := by
      rw [← h]
      refine le_iInf₂ fun t ht => Nat.cast_le.mpr (Nat.lt_of_not_ge fun he => ?_)
      exact hn ((hypergraphVertexColorable_iff_exists_rWiseIntersecting hr).mp
        (HypergraphVertexColorable.mono ht he))
    exact (Nat.not_succ_le_self M) (Nat.cast_le.mp hl)
  obtain ⟨c, hc⟩ := hex
  refine ⟨c, ?_, hc⟩
  by_contra hn
  have hlt := Fintype.card_lt_of_injective_not_surjective
    (Subtype.val : Set.range c → Fin M) Subtype.val_injective (by
      intro hs
      exact hn fun j => by obtain ⟨x, rfl⟩ := hs j; exact x.property)
  rw [Fintype.card_fin] at hlt
  let e := Fintype.equivFin (Set.range c)
  apply hlt.not_ge
  apply lower (c := fun A => e ⟨c A, Set.mem_range_self _⟩)
  intro j S hs hcard hj
  exact hc (e.symm j).val S hs hcard fun A hA =>
    congrArg Subtype.val (e.eq_symm_apply.mpr (hj A hA))

/-- Theorem 1.1 of N. Alon, arXiv:2107.12741. The least number of nonempty `r`-wise
intersecting classes partitioning all `k`-subsets of `[n]` is `⌈n - r(k-1)/(r-1)⌉`. -/
theorem isLeast_rWiseIntersectingPartition (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hn : r * k ≤ n * (r - 1)) :
    IsLeast {m : ℕ | ∃ c : ↥(kSets n k) → Fin m,
      Function.Surjective c ∧ IsRWiseIntersectingColoring r c}
      ⌈(n : ℚ) - r * ((k : ℚ) - 1) / (r - 1)⌉₊ := by
  apply least_partition (by omega)
  rw [hypergraphChromaticNumber_multiplicityKneserHypergraph_const hr hk (dvd_refl _) hn,
    Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one, sub_div, mul_div_cancel_right₀]
  exact sub_ne_zero.mpr (by exact_mod_cast (by omega : r ≠ 1))

end TopComb
