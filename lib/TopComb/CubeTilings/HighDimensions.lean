module

public import TopComb.CubeTilings.BlockSubstitution
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Tactic.LinearCombination

/-! # Tilings by unit cubes without two cubes that have a common facet

O. H. Keller asked whether every tiling of `ℝ^n` by unit cubes contains two cubes that have a
complete facet in common. For every `n ≥ 10` there is a tiling in which no two cubes have a complete
facet in common (`exists_isCubeTiling_noCommonFacet`), a theorem of J. C. Lagarias and P. W. Shor.
For `n = 10` and `n = 12` all centers can be chosen in `(1/2) ℤ^n`, such that the tiling is periodic
with the period lattice `2 ℤ^n` (`exists_periodic_tiling`). A tiling in some dimension gives a
tiling in the next dimension: the layers are translated against each other
(`exists_isCubeTiling_succ`).

## References

* J. C. Lagarias, P. W. Shor, *Keller's cube-tiling conjecture is false in high dimensions*, Bull.
  Amer. Math. Soc. (N.S.) 27 (1992), 279–283, arXiv:math/9210222.
-/

@[expose] public section

namespace TopComb

namespace CubeTilings

open Set

variable {ι : Type*}

/-- If a set of vectors in `{0, 1, 2, 3}^n` is not empty and not invariant under any translation
except the identity, then the periods of the corresponding set of centers are the vectors in
`2 ℤ^n`. -/
theorem image_add_halfIntegerSet_iff {S : Set (ι → ZMod 4)} (hne : S.Nonempty)
    (hS : ∀ q, (∀ s ∈ S, s + q ∈ S) → q = 0) {p : ι → ℝ} :
    (fun c => c + p) '' halfIntegerSet S = halfIntegerSet S ↔
      ∃ z : ι → ℤ, p = fun i => 2 * (z i : ℝ) := by
  constructor
  · intro h
    have hmem {m : ι → ℤ} (hm : (fun i => (m i : ZMod 4)) ∈ S) :
        (fun i => (m i : ℝ) / 2) + p ∈ halfIntegerSet S :=
      h ▸ mem_image_of_mem _ (mem_halfIntegerSet.mpr hm)
    obtain ⟨s, hs⟩ := hne
    obtain ⟨m, rfl⟩ := exists_intCast_eq s
    obtain ⟨m', -, hm'⟩ := hmem hs
    -- the period is half of an integral vector
    have hp : p = fun i => ((m' i - m i : ℤ) : ℝ) / 2 := by
      funext i
      have h1 : (m i : ℝ) / 2 + p i = m' i / 2 := congrFun hm' i
      push_cast
      linarith
    have hq := hS (fun i => ((m' i - m i : ℤ) : ZMod 4)) fun s hs => by
      obtain ⟨l, rfl⟩ := exists_intCast_eq s
      have h1 : (fun i => ((l i + (m' i - m i) : ℤ) : ℝ) / 2) ∈ halfIntegerSet S := by
        convert hmem hs using 1
        rw [hp]
        funext i
        simp only [Pi.add_apply]
        push_cast
        ring
      have h2 := mem_halfIntegerSet.mp h1
      convert h2 using 1
      funext i
      simp only [Pi.add_apply]
      push_cast
      ring
    have h2 (i : ι) : ∃ z : ℤ, m' i - m i = 4 * z :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp (congrFun hq i)
    choose z hz using h2
    refine ⟨z, ?_⟩
    rw [hp]
    funext i
    rw [hz i]
    push_cast
    ring
  · rintro ⟨z, rfl⟩
    have h4 : (4 : ZMod 4) = 0 := by decide
    have hmem (z : ι → ℤ) {c : ι → ℝ} (hc : c ∈ halfIntegerSet S) :
        (c + fun i => 2 * (z i : ℝ)) ∈ halfIntegerSet S := by
      obtain ⟨m, hm, rfl⟩ := hc
      refine ⟨fun i => m i + 4 * z i, ?_, funext fun i => ?_⟩
      · convert hm using 2 with i
        push_cast
        rw [h4, zero_mul, add_zero]
      · simp only [Pi.add_apply]
        push_cast
        ring
    refine Subset.antisymm ?_ fun c hc => ⟨_, hmem (-z) hc, funext fun i => ?_⟩
    · rintro _ ⟨c, hc, rfl⟩
      exact hmem z hc
    · simp only [Pi.add_apply, Pi.neg_apply]
      push_cast
      ring

/-- **Periodic tilings in the dimensions ten and twelve.** For `n = 10` and `n = 12` there is a
tiling of `ℝ^n` by unit cubes such that the centers of all cubes are in `(1/2) ℤ^n`, the tiling is
periodic with period lattice `2 ℤ^n`, and no two cubes have a complete facet in common. Theorem A of
arXiv:math/9210222 (J. C. Lagarias, P. W. Shor). -/
theorem exists_periodic_tiling {n : ℕ} (hn : n = 10 ∨ n = 12) :
    ∃ X : Set (Fin n → ℝ), IsCubeTiling X ∧
      (∀ c ∈ X, ∃ m : Fin n → ℤ, c = fun i => (m i : ℝ) / 2) ∧
      (∀ p, (fun c => c + p) '' X = X ↔ ∃ z : Fin n → ℤ, p = fun i => 2 * (z i : ℝ)) ∧
      NoCommonFacet X := by
  have key : ∃ S : Finset (Fin n → ZMod 4), (kellerGraph (Fin n)).IsNClique (2 ^ n) S ∧
      ∀ q, (∀ s ∈ S, s + q ∈ S) → q = 0 := by
    rcases hn with rfl | rfl
    · exact exists_isNClique_ten
    · exact exists_isNClique_twelve
  obtain ⟨S, hS, hq⟩ := key
  have h : (kellerGraph (Fin n)).IsNClique (2 ^ Fintype.card (Fin n)) S := by
    rwa [Fintype.card_fin]
  obtain ⟨h1, h2⟩ := noCommonFacet_halfIntegerSet_iff.mpr h
  have hne : S.Nonempty := Finset.card_pos.mp (by rw [hS.card_eq]; positivity)
  exact ⟨_, h1, fun c ⟨m, _, hc⟩ => ⟨m, hc⟩, fun p => image_add_halfIntegerSet_iff hne hq, h2⟩

/-- The set of centers in a tiling is countable. -/
theorem IsCubeTiling.countable [Finite ι] {X : Set (ι → ℝ)} (hX : IsCubeTiling X) :
    X.Countable :=
  PairwiseDisjoint.countable_of_isOpen (s := fun c => interior (unitCube c)) hX.2
    (fun _ _ => isOpen_interior) fun c _ => ⟨c, by
      rw [interior_unitCube]
      intro i
      norm_num⟩

/-- **Layers.** If there is a tiling of `ℝ^n`, `n ≥ 1`, by unit cubes without two cubes that have a
complete facet in common, then there is such a tiling of `ℝ^(n + 1)`. It consists of layers of the
given tiling, and adjacent layers are translated against each other. -/
theorem exists_isCubeTiling_succ {n : ℕ} (hn : 0 < n) {X : Set (Fin n → ℝ)} (hX : IsCubeTiling X)
    (hf : NoCommonFacet X) : ∃ Y : Set (Fin (n + 1) → ℝ), IsCubeTiling Y ∧ NoCommonFacet Y := by
  -- a translation vector that is not a difference of centers
  obtain ⟨t, ht⟩ : ∃ t : ℝ, ∀ c ∈ X, ∀ c' ∈ X, c ⟨0, hn⟩ - c' ⟨0, hn⟩ ≠ t := by
    by_contra! h
    refine Cardinal.not_countable_real
      ((hX.countable.image2 hX.countable fun c c' => c ⟨0, hn⟩ - c' ⟨0, hn⟩).mono fun t _ => ?_)
    obtain ⟨c, hc, c', hc', h1⟩ := h t
    exact ⟨c, hc, c', hc', h1⟩
  let f : ℤ → (Fin n → ℝ) → Fin (n + 1) → ℝ := fun k c => Fin.cons (k : ℝ) fun i => c i + k * t
  have hf0 (k : ℤ) (c : Fin n → ℝ) : f k c 0 = k := rfl
  have hfs (k : ℤ) (c : Fin n → ℝ) (i : Fin n) : f k c i.succ = c i + k * t := rfl
  refine ⟨{c | ∃ k : ℤ, ∃ c₀ ∈ X, c = f k c₀}, ⟨fun x => ?_, ?_⟩, ?_⟩
  · obtain ⟨c, hc, hx⟩ := hX.1 fun i => x i.succ - round (x 0) * t
    refine ⟨_, ⟨round (x 0), c, hc, rfl⟩, fun i => ?_⟩
    induction i using Fin.cases with
    | zero => exact abs_sub_round (x 0)
    | succ i =>
      rw [hfs, show x i.succ - (c i + round (x 0) * t) = x i.succ - round (x 0) * t - c i by ring]
      exact hx i
  · rintro _ ⟨k, c, hc, rfl⟩ _ ⟨k', c', hc', rfl⟩ hne
    rw [disjoint_interior_unitCube_iff]
    by_cases hk : k = k'
    · subst hk
      obtain ⟨i, hi⟩ := disjoint_interior_unitCube_iff.mp (hX.2 hc hc' fun h => hne (h ▸ rfl))
      exact ⟨i.succ, by rwa [hfs, hfs, add_sub_add_right_eq_sub]⟩
    · refine ⟨0, ?_⟩
      rw [hf0, hf0]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hk)
  · rintro _ ⟨k, c, hc, rfl⟩ _ ⟨k', c', hc', rfl⟩ hne hcf
    obtain ⟨i, hi, hj⟩ := (haveCommonFacet_iff hne).mp hcf
    by_cases hk : k = k'
    · -- two cubes in the same layer
      subst hk
      have hcc : c ≠ c' := fun h => hne (h ▸ rfl)
      refine hf hc hc' hcc ((haveCommonFacet_iff hcc).mpr ?_)
      induction i using Fin.cases with
      | zero =>
        rw [hf0, hf0, sub_self, abs_zero] at hi
        exact absurd hi zero_ne_one
      | succ i =>
        rw [hfs, hfs, add_sub_add_right_eq_sub] at hi
        refine ⟨i, hi, fun j hji => ?_⟩
        have := hj j.succ fun h => hji (Fin.succ_injective _ h)
        rw [hfs, hfs] at this
        linarith
    · -- two cubes in different layers
      have hi0 : i = 0 := by
        by_contra h
        have h1 := hj 0 (Ne.symm h)
        rw [hf0, hf0] at h1
        exact hk (by exact_mod_cast h1)
      subst hi0
      have h1 := hj (Fin.succ ⟨0, hn⟩) (Fin.succ_ne_zero _)
      rw [hfs, hfs] at h1
      rw [hf0, hf0] at hi
      rcases eq_or_eq_neg_of_abs_eq hi with h2 | h2
      · exact ht c' hc' c hc (by linear_combination t * h2 - h1)
      · exact ht c hc c' hc' (by linear_combination h1 - t * h2)

/-- **Tilings without common facets in high dimensions.** For every `n ≥ 10` there is a tiling of
`ℝ^n` by unit cubes such that no two cubes have a complete facet in common. So the statement
conjectured by O. H. Keller, that every tiling by unit cubes contains two cubes with a common facet,
does not hold for `n ≥ 10`. The main result of arXiv:math/9210222 (J. C. Lagarias, P. W. Shor). -/
theorem exists_isCubeTiling_noCommonFacet {n : ℕ} (hn : 10 ≤ n) :
    ∃ X : Set (Fin n → ℝ), IsCubeTiling X ∧ NoCommonFacet X := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨X, h1, -, -, h2⟩ := exists_periodic_tiling (Or.inl rfl)
    exact ⟨X, h1, h2⟩
  | succ n hn ih =>
    obtain ⟨X, h1, h2⟩ := ih
    exact exists_isCubeTiling_succ (by lia) h1 h2

end CubeTilings

end TopComb
