module

public import TopComb.Necklace.Measures
public import TopComb.Necklace.Beads
public import Mathlib.Probability.ConditionalProbability

/-!
# The number of cuts in the necklace theorem is best possible

If the beads of each of the `q` types are consecutive, then a splitting among `k` thieves needs at
least `(k - 1) q` cuts, because each thief gets a part of each of the `q` blocks. This is the
sharpness statement in N. Alon, *Splitting necklaces* (1987), Theorems 1.1, 1.2 and 2.1; for two
thieves it is due to C. H. Goldberg and D. B. West, *Bisection of circle colorings* (1985).

* `le_cuts_of_monotone`: the discrete statement for a necklace whose types are in increasing order,
  for all distributions in which each thief gets a bead of each type;
* `exists_necklace_forall_isSplitting_le`: necklaces with `k a` beads of each of `q` types for which
  every `k`-splitting has at least `(k - 1) q` cuts;
* `exists_measures_forall_cuts_le`: the uniform distributions on the intervals
  `[i / q, (i + 1) / q]`, for which every division among `k` thieves into equal shares needs at
  least `(k - 1) q` cuts.

Common to the proofs is `card_le_of_staircase`: a relation between `Fin q` and `Fin (s + 1)` that
goes weakly up to the right has at most `s + q` related pairs.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory

namespace TopComb.Necklace

/-- A relation `R` between the types `i : Fin q` and the pieces `p : Fin (s + 1)` such that the
pieces related to a later type do not precede the pieces related to an earlier type. If each type
has at least `k` related pieces, then `(k - 1) q ≤ s`. -/
theorem card_le_of_staircase {q s k : ℕ} (R : Fin q → Fin (s + 1) → Prop)
    (hR : ∀ i i' p p', i < i' → R i p → R i' p' → p ≤ p')
    (hk : ∀ i, ∃ g : Fin k → Fin (s + 1), Function.Injective g ∧ ∀ j, R i (g j)) :
    (k - 1) * q ≤ s := by
  classical
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  choose g hg hgR using hk
  -- the sum `i + p` is injective on the related pairs
  let F : Fin q × Fin k → Fin (q + s) := fun x => ⟨x.1.val + (g x.1 x.2).val, by omega⟩
  have hF : Function.Injective F := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have h' : i.val + (g i j).val = i'.val + (g i' j').val := congrArg Fin.val h
    rcases lt_trichotomy i i' with hlt | rfl | hlt
    · have := hR i i' _ _ hlt (hgR i j) (hgR i' j')
      rw [Fin.le_def] at this
      rw [Fin.lt_def] at hlt
      omega
    · have : g i j = g i j' := Fin.ext (by omega)
      rw [hg i this]
    · have := hR i' i _ _ hlt (hgR i' j') (hgR i j)
      rw [Fin.le_def] at this
      rw [Fin.lt_def] at hlt
      omega
  have h := Fintype.card_le_of_injective F hF
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  rcases k with _ | k
  · simp
  · rw [Nat.add_sub_cancel]
    nlinarith

variable {N q k s : ℕ}

/-- **Sharpness of the necklace theorem, discrete form.** If the types of the beads of the necklace
`b` are in increasing order and every one of the `k` thieves gets a bead of every type, then there
are at least `(k - 1) q` cuts. -/
theorem le_cuts_of_monotone {b : Fin N → Fin q} (hb : Monotone b) {c : Fin (s + 2) → ℕ}
    (hc : IsBeadCutSeq N c) (T : Fin (s + 1) → Fin k) (h : ∀ i j, 0 < beadShare b c T j i) :
    (k - 1) * q ≤ s := by
  refine card_le_of_staircase (fun i p => ∃ m : Fin N, b m = i ∧ InPiece c p m) ?_ fun i => ?_
  · rintro i i' p p' hii' ⟨m, rfl, hm⟩ ⟨m', rfl, hm'⟩
    by_contra! hlt
    have h1 : c p'.succ ≤ c p.castSucc := hc.1 (by rw [Fin.le_def]; simp; omega)
    exact absurd (hb (Fin.le_def.2 (hm'.2.trans_le (h1.trans hm.1)).le)) (not_le.2 hii')
  · have hx (j : Fin k) : ∃ p, T p = j ∧ ∃ m : Fin N, b m = i ∧ InPiece c p m := by
      obtain ⟨m, hm⟩ := card_pos.1 (h i j)
      obtain ⟨hbm, p, hp, hpm⟩ := (mem_filter.1 hm).2
      exact ⟨p, hp, m, hbm, hpm⟩
    choose g hg hgR using hx
    exact ⟨g, fun j j' hjj' => by rw [← hg j, ← hg j', hjj'], hgR⟩

/-- **Sharpness of the necklace theorem** (N. Alon, *Splitting necklaces* (1987), Theorem 1.1). For
`a ≥ 1` there is a necklace with `k a` beads of each of `q` types for which every `k`-splitting has
at least `(k - 1) q` cuts. -/
theorem exists_necklace_forall_isSplitting_le (k q : ℕ) {a : ℕ} (ha : 0 < a) :
    ∃ b : Fin (q * (k * a)) → Fin q, (∀ i, beadCount b i = k * a) ∧
      ∀ (s : ℕ) (c : Fin (s + 2) → ℕ) (T : Fin (s + 1) → Fin k), IsSplitting b c T →
        (k - 1) * q ≤ s := by
  let b : Fin (q * (k * a)) → Fin q := fun m => (finProdFinEquiv.symm m).1
  have hcount (i) : beadCount b i = k * a := by
    unfold beadCount
    refine Eq.trans (congrArg card ?_) ((card_map
      ((Function.Embedding.sectR i (Fin (k * a))).trans finProdFinEquiv.toEmbedding)).trans
      ((card_univ (α := Fin (k * a))).trans (Fintype.card_fin _)))
    ext m
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.trans_apply,
      Function.Embedding.sectR_apply, Equiv.coe_toEmbedding, b]
    constructor
    · rintro rfl
      exact ⟨(finProdFinEquiv.symm m).2, finProdFinEquiv.apply_symm_apply m⟩
    · rintro ⟨x, rfl⟩
      simp
  refine ⟨b, hcount, fun s c T h => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  refine le_cuts_of_monotone (b := b) (fun m m' hmm' => ?_) h.1 T fun i j => ?_
  · simp only [b, finProdFinEquiv_symm_apply, Fin.le_def, Fin.coe_divNat]
    exact Nat.div_le_div_right hmm'
  · have h1 := h.mul_beadShare j i
    rw [hcount i] at h1
    exact Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at h1
      exact (Nat.mul_pos hk ha).ne h1

/-- **Sharpness of the necklace theorem for measures** (N. Alon, *Splitting necklaces* (1987),
Theorems 1.2 and 2.1). There are `d` probability measures on `[0, 1]` without atoms, the uniform
distributions on `d` consecutive intervals, such that every division of `[0, 1]` among `q` thieves
that gives each thief `1 / q` of each measure has at least `(q - 1) d` cuts. -/
theorem exists_measures_forall_cuts_le (q d : ℕ) :
    ∃ μ : Fin d → Measure ℝ, (∀ i, IsProbabilityMeasure (μ i)) ∧ (∀ i, NullSingletonClass (μ i)) ∧
      (∀ i, μ i (Set.Icc 0 1) = 1) ∧
      ∀ (s : ℕ) (t : Fin (s + 2) → ℝ) (T : Fin (s + 1) → Fin q), IsCutSeq t →
        (∀ i k, ∑ j ∈ univ.filter (fun j => T j = k),
          (μ i).real (Set.Icc (t j.castSucc) (t j.succ)) = 1 / q) → (q - 1) * d ≤ s := by
  let I (i : Fin d) : Set ℝ := Set.Icc (i / d) ((i + 1) / d)
  have hd (i : Fin d) : (0 : ℝ) < d := by exact_mod_cast i.pos
  have hvol (i) : volume (I i) ≠ 0 := by
    have := hd i
    simp only [I, Real.volume_Icc, ne_eq, ENNReal.ofReal_eq_zero, not_le, sub_pos]
    gcongr
    linarith
  have hprob (i) : IsProbabilityMeasure (volume[|I i]) :=
    cond_isProbabilityMeasure_of_finite (hvol i) (by simp [I])
  have hac (i) : (volume[|I i]) ≪ volume := cond_absolutelyContinuous
  refine ⟨fun i => volume[|I i], hprob,
    fun i => ⟨fun x => hac i (measure_singleton x)⟩, fun i => ?_, fun s t T ht h => ?_⟩
  · have hsub : I i ⊆ Set.Icc 0 1 := by
      have h1 : ((i : ℕ) : ℝ) + 1 ≤ d := by exact_mod_cast i.isLt
      exact Set.Icc_subset_Icc (by have := hd i; positivity) ((div_le_one (hd i)).2 h1)
    rw [cond_apply measurableSet_Icc, Set.inter_eq_left.2 hsub]
    exact ENNReal.inv_mul_cancel (hvol i) (by simp)
  · refine card_le_of_staircase
      (fun i p => 0 < (volume[|I i]).real (Set.Icc (t p.castSucc) (t p.succ))) ?_ fun i => ?_
    · intro i i' p p' hii' hp hp'
      -- the ends of a piece of positive measure
      have key (i : Fin d) (p : Fin (s + 1))
          (hp : 0 < (volume[|I i]).real (Set.Icc (t p.castSucc) (t p.succ))) :
          t p.castSucc < (i + 1) / d ∧ (i : ℝ) / d < t p.succ := by
        constructor
        · by_contra! hle
          refine hp.ne' ((measureReal_eq_zero_iff (measure_ne_top _ _)).2 ?_)
          rw [cond_apply measurableSet_Icc]
          refine mul_eq_zero_of_right _ (measure_mono_null (t := {((i : ℝ) + 1) / d}) ?_
            (measure_singleton _))
          rintro x ⟨hx1, hx2⟩
          exact le_antisymm hx1.2 (hle.trans hx2.1)
        · by_contra! hle
          refine hp.ne' ((measureReal_eq_zero_iff (measure_ne_top _ _)).2 ?_)
          rw [cond_apply measurableSet_Icc]
          refine mul_eq_zero_of_right _ (measure_mono_null (t := {(i : ℝ) / d}) ?_
            (measure_singleton _))
          rintro x ⟨hx1, hx2⟩
          exact le_antisymm (hx2.2.trans hle) hx1.1
      by_contra! hlt
      have h1 : t p'.succ ≤ t p.castSucc := ht.1 (by rw [Fin.le_def]; simp; omega)
      have h2 : ((i : ℝ) + 1) / d ≤ i' / d := by
        have h3 : ((i : ℕ) : ℝ) + 1 ≤ i' := by exact_mod_cast hii'
        have := hd i
        gcongr
      linarith [(key i p hp).1, (key i' p' hp').2]
    · have hx (k : Fin q) : ∃ p, T p = k ∧
          0 < (volume[|I i]).real (Set.Icc (t p.castSucc) (t p.succ)) := by
        by_contra! hno
        have h0 : (1 : ℝ) / q ≤ 0 := by
          rw [← h i k]
          exact sum_nonpos fun p hp => hno p (mem_filter.1 hp).2
        have : (0 : ℝ) < q := by exact_mod_cast k.pos
        exact absurd h0 (not_le.2 (by positivity))
      choose g hg hgR using hx
      exact ⟨g, fun j j' hjj' => by rw [← hg j, ← hg j', hjj'], hgR⟩

end TopComb.Necklace
