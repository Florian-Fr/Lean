module

public import TopComb.Discrepancy.Layers
public import TopComb.TolerantTverberg.LargeTolerance
public import TopComb.TolerantTverberg.Sharp.Clean
public import TopComb.TolerantTverberg.Sharp.FullPacking

/-!
# Witness families and one partition for several maps

Fix `r, d ≥ 2`. For a continuous map `f` from the simplex on `V` to `ℝ^d` the bad partial labelings
have a small avoidance net. A witness for a member `g` of the net is a good partial labeling of
bounded size that `g` avoids.

* `exists_maximal_witnesses`: a maximal family of witnesses for `g` with pairwise disjoint supports.
  Outside of the union of the supports the word `g` is clean.
* `card_hits_add_card_realizes_le`: the count (4.9). If the deletion of `Y` turns the labeling `χ`
  into a bad labeling that `g` avoids, then `Y` contains all agreements of `χ` and `g` and meets the
  support of every witness that `χ` realizes.
* `packingCond_sigma`: the packing condition for a disjoint union of index sets.
* `exists_forall_isTolerant_of_finitely_many_maps`: Lemma 4.6. For `b` continuous maps on the same
  `n` vertices one `r`-partition has tolerance `t` for every map and every
  `t < n / r - C n^(1/2 - 1/(2d))`.

Source: M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with tolerance*,
arXiv:2612.30206, Section 4.3.
-/

@[expose] public section

open Finset TopComb.Discrepancy

namespace TopComb.TolerantTverberg

variable {V : Type} [Fintype V] {r d : ℕ}

/-! ### Witness families -/

/-- A good partial labeling has a nonempty support. -/
theorem assigned_nonempty_of_notMem_badLabelings {E : Type*} (hr : 0 < r) {f : (V → ℝ) → E}
    {w : V → Option (Fin r)} (hw : w ∉ badLabelings r f) : (assigned w).Nonempty := by
  obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.2 hw
  obtain ⟨x, hx, -⟩ := Set.mem_iInter.1 hy ⟨0, hr⟩
  obtain ⟨v, hv⟩ := face_nonempty_iff.1 ⟨x, hx⟩
  exact ⟨v, mem_assigned.2 ⟨_, hv⟩⟩

open Classical in
/-- **A maximal family of witnesses** for `g` with pairwise disjoint supports. The word `g` is clean
on every set that is disjoint from the supports. -/
theorem exists_maximal_witnesses (hr : 0 < r) (f : (V → ℝ) → Fin d → ℝ) (K : ℕ) (g : V → Fin r) :
    ∃ W : Finset (V → Option (Fin r)), (∀ w ∈ W, IsWitness f K g univ w) ∧
      (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → Disjoint (assigned w) (assigned w')) ∧
      ∀ U, Disjoint U (W.biUnion assigned) → IsClean f K g U := by
  let P : Finset (Finset (V → Option (Fin r))) := {W | (∀ w ∈ W, IsWitness f K g univ w) ∧
    ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → Disjoint (assigned w) (assigned w')}
  obtain ⟨W, hW, hmax⟩ := exists_max_image P card ⟨∅, by simp [P]⟩
  obtain ⟨-, hW1, hW2⟩ := mem_filter.1 hW
  refine ⟨W, hW1, hW2, fun U hU w hw => ?_⟩
  obtain ⟨v, hv⟩ := assigned_nonempty_of_notMem_badLabelings hr hw.1
  have hdisj : ∀ w' ∈ W, Disjoint (assigned w) (assigned w') := fun w' hw' =>
    hU.mono hw.2.2.1 (subset_biUnion_of_mem assigned hw')
  have hwW : w ∉ W := fun h => disjoint_left.1 (hdisj w h) hv hv
  have h1 : insert w W ∈ P := by
    refine mem_filter.2 ⟨mem_univ _, fun w' hw' => ?_, fun w₁ h₁ w₂ h₂ hne => ?_⟩
    · rcases mem_insert.1 hw' with rfl | h
      · exact ⟨hw.1, hw.2.1, subset_univ _, hw.2.2.2⟩
      · exact hW1 _ h
    · rcases mem_insert.1 h₁ with rfl | h₁' <;> rcases mem_insert.1 h₂ with rfl | h₂'
      · exact absurd rfl hne
      · exact hdisj _ h₂'
      · exact (hdisj _ h₁').symm
      · exact hW2 _ h₁' _ h₂' hne
  have h2 := hmax _ h1
  rw [card_insert_of_notMem hwW] at h2
  omega

open Classical in
/-- **The count (4.9) of arXiv:2612.30206.** Let the deletion of `Y` turn `χ` into a bad partial
labeling that `g` avoids. Then `Y` has at least as many elements as there are agreements of `χ` and
`g` and witnesses in `W` realized by `χ` together. -/
theorem card_hits_add_card_realizes_le {f : (V → ℝ) → Fin d → ℝ} {K : ℕ} {g χ : V → Fin r}
    {W : Finset (V → Option (Fin r))} (hW : ∀ w ∈ W, IsWitness f K g univ w)
    (hWd : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → Disjoint (assigned w) (assigned w')) {Y : Finset V}
    (hY : deleteLabels χ Y ∈ badLabelings r f) (hg : ∀ v, deleteLabels χ Y v ≠ some (g v)) :
    #{v | g v = χ v} + #{w ∈ W | Realizes χ w} ≤ #Y := by
  let R : Finset (V → Option (Fin r)) := {w ∈ W | Realizes χ w}
  have h1 : ∀ w ∈ R, (Y ∩ assigned w).Nonempty := by
    intro w hw
    obtain ⟨hw1, hw2⟩ := mem_filter.1 hw
    by_contra hcon
    refine (hW w hw1).1 (Set.subset_empty_iff.1 (le_trans ?_ (le_of_eq hY)))
    refine Set.iInter_mono fun i => Set.image_mono (face_mono fun v hv => ?_)
    exact deleteLabels_eq_some.2 ⟨hw2 v i hv, fun hvY =>
      hcon ⟨v, mem_inter.2 ⟨hvY, mem_assigned.2 ⟨i, hv⟩⟩⟩⟩
  have h2 : #R ≤ #(R.biUnion fun w => Y ∩ assigned w) :=
    card_le_card_biUnion (fun w hw w' hw' hne => (hWd w (mem_filter.1 hw).1 w'
      (mem_filter.1 hw').1 hne).mono inter_subset_right inter_subset_right) h1
  refine (Nat.add_le_add_left h2 _).trans ?_
  rw [← card_union_of_disjoint]
  · refine card_le_card (union_subset (fun v hv => ?_) (biUnion_subset.2 fun w _ =>
      inter_subset_left))
    exact mem_of_avoids hg (mem_filter.1 hv).2.symm
  · refine disjoint_left.2 fun v hv hv' => ?_
    obtain ⟨w, hw, hvw⟩ := mem_biUnion.1 hv'
    obtain ⟨a, ha⟩ := mem_assigned.1 (mem_inter.1 hvw).2
    refine (hW w (mem_filter.1 hw).1).2.1 v ?_
    rw [ha, (mem_filter.1 hv).2, (mem_filter.1 hw).2 _ _ ha]

/-! ### Several maps -/

/-- **The packing condition for a disjoint union** of `b` index sets, with the constant `b C`. -/
theorem packingCond_sigma {S A : Type} [DecidableEq S] {b k E : ℕ} {C η : ℝ} {G : Fin b → Type}
    {I : ∀ j, G j → A → S → Bool} {T : ∀ j, G j → Finset S}
    (h : ∀ j, PackingCond k E C η (I j) (T j)) :
    PackingCond k E (b * C) η (fun g : Σ j, G j => I g.1 g.2) fun g => T g.1 g.2 := by
  classical
  intro U m hm hmU P hP hPd
  let e : ∀ j, G j × A → (Σ j, G j) × A := fun j p => (⟨j, p.1⟩, p.2)
  have he : ∀ j, (e j).Injective := fun j p q hpq => by
    simp only [e, Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at hpq
    exact Prod.ext hpq.1 hpq.2
  have h1 : ∀ j, (#{p ∈ P | p.1.1 = j} : ℝ) ≤
      C * ((#U : ℝ) / m) ^ k * max 1 ((#U : ℝ) ^ (1 - 1 / (k : ℝ)) / m) ^ E := by
    intro j
    have h2 : #{p ∈ P | p.1.1 = j} ≤ #(P.preimage (e j) (he j).injOn) := by
      refine (card_le_card fun p hp => ?_).trans (card_image_le (f := e j))
      obtain ⟨hp1, rfl⟩ := mem_filter.1 hp
      exact mem_image.2 ⟨(p.1.2, p.2), mem_preimage.2 hp1, rfl⟩
    refine le_trans (by exact_mod_cast h2) (h j U m hm hmU _ (fun p hp => ?_)
      fun p hp p' hp' hne => ?_)
    · exact hP _ (mem_preimage.1 hp)
    · exact hPd _ (mem_preimage.1 hp) _ (mem_preimage.1 hp') ((he j).ne hne)
  calc (#P : ℝ) = ∑ j : Fin b, (#{p ∈ P | p.1.1 = j} : ℝ) := by
        exact_mod_cast card_eq_sum_card_fiberwise (f := fun p : (Σ j, G j) × A => p.1.1)
          (t := univ) (by simp)
    _ ≤ ∑ _j : Fin b, C * ((#U : ℝ) / m) ^ k *
        max 1 ((#U : ℝ) ^ (1 - 1 / (k : ℝ)) / m) ^ E := sum_le_sum fun j _ => h1 j
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- The logarithm of the size of a union of `b` nets. -/
private theorem log_two_mul_sum_le {b : ℕ} {m : Fin b → ℕ} {L : ℝ} (hL : 0 ≤ L)
    (hm : ∀ j, Real.log (2 * m j) ≤ L) : Real.log (2 * (∑ j, m j : ℕ)) ≤ b + L := by
  have h1 : ∀ j, 2 * (m j : ℝ) ≤ Real.exp L := by
    intro j
    rcases (m j).eq_zero_or_pos with h | h
    · rw [h]
      simpa using (Real.exp_pos L).le
    · exact (Real.log_le_iff_le_exp (by positivity)).1 (hm j)
  have h2 : 2 * ((∑ j, m j : ℕ) : ℝ) ≤ Real.exp (b + L) := by
    push_cast
    rw [mul_sum]
    calc _ ≤ ∑ _j : Fin b, Real.exp L := sum_le_sum fun j _ => h1 j
      _ = b * Real.exp L := by simp
      _ ≤ Real.exp b * Real.exp L := by
          gcongr
          linarith [Real.add_one_le_exp (b : ℝ)]
      _ = _ := (Real.exp_add _ _).symm
  rcases (∑ j, m j).eq_zero_or_pos with h | h
  · rw [h]
    simp only [Nat.cast_zero, mul_zero, Real.log_zero]
    positivity
  · exact (Real.log_le_iff_le_exp (by positivity)).2 h2

/-- **Lemma 4.6 of arXiv:2612.30206.** For `r, d ≥ 2` and `b` there is a constant `C` such that for
any `b` continuous maps from the simplex on `n` vertices to `ℝ^d` one `r`-partition has tolerance
`t` for every map and every `t < n / r - C n^(1/2 - 1/(2d))`. -/
theorem exists_forall_isTolerant_of_finitely_many_maps (hr : 2 ≤ r) (hd : 2 ≤ d) (b : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (V : Type) [Fintype V] (f : Fin b → (V → ℝ) → Fin d → ℝ),
    (∀ j, ContinuousOn (f j) (simplex V)) → ∃ c : V → Fin r, ∀ (j : Fin b) (t : ℕ),
      (t : ℝ) < Fintype.card V / r - C * (Fintype.card V : ℝ) ^ alpha d →
      IsTolerant (f j) c t := by
  classical
  have hs : r ≤ 2 ^ r := Nat.lt_two_pow_self.le
  have hq : IsPrimePow (2 ^ r) := Nat.prime_two.isPrimePow.pow (by omega)
  set q := 2 ^ r with hqdef
  set κ := (q - 1) * (d + 1) with hκ
  have hκ1 : 1 ≤ κ := Nat.mul_pos (Nat.sub_pos_of_lt hq.one_lt) (Nat.succ_pos d)
  set K := Kq d q with hK
  have hK1 : 1 ≤ K := (Nat.one_le_pow _ _ (by have := hq.one_lt; omega)).trans (le_max_right _ _)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  obtain ⟨C, η, E, hC, hη, hpack⟩ := exists_packingCond_color_fibers hs hr hd
  obtain ⟨C', hC', H⟩ := exists_forall_le_card_hits_add_card_realizes r d E K (by omega) hd
    hK1 (b + 2 * r * κ) (b * C) η (1 / r) 1 hη one_pos
  refine ⟨C' + κ, by positivity, fun V _ f hf => ?_⟩
  set n := Fintype.card V with hn
  have hα0 : 0 ≤ alpha d := by
    have h1 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have h2 : 1 / (2 * (d : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    unfold alpha
    linarith
  rcases Nat.lt_or_ge n κ with hsmall | hlarge
  · -- few vertices
    refine ⟨fun _ => ⟨0, by omega⟩, fun j t ht => absurd ht (not_lt.2 ?_)⟩
    refine le_trans ?_ (Nat.cast_nonneg t)
    rcases n.eq_zero_or_pos with h0 | h0
    · rw [h0]
      have : (0 : ℝ) ≤ (C' + κ) * ((0 : ℕ) : ℝ) ^ alpha d := by positivity
      simpa using this
    · have h1 : (1 : ℝ) ≤ (n : ℝ) ^ alpha d := Real.one_le_rpow (by exact_mod_cast h0) hα0
      have h2 : (n : ℝ) / r ≤ n := div_le_self (Nat.cast_nonneg _)
        (by exact_mod_cast (by omega : 1 ≤ r))
      have h3 : (n : ℝ) ≤ κ := by exact_mod_cast hsmall.le
      have h4 : (C' + κ) * 1 ≤ (C' + κ) * (n : ℝ) ^ alpha d := by gcongr
      linarith
  have hn1 : 1 ≤ n := hκ1.trans hlarge
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hκ1' : (1 : ℝ) ≤ κ := by exact_mod_cast hκ1
  set L := Real.log (Real.exp 1 * n) with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
    linarith [Real.log_nonneg hn1']
  -- the nets
  have hnet : ∀ j, ∃ F : Finset (V → Fin r), IsAvoidanceNet F (badLabelings r (f j)) ∧
      Real.log (2 * #F) ≤ 2 * r * κ * L ^ 2 := by
    intro j
    obtain ⟨F, hF, hFc⟩ := exists_isAvoidanceNet_log_le hr (Fintype.card_fin r) hn.symm hκ1 hlarge
      (badLabelings r (f j))
      fun W hW => not_fullyShatters_badLabelings (by omega) hq hs (hf j) hW
    refine ⟨F, hF, hFc.trans ?_⟩
    have h1 : 1 ≤ Real.exp 1 * n / κ := by
      rw [one_le_div (by positivity)]
      calc (κ : ℝ) ≤ n := by exact_mod_cast hlarge
        _ ≤ _ := le_mul_of_one_le_left (by positivity) (Real.one_le_exp zero_le_one)
    have h2 : Real.log (Real.exp 1 * n / κ) ≤ L :=
      Real.log_le_log (by positivity) (div_le_self (by positivity) hκ1')
    have h3 := pow_le_pow_left₀ (Real.log_nonneg h1) h2 2
    gcongr
  choose F hF hFc using hnet
  -- the witness families
  choose W hW hWd hWc using fun (j : Fin b) (g : {g // g ∈ F j}) =>
    exists_maximal_witnesses (by omega) (f j) K g.1
  obtain ⟨χ, hχ⟩ := H V (Σ j, {g // g ∈ F j}) (Fin r) (fun g a v => decide (g.2.1 v = a))
    (fun _ => ∅) (fun g => W g.1 g.2) hn1 (Fintype.card_fin r) (by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_coe]
      refine (log_two_mul_sum_le (by positivity) hFc).trans ?_
      have h1 : (b : ℝ) * 1 ≤ b * L ^ 2 := by gcongr; exact one_le_pow₀ hL1
      rw [← hn, ← hL]
      linarith)
    (fun g v => by
      rw [one_div, inv_mul_cancel₀ hr0.ne', Nat.one_le_cast]
      exact card_pos.2 ⟨g.2.1 v, by simp⟩) (by simp)
    (fun g w hw => ⟨assigned_nonempty_of_notMem_badLabelings (by omega) (hW g.1 g.2 w hw).1,
      (hW g.1 g.2 w hw).2.2.2⟩)
    (fun g => hWd g.1 g.2) (packingCond_sigma (I := fun j g a v => decide (g.1 v = a))
      (T := fun j g => ∅ ∪ (W j g).biUnion assigned) fun j =>
        hpack V {g // g ∈ F j} (f j) (hf j) (fun g => g.1) _ fun g U hU =>
          hWc j g U (by simpa using hU))
  refine ⟨χ, fun j t ht => isTolerant_iff_deleteLabels.2 fun Y hY hbad => ?_⟩
  obtain ⟨g, hg, hgχ⟩ := hF j _ hbad
  have h1 := hχ ⟨j, g, hg⟩
  have h2 := card_hits_add_card_realizes_le (hW j ⟨g, hg⟩) (hWd j ⟨g, hg⟩) hbad hgχ
  have h3 : (#{v | g v = χ v} : ℝ) + #{w ∈ W j ⟨g, hg⟩ | Realizes χ w} ≤ t := by
    exact_mod_cast h2.trans hY
  simp only [decide_eq_true_eq] at h1
  have h4 : rho d n = (n : ℝ) ^ alpha d := rfl
  rw [← hn, h4] at h1
  have h5 : 0 ≤ (κ : ℝ) * (n : ℝ) ^ alpha d := by positivity
  have h6 : 1 / (r : ℝ) * n = n / r := by ring
  linarith

end TopComb.TolerantTverberg
