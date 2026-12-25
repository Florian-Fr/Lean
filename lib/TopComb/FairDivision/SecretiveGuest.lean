module

public import TopComb.FairDivision.WeakKKM

/-!
# A secretive guest and rent division for more participants than pieces

P. Soberón, *Fair distributions for more participants than allocations* (arXiv:2110.03600),
Theorems 1.2 and 1.5. The partition into `d + 1` pieces is a point of the simplex of the piece
lengths, and `A i j` is the set of the partitions at which guest `i` accepts the piece `j`.

* `weak_kkm_secretive`: if `A` is a `d`-weak KKM cover for `N` guests, then there is a partition
  such that, whichever piece is removed, the other `d` pieces can be given to `d` different guests
  who accept them. With one further guest whose preferences are secret this is Theorem 1.2, stated
  for the cuts of `[0, 1]` in `fair_partition_secretive`.
* `rent_division_after_deletions` and `rent_division`: the rental versions, in which a tenant
  accepts only free rooms whenever there is a free room (Theorem 1.5, and its extension to absent
  tenants).
* `rent_division_secretive`: the rental version with a secretive tenant.

The secretive guest enters the averaging argument of `TopComb.FairDivision.WeakKKM` with the weight
one for every piece (`exists_balanced_weights`); the rental versions follow from the cyclic shift
of the labels as in the paper.
-/

@[expose] public section

noncomputable section

open Set Metric Filter
open scoped Topology BigOperators Classical

namespace TopComb.FairDivision

variable {n d r : ℕ}

private theorem le_card_filter (hrn : r ≤ n) (p : Fin n → Prop)
    (h : ∀ S : Finset (Fin n), S.card = n - r + 1 → ∃ i ∈ S, p i) :
    r ≤ (Finset.univ.filter p).card := by
  by_contra! hbad
  have hc := (Finset.card_compl_add_card (Finset.univ.filter p)).trans (Fintype.card_fin n)
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq
    (show n - r + 1 ≤ (Finset.univ.filter p)ᶜ.card by omega)
  obtain ⟨i, hi, hp⟩ := h S hcard
  exact Finset.mem_compl.mp (hS hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)

/-- **Balanced weights.** Let `w i j` be continuous nonnegative weights on the simplex such that at
each point any `n - r + 1` guests include one with a positive weight on a piece of positive length.
Then at some point there is a nonnegative matrix `q`, positive exactly where the weight and the
length are, with equal row sums, with column sums at most `1`, and at least `r` of them equal to
`1`. -/
theorem exists_balanced_weights (hr : 0 < r) (hrn : r ≤ n)
    (w : Fin n → Fin (d + 1) → (Fin (d + 1) → ℝ) → ℝ)
    (hcont : ∀ i j, ContinuousOn (w i j) (simplex (Fin (d + 1))))
    (hw : ∀ i j x, x ∈ simplex (Fin (d + 1)) → 0 ≤ w i j x)
    (hadm : ∀ x ∈ simplex (Fin (d + 1)), ∀ S : Finset (Fin n), S.card = n - r + 1 →
      ∃ i ∈ S, ∃ j, 0 < w i j x ∧ 0 < x j) :
    ∃ x ∈ simplex (Fin (d + 1)), ∃ q : Fin (d + 1) → Fin n → ℝ, (∀ j i, 0 ≤ q j i) ∧
      (∀ j i, 0 < q j i ↔ 0 < w i j x ∧ 0 < x j) ∧ (∀ j l, ∑ i, q j i = ∑ i, q l i) ∧
      (∀ i, ∑ j, q j i ≤ 1) ∧
      r ≤ (Finset.univ.filter fun i => ∑ j, q j i = 1).card := by
  let P := simplex (Fin (d + 1))
  let a (i j) (x : Fin (d + 1) → ℝ) := w i j x * x j
  let f (i) (x : Fin (d + 1) → ℝ) := ∑ j, a i j x
  have ha (i j x) (hx : x ∈ P) : 0 ≤ a i j x := mul_nonneg (hw i j x hx) (hx.1 j)
  have hca (i j) : ContinuousOn (a i j) P := (hcont i j).mul (continuous_apply j).continuousOn
  have hcf (i) : ContinuousOn (f i) P := continuousOn_finsetSum _ fun j _ => hca i j
  have hpos (x) (hx : x ∈ P) (S : Finset (Fin n)) (hS : S.card = n - r + 1) :
      ∃ i ∈ S, 0 < f i x := by
    obtain ⟨i, hi, j, hwj, hxj⟩ := hadm x hx S hS
    exact ⟨i, hi, Finset.sum_pos' (fun b _ => ha i b x hx)
      ⟨j, Finset.mem_univ j, mul_pos hwj hxj⟩⟩
  -- the threshold: the minimum over the sets of `n - r + 1` guests of the maximum on the set
  let B := {S : Finset (Fin n) // S.card = n - r + 1}
  have hne (S : B) : S.val.Nonempty := Finset.card_pos.mp (S.property.symm ▸ Nat.succ_pos _)
  have hBne : Nonempty B := by
    obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq
      (show n - r + 1 ≤ (Finset.univ : Finset (Fin n)).card by
        rw [Finset.card_univ, Fintype.card_fin]
        omega)
    exact ⟨S, hS⟩
  let b (x : Fin (d + 1) → ℝ) := Finset.univ.inf' Finset.univ_nonempty
    fun S : B => S.val.sup' (hne S) fun i => f i x
  have hb : ContinuousOn b P := ContinuousOn.finset_inf'_apply Finset.univ_nonempty fun S _ =>
    ContinuousOn.finset_sup'_apply (hne S) fun i _ => hcf i
  have hbpos (x) (hx : x ∈ P) : 0 < b x := by
    refine (Finset.lt_inf'_iff _).2 fun S _ => (Finset.lt_sup'_iff _).2 ?_
    exact hpos x hx S.val S.property
  have hbfull (x) (S : Finset (Fin n)) (hS : S.card = n - r + 1) : ∃ i ∈ S, b x ≤ f i x := by
    obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' (hne ⟨S, hS⟩) (fun i => f i x)
    exact ⟨i, hi, (Finset.inf'_le _ (Finset.mem_univ (⟨S, hS⟩ : B))).trans_eq he⟩
  let den (i x) := max (f i x) (b x)
  have hd (i x) (hx : x ∈ P) : 0 < den i x := (hbpos x hx).trans_le (le_max_right _ _)
  let q (j i x) := a i j x / den i x
  have hq (j i x) (hx : x ∈ P) : 0 ≤ q j i x := div_nonneg (ha i j x hx) (hd i x hx).le
  have hcq (j i) : ContinuousOn (q j i) P :=
    (hca i j).div ((hcf i).sup hb) (fun x hx => (hd i x hx).ne')
  have hcol (x) (hx : x ∈ P) (i) : ∑ j, q j i x ≤ 1 := by
    unfold q
    rw [← Finset.sum_div]
    exact div_le_one_of_le₀ (le_max_left (f i x) (b x)) (hd i x hx).le
  have hfull (x) (hx : x ∈ P) (S : Finset (Fin n)) (hS : S.card = n - r + 1) :
      ∃ i ∈ S, ∑ j, q j i x = 1 := by
    obtain ⟨i, hi, hbi⟩ := hbfull x S hS
    refine ⟨i, hi, ?_⟩
    unfold q
    rw [← Finset.sum_div]
    change f i x / max (f i x) (b x) = 1
    rw [max_eq_left hbi, div_self ((hbpos x hx).trans_le hbi).ne']
  let u (j x) := ∑ i, q j i x
  let z (x) := ∑ j, u j x
  have hu (j x) (hx : x ∈ P) : 0 ≤ u j x := Finset.sum_nonneg fun i _ => hq j i x hx
  have hcu (j) : ContinuousOn (u j) P := continuousOn_finsetSum _ fun i _ => hcq j i
  have hcz : ContinuousOn z P := continuousOn_finsetSum _ fun j _ => hcu j
  have hz (x) (hx : x ∈ P) : 0 < z x := by
    obtain ⟨S⟩ := hBne
    obtain ⟨i, -, hi⟩ := hfull x hx S.1 S.2
    unfold z u
    rw [Finset.sum_comm]
    exact Finset.sum_pos' (fun a _ => Finset.sum_nonneg fun j _ => hq j a x hx)
      ⟨i, Finset.mem_univ i, hi.symm ▸ one_pos⟩
  let g (x j) := u j x / z x
  have hcg : ContinuousOn g P := continuousOn_pi.mpr fun j =>
    (hcu j).div hcz fun x hx => (hz x hx).ne'
  have hg : MapsTo g P P := by
    intro x hx
    refine ⟨fun j => div_nonneg (hu j x hx) (hz x hx).le, ?_⟩
    unfold g
    rw [← Finset.sum_div]
    exact div_self (hz x hx).ne'
  have hface (x) (_hx : x ∈ P) (j) (hj : x j = 0) : g x j = 0 := by
    simp [g, u, q, a, hj]
  obtain ⟨x, hx, hbar⟩ := simplex_surjective hcg hg hface barycenter_mem
  refine ⟨x, hx, fun j i => q j i x, fun j i => hq j i x hx, fun j i => ?_, fun j l => ?_,
    hcol x hx, ?_⟩
  · rw [div_pos_iff_of_pos_right (hd i x hx)]
    refine ⟨fun h => ⟨pos_of_mul_pos_left h (hx.1 j), pos_of_mul_pos_right h (hw i j x hx)⟩,
      fun h => mul_pos h.1 h.2⟩
  · exact (div_left_inj₀ (hz x hx).ne').mp ((congrFun hbar j).trans (congrFun hbar l).symm)
  · exact le_card_filter hrn _ (hfull x hx)

/-- The weighted form of the theorem on a secretive guest: at each point any `N - d + 1` guests
include one with a positive weight on a piece of positive length. Then at some point all lengths are
positive and, for each piece `j₀`, the other pieces have a matching into the guests with positive
weights. -/
theorem weighted_matching_secretive {N : ℕ} (hdN : d ≤ N)
    (w : Fin N → Fin (d + 1) → (Fin (d + 1) → ℝ) → ℝ)
    (hcont : ∀ i j, ContinuousOn (w i j) (simplex (Fin (d + 1))))
    (hw : ∀ i j x, x ∈ simplex (Fin (d + 1)) → 0 ≤ w i j x)
    (hadm : ∀ x ∈ simplex (Fin (d + 1)), ∀ S : Finset (Fin N), S.card = N - d + 1 →
      ∃ i ∈ S, ∃ j, 0 < w i j x ∧ 0 < x j) :
    ∃ x ∈ simplex (Fin (d + 1)), ∀ j₀ : Fin (d + 1),
      ∃ π : {j // j ≠ j₀} ↪ Fin N, ∀ j, 0 < w (π j) j x := by
  -- the secretive guest is the last one, with the weight one for every piece
  obtain ⟨x, hx, q, hq, hqpos, hrow, hcol, hfull⟩ :=
    exists_balanced_weights (n := N + 1) (r := d + 1) (Nat.succ_pos d) (by omega)
      (fun i j x => Fin.lastCases (motive := fun _ => ℝ) 1 (fun i => w i j x) i)
      (fun i j => by
        cases i using Fin.lastCases with
        | last => simpa using continuousOn_const
        | cast i => simpa using hcont i j)
      (fun i j x hx => by
        cases i using Fin.lastCases with
        | last => simp
        | cast i => simpa using hw i j x hx)
      (fun x hx S hS => by
        by_cases hl : Fin.last N ∈ S
        · obtain ⟨j, hj⟩ := exists_pos_coordinate hx
          exact ⟨_, hl, j, by simp, hj⟩
        · obtain ⟨i, hi, j, h, hj⟩ := hadm x hx (S.preimage Fin.castSucc
            (Fin.castSucc_injective N).injOn) (by
              rw [Finset.card_preimage, Finset.filter_true_of_mem fun i hi => ?_, hS]
              · omega
              · cases i using Fin.lastCases with
                | last => exact absurd hi hl
                | cast i => exact mem_range_self i)
          exact ⟨i.castSucc, by simpa using hi, j, by simpa using h, hj⟩)
  have hrow1 (j) : 1 ≤ ∑ i, q j i := by
    have h1 : ((d + 1 : ℕ) : ℝ) ≤ ∑ i, ∑ l, q l i := by
      calc ((d + 1 : ℕ) : ℝ) ≤ (Finset.univ.filter fun i => ∑ j, q j i = 1).card := by
            exact_mod_cast hfull
        _ = ∑ i ∈ Finset.univ.filter fun i => ∑ j, q j i = 1, ∑ l, q l i := by
            rw [Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2]
            simp
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun i _ _ => Finset.sum_nonneg fun l _ => hq l i
    rw [Finset.sum_comm, Finset.sum_congr rfl fun l _ => hrow l j, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact le_of_mul_le_mul_left (by simpa using h1) (by positivity : (0 : ℝ) < ((d + 1 : ℕ) : ℝ))
  have hxpos (j) : 0 < x j := by
    obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
      (f := fun _ : Fin (N + 1) => 0) (g := q j) (by simpa using lt_of_lt_of_le one_pos (hrow1 j))
    exact ((hqpos j i).mp hi).2
  refine ⟨x, hx, fun j₀ => ?_⟩
  let t (j : {j // j ≠ j₀}) := Finset.univ.filter fun i : Fin N => 0 < q j i.castSucc
  have hHall (s : Finset {j // j ≠ j₀}) : s.card ≤ (s.biUnion t).card := by
    let L := s.biUnion t
    have hmap (F : Fin (d + 1) → ℝ) :
        ∑ j ∈ s, F j = ∑ j ∈ s.map (Function.Embedding.subtype _), F j :=
      (Finset.sum_map s (Function.Embedding.subtype _) F).symm
    have hA : ∑ j ∈ s, q j (Fin.last N) < 1 := by
      refine lt_of_lt_of_le ?_ (hcol (Fin.last N))
      rw [hmap fun j => q j (Fin.last N)]
      refine Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ j₀) ?_ ?_
        fun j _ _ => hq j _
      · simp
      · exact (hqpos _ _).mpr ⟨by simp, hxpos j₀⟩
    have hL : (s.card : ℝ) < L.card + 1 := by
      calc (s.card : ℝ) = ∑ _j ∈ s, (1 : ℝ) := by simp
        _ ≤ ∑ j ∈ s, ∑ i, q j i := Finset.sum_le_sum fun j _ => hrow1 j
        _ = ∑ j ∈ s, ∑ i : Fin N, q j i.castSucc + ∑ j ∈ s, q j (Fin.last N) := by
          simp only [Fin.sum_univ_castSucc, Finset.sum_add_distrib]
        _ < ∑ j ∈ s, ∑ i : Fin N, q j i.castSucc + 1 := by gcongr
        _ = ∑ j ∈ s, ∑ i ∈ L, q j i.castSucc + 1 := by
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          refine (Finset.sum_subset (Finset.subset_univ L) fun i _ hiL => ?_).symm
          refine le_antisymm (le_of_not_gt fun h => hiL ?_) (hq j _)
          exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
        _ = ∑ i ∈ L, ∑ j ∈ s, q j i.castSucc + 1 := by rw [Finset.sum_comm]
        _ ≤ ∑ _i ∈ L, (1 : ℝ) + 1 := by
          gcongr with i hi
          rw [hmap fun j => q j i.castSucc]
          exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun j _ _ => hq j _).trans (hcol _)
        _ = _ := by simp
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hL)
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  refine ⟨⟨f, hf⟩, fun j => ?_⟩
  simpa using ((hqpos _ _).mp (Finset.mem_filter.mp (hft j)).2).1

/-- **A secretive guest.** Let `A` be a `d`-weak KKM cover of the simplex of the lengths of `d + 1`
pieces for `N ≥ d` guests. Then there is a partition `x` such that for each piece `j₀` the other `d`
pieces can be given to different guests who accept them at `x`. A further guest can therefore have
any piece they like (arXiv:2110.03600, Theorem 1.2). -/
theorem weak_kkm_secretive {N : ℕ} (hdN : d ≤ N)
    (A : Fin N → Fin (d + 1) → Set (Fin (d + 1) → ℝ)) (hA : IsWeakKKMCover d A) :
    ∃ x ∈ simplex (Fin (d + 1)), ∀ j₀ : Fin (d + 1),
      ∃ π : {j // j ≠ j₀} ↪ Fin N, ∀ j, x ∈ A (π j) j := by
  let δ (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex (m : ℕ) : ∃ x ∈ simplex (Fin (d + 1)), ∀ j₀ : Fin (d + 1),
      ∃ π : {j // j ≠ j₀} ↪ Fin N, ∀ j, 0 < preferenceWeight (A (π j) j) (δ m) x := by
    apply weighted_matching_secretive hdN (fun i j => preferenceWeight (A i j) (δ m))
    · exact fun i j => (continuous_preferenceWeight _ _).continuousOn
    · exact fun i j x _ => preferenceWeight_nonneg _ _ x
    · intro x hx S hS
      obtain ⟨j, hj, hp⟩ := (hA.cover S hS).exists_pos hx
      obtain ⟨i, hi, hij⟩ := mem_iUnion₂.mp hj
      exact ⟨i, hi, j, preferenceWeight_pos_of_mem (by unfold δ; positivity) hij, hp⟩
  choose x hx hmatch using hex
  obtain ⟨p, hp, φ, hφ, hlim⟩ := (compact_simplex (Fin (d + 1))).tendsto_subseq hx
  refine ⟨p, hp, fun j₀ => ?_⟩
  have hfre : ∃ᶠ m in atTop, ∃ π : {j // j ≠ j₀} ↪ Fin N, ∀ j,
      0 < preferenceWeight (A (π j) j) (δ (φ m)) (x (φ m)) :=
    Frequently.of_forall fun m => hmatch (φ m) j₀
  obtain ⟨π, hπ⟩ := Filter.frequently_exists.mp hfre
  refine ⟨π, fun j => ?_⟩
  obtain ⟨m, hm⟩ := hπ.exists
  have hne : (A (π j) j).Nonempty := (preferenceWeight_pos_iff.mp (hm j)).1
  have hbound : ∃ᶠ m in atTop, infDist (x (φ m)) (A (π j) j) ≤ δ (φ m) :=
    hπ.mono (fun _ h => (preferenceWeight_pos_iff.mp (h j)).2.le)
  have ht : Tendsto (fun m => infDist (x (φ m)) (A (π j) j)) atTop (𝓝 (infDist p (A (π j) j))) :=
    (continuous_infDist_pt _).continuousAt.tendsto.comp hlim
  have hle : infDist p (A (π j) j) ≤ 0 :=
    le_of_tendsto_of_tendsto_of_frequently ht (hδlim.comp hφ.tendsto_atTop) hbound
  exact ((hA.isClosed (π j) j).mem_iff_infDist_zero hne).mpr (le_antisymm hle infDist_nonneg)

/-- **Cake division with a secretive guest** (Theorem 1.2 of arXiv:2110.03600). There are `d + 1`
pieces and, besides Alice, `N ≥ d` guests. Guest `i` prefers the piece `j` of the partition with the
lengths `x` if `x ∈ A i j`; these sets are closed, and at each partition any `N - d + 1` guests
include one who prefers a piece of positive length. Then `[0, 1]` can be cut at points `u` such
that, whichever piece `j₀` Alice prefers, the other pieces can be given to `d` different guests who
prefer them. -/
theorem fair_partition_secretive {N : ℕ} (hdN : d ≤ N)
    (A : Fin N → Fin (d + 1) → Set (Fin (d + 1) → ℝ)) (hc : ∀ i j, IsClosed (A i j))
    (hh : ∀ x ∈ simplex (Fin (d + 1)), ∀ S : Finset (Fin N), S.card = N - d + 1 →
      ∃ i ∈ S, ∃ j, x ∈ A i j ∧ 0 < x j) :
    ∃ u : Fin (d + 2) → ℝ, u 0 = 0 ∧ u (Fin.last (d + 1)) = 1 ∧ Monotone u ∧
      ∀ j₀ : Fin (d + 1), ∃ π : {j // j ≠ j₀} ↪ Fin N, ∀ j,
        (fun i : Fin (d + 1) => u i.succ - u i.castSucc) ∈ A (π j) j := by
  have hA : IsWeakKKMCover d A :=
    ⟨hc, fun S hS => (isKKMCover_iff _).mpr ⟨fun j => isClosed_biUnion_finset fun i _ => hc i j,
      fun x hx => by
        obtain ⟨i, hi, j, hij, hp⟩ := hh x hx S hS
        exact ⟨j, mem_iUnion₂.mpr ⟨i, hi, hij⟩, hp⟩⟩⟩
  obtain ⟨x, hx, hm⟩ := weak_kkm_secretive hdN A hA
  obtain ⟨hz, hone, hmono, hlen⟩ := cakeCuts_spec hx
  refine ⟨cakeCuts x, hz, hone, hmono, ?_⟩
  rw [funext hlen]
  exact hm

/-! ### Rent division -/

/-- The cyclic shift of closed rental preferences is a weak KKM cover. -/
theorem isWeakKKMCover_finRotate
    (A : Fin n → Fin (d + 1) → Set (Fin (d + 1) → ℝ)) (hc : ∀ i j, IsClosed (A i j))
    (hwill : ∀ p ∈ simplex (Fin (d + 1)), ∀ S : Finset (Fin n), S.card = n - r + 1 →
      ∃ i ∈ S, ∃ j, p ∈ A i j)
    (hfree : ∀ i, ∀ p ∈ simplex (Fin (d + 1)), ∀ j, p j = 0 → ∀ k, p ∈ A i k → p k = 0) :
    IsWeakKKMCover r fun i j => A i (finRotate (d + 1) j) := by
  refine ⟨fun i j => hc i _, fun S hS => (isKKMCover_iff _).mpr
    ⟨fun j => isClosed_biUnion_finset fun i _ => hc i _, fun p hp => ?_⟩⟩
  by_cases hz : ∃ j, p j = 0
  · have hd : 0 < d := by
      obtain ⟨j, hj⟩ := hz
      obtain ⟨k, hk⟩ := exists_pos_coordinate hp
      by_contra h
      have hjk : j = k := by
        apply Fin.ext
        omega
      rw [← hjk, hj] at hk
      exact lt_irrefl 0 hk
    obtain ⟨k, hk, hzero⟩ := exists_pos_rotate_zero hd hp hz
    have hmem := free_mem_demand (fun p => {j | ∃ i ∈ S, p ∈ A i j})
      (fun p hp => by
        obtain ⟨i, hi, j, hj⟩ := hwill p hp S hS
        exact ⟨j, i, hi, hj⟩)
      (fun j => by
        have : {p | p ∈ simplex (Fin (d + 1)) ∧ j ∈ {j | ∃ i ∈ S, p ∈ A i j}} =
            simplex (Fin (d + 1)) ∩ ⋃ i ∈ S, A i j := by
          ext p
          simp
        rw [this]
        exact (closed_simplex _).inter (isClosed_biUnion_finset fun i _ => hc i j))
      (fun p hp j hj k ⟨i, _, hk⟩ => hfree i p hp j hj k hk) hp hzero
    obtain ⟨i, hi, h⟩ := hmem
    exact ⟨k, mem_iUnion₂.mpr ⟨i, hi, h⟩, hk⟩
  · obtain ⟨i, hi, j, hj⟩ := hwill p hp S hS
    refine ⟨(finRotate (d + 1)).symm j, mem_iUnion₂.mpr ⟨i, hi, by simpa using hj⟩,
      lt_of_le_of_ne (hp.1 _) fun h => hz ⟨_, h.symm⟩⟩

/-- **Rent division with absent tenants** (the rental form of Theorem 1.3 of arXiv:2110.03600).
There are `d + 1` rooms and `n` potential tenants; tenant `i` accepts the room `j` at the prices
`p ∈ A i j`, for closed sets `A i j`. For each price distribution any `n - r + 1` tenants include
one who accepts some room, and if some room is free, a tenant accepts only free rooms. Then there
are prices at which, for any at most `⌈(r - d - 1) / (d + 1)⌉` absent tenants, the rooms can be
rented to different present tenants who accept them. -/
theorem rent_division_after_deletions (hkr : d + 1 ≤ r) (hrn : r ≤ n)
    (A : Fin n → Fin (d + 1) → Set (Fin (d + 1) → ℝ)) (hc : ∀ i j, IsClosed (A i j))
    (hwill : ∀ p ∈ simplex (Fin (d + 1)), ∀ S : Finset (Fin n), S.card = n - r + 1 →
      ∃ i ∈ S, ∃ j, p ∈ A i j)
    (hfree : ∀ i, ∀ p ∈ simplex (Fin (d + 1)), ∀ j, p j = 0 → ∀ k, p ∈ A i k → p k = 0) :
    ∃ p ∈ simplex (Fin (d + 1)), ∀ C : Finset (Fin n),
      C.card ≤ ⌈((r : ℝ) - (d + 1 : ℕ)) / (d + 1 : ℕ)⌉₊ →
        ∃ π : Fin (d + 1) ↪ Fin n, ∀ j, π j ∉ C ∧ p ∈ A (π j) j := by
  obtain ⟨p, hp, h⟩ := weak_kkm_after_deletions hkr hrn _
    (isWeakKKMCover_finRotate A hc hwill hfree)
  refine ⟨p, hp, fun C hC => ?_⟩
  obtain ⟨π, hπ⟩ := h C hC
  exact ⟨(finRotate (d + 1)).symm.toEmbedding.trans π, fun j =>
    ⟨(hπ _).1, by simpa using (hπ ((finRotate (d + 1)).symm j)).2⟩⟩

/-- **Rent division for more tenants than rooms** (Theorem 1.5 of arXiv:2110.03600). There are
`d + 1` rooms and `n ≥ d + 1` potential tenants with closed preferences. For each price distribution
any `n - d` tenants include one who accepts some room, and if some room is free, a tenant accepts
only free rooms. Then there are prices and an assignment of all rooms to different tenants such that
each of these tenants accepts the assigned room. -/
theorem rent_division (hdn : d + 1 ≤ n)
    (A : Fin n → Fin (d + 1) → Set (Fin (d + 1) → ℝ)) (hc : ∀ i j, IsClosed (A i j))
    (hwill : ∀ p ∈ simplex (Fin (d + 1)), ∀ S : Finset (Fin n), S.card = n - (d + 1) + 1 →
      ∃ i ∈ S, ∃ j, p ∈ A i j)
    (hfree : ∀ i, ∀ p ∈ simplex (Fin (d + 1)), ∀ j, p j = 0 → ∀ k, p ∈ A i k → p k = 0) :
    ∃ p ∈ simplex (Fin (d + 1)), ∃ π : Fin (d + 1) ↪ Fin n, ∀ j, p ∈ A (π j) j := by
  obtain ⟨p, hp, h⟩ := rent_division_after_deletions le_rfl hdn A hc hwill hfree
  obtain ⟨π, hπ⟩ := h ∅ (by simp)
  exact ⟨p, hp, π, fun j => (hπ j).2⟩

/-- **Rent division with a secretive tenant** (the rental form of Theorem 1.2 of arXiv:2110.03600).
There are `d + 1` rooms and, besides the secretive tenant, `N ≥ d` potential tenants with closed
preferences; any `N - d + 1` of them include one who accepts some room, and if some room is free, a
tenant accepts only free rooms. Then there are prices at which, whichever room `j₀` the secretive
tenant takes, the other rooms can be rented to different tenants who accept them. -/
theorem rent_division_secretive {N : ℕ} (hdN : d ≤ N)
    (A : Fin N → Fin (d + 1) → Set (Fin (d + 1) → ℝ)) (hc : ∀ i j, IsClosed (A i j))
    (hwill : ∀ p ∈ simplex (Fin (d + 1)), ∀ S : Finset (Fin N), S.card = N - d + 1 →
      ∃ i ∈ S, ∃ j, p ∈ A i j)
    (hfree : ∀ i, ∀ p ∈ simplex (Fin (d + 1)), ∀ j, p j = 0 → ∀ k, p ∈ A i k → p k = 0) :
    ∃ p ∈ simplex (Fin (d + 1)), ∀ j₀ : Fin (d + 1),
      ∃ π : {j // j ≠ j₀} ↪ Fin N, ∀ j, p ∈ A (π j) j := by
  obtain ⟨p, hp, h⟩ := weak_kkm_secretive hdN _ (isWeakKKMCover_finRotate A hc hwill hfree)
  refine ⟨p, hp, fun j₀ => ?_⟩
  obtain ⟨π, hπ⟩ := h ((finRotate (d + 1)).symm j₀)
  refine ⟨⟨fun j => π ⟨(finRotate (d + 1)).symm j, fun h => j.2 (Equiv.injective _ h)⟩, ?_⟩, ?_⟩
  · intro j k hjk
    have := congrArg Subtype.val (π.injective hjk)
    exact Subtype.ext (Equiv.injective _ this)
  · intro j
    simpa using hπ ⟨(finRotate (d + 1)).symm j, fun h => j.2 (Equiv.injective _ h)⟩

end TopComb.FairDivision
