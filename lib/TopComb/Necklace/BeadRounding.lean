module

public import TopComb.Necklace.Beads
public import TopComb.Necklace.Alon
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Moving cuts off the beads

Moved from the paper package of arXiv:1701.04955 (its Lemma 2.3 and Theorem 2.1, Alon's necklace
theorem) for Theorem 3.2.2 of J. Matoušek, *Using the Borsuk–Ulam Theorem* (Universitext, 2003).

`exists_isSplitting_of_classIncr` (Lemma 2.3 of arXiv:1701.04955): a continuous splitting of the
beads (cuts anywhere in `[0, 1]`, beads as intervals `[m/N, (m+1)/N]`) gives a discrete
splitting with the same number of cuts and the same distribution order. In addition, every piece
that is empty in the continuous splitting stays empty.

The proof assigns each bead to one of the thieves that receive a positive part of it. Such an
assignment in which every thief receives `1/k` of the beads of each type exists by Hall's marriage
theorem: a set `S` of beads of type `i` meets the parts of at least `|S| / a_i` thieves, where
`a_i = #(beads of type i) / k` is each thief's share, since each of these thieves receives at
most `a_i` of type `i` in total. Each bead is then placed in a piece of its thief that meets it in
positive length; this piece index is monotone in the bead, and cutting the necklace accordingly
gives the discrete splitting.

`exists_isSplitting` (Alon's necklace theorem, Theorem 2.1 of arXiv:1701.04955): a necklace
with `q` types of beads and a multiple of `k` beads of each type has a `k`-splitting with
`(k - 1) q` cuts.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.Necklace

variable {N q k s : ℕ}

/-! ### The ramp function -/

theorem unitRamp_mono : Monotone unitRamp := fun _ _ h ↦
  max_le_max le_rfl (min_le_min le_rfl h)

theorem unitRamp_nonneg (y : ℝ) : 0 ≤ unitRamp y := le_max_left _ _

theorem unitRamp_le_one (y : ℝ) : unitRamp y ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem unitRamp_of_nonpos {y : ℝ} (hy : y ≤ 0) : unitRamp y = 0 :=
  max_eq_left ((min_le_right _ _).trans hy)

theorem unitRamp_of_one_le {y : ℝ} (hy : 1 ≤ y) : unitRamp y = 1 := by
  simp [unitRamp, min_eq_left hy]

theorem continuous_unitRamp : Continuous unitRamp :=
  continuous_const.max (continuous_const.min continuous_id)

theorem continuous_beadCDF (b : Fin N → Fin q) (i : Fin q) : Continuous (beadCDF b i) := by
  unfold beadCDF
  exact (continuous_finsetSum _ (fun m _ ↦ continuous_unitRamp.comp (by fun_prop))).div_const _

theorem beadCDF_zero (b : Fin N → Fin q) (i : Fin q) : beadCDF b i 0 = 0 := by
  simp only [beadCDF, mul_zero, zero_sub]
  rw [sum_eq_zero (fun m _ ↦ unitRamp_of_nonpos (by simp)), zero_div]

theorem beadCDF_one (b : Fin N → Fin q) (i : Fin q) : beadCDF b i 1 = beadCount b i / N := by
  simp only [beadCDF, mul_one]
  rw [sum_congr rfl (fun (m : Fin N) _ ↦ unitRamp_of_one_le (by
    have := m.isLt
    have : ((m : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast this
    linarith))]
  simp [beadCount]

/-- Class increments are linear. -/
theorem classIncr_sum_div {ι : Type*} (S : Finset ι) (G : ι → ℝ → ℝ) (D : ℝ)
    (t : Fin (s + 2) → ℝ) (T : Fin (s + 1) → Fin k) (j : Fin k) :
    classIncr (fun x ↦ (∑ m ∈ S, G m x) / D) t T j = (∑ m ∈ S, classIncr (G m) t T j) / D := by
  unfold classIncr
  simp only [← sub_div, ← sum_sub_distrib]
  rw [← Finset.sum_div, sum_comm]

/-! ### A lemma on monotone maps from beads to pieces -/

/-- For a monotone map `π` from beads to pieces, the beads mapped below `i` form the initial
segment of length `#{m | π m < i}`. -/
theorem lt_card_filter_iff {π : Fin N → Fin (s + 1)} (hπ : Monotone π) (m : Fin N) (i : ℕ) :
    (m : ℕ) < #{m' | (π m' : ℕ) < i} ↔ (π m : ℕ) < i := by
  constructor
  · intro h
    by_contra hge
    push Not at hge
    have hsub : (univ.filter fun m' : Fin N ↦ (π m' : ℕ) < i) ⊆ Iio m := by
      intro m' hm'
      simp only [mem_filter, mem_univ, true_and] at hm'
      simp only [mem_Iio]
      by_contra hle
      push Not at hle
      have := hπ hle
      rw [Fin.le_def] at this
      omega
    have := card_le_card hsub
    simp at this
    omega
  · intro h
    have hsub : Iic m ⊆ (univ.filter fun m' : Fin N ↦ (π m' : ℕ) < i) := by
      intro m' hm'
      simp only [mem_Iic] at hm'
      simp only [mem_filter, mem_univ, true_and]
      have := hπ hm'
      rw [Fin.le_def] at this
      omega
    have := card_le_card hsub
    simp at this
    omega

/-! ### Rounding a continuous splitting -/

/-- Lemma 2.3 of arXiv:1701.04955. Let `b` be a necklace whose number of beads of each type is
divisible by `k`, and let `μ_i` be the measures of the beads of type `i`, bead `m` occupying
`[m/N, (m+1)/N]` (cumulative functions `beadCDF b i`). If a cut sequence `t` of `[0, 1]` and a
distribution `T` of its pieces to `k` thieves give every thief the same `μ_i`-measure for every
`i`, then the necklace has a `k`-splitting with the same number of cuts and the same distribution
order `T`. Moreover, every piece that is empty for `t` is empty in this splitting. -/
theorem exists_isSplitting_of_classIncr (hk : 1 ≤ k) (b : Fin N → Fin q)
    (hb : ∀ i, k ∣ beadCount b i) (t : Fin (s + 2) → ℝ) (ht : IsCutSeq t) (T : Fin (s + 1) → Fin k)
    (hT : ∀ i j j', classIncr (beadCDF b i) t T j = classIncr (beadCDF b i) t T j') :
    ∃ c : Fin (s + 2) → ℕ, IsSplitting b c T ∧ ∀ p, PieceNonempty c p → PieceNonempty t p := by
  classical
  -- `g m` is the cumulative function of bead `m` alone, scaled to total mass one, and `f j m` is
  -- the part of bead `m` that thief `j` receives.
  set g : Fin N → ℝ → ℝ := fun m x ↦ unitRamp (N * x - m) with hg
  set f : Fin k → Fin N → ℝ := fun j m ↦ classIncr (g m) t T j with hf
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hterm_nonneg : ∀ m (p : Fin (s + 1)), 0 ≤ g m (t p.succ) - g m (t p.castSucc) := by
    intro m p
    have := ht.1 (Fin.castSucc_le_succ p)
    simp only [hg, sub_nonneg]
    exact unitRamp_mono (by nlinarith)
  have hf_nonneg : ∀ j m, 0 ≤ f j m := fun j m ↦ sum_nonneg (fun p _ ↦ hterm_nonneg m p)
  have hf_sum : ∀ m, ∑ j, f j m = 1 := by
    intro m
    rw [hf]
    simp only
    rw [sum_classIncr _ t ht T]
    simp only [hg, mul_one, mul_zero, zero_sub]
    rw [unitRamp_of_nonpos (y := -((m : ℕ) : ℝ)) (by simp), unitRamp_of_one_le (y := (N : ℝ) - m)]
    · ring
    · have : ((m : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast m.isLt
      linarith
  -- each thief receives `a i = beadCount b i / k` beads of type `i`, in measure
  set a : Fin q → ℕ := fun i ↦ beadCount b i / k with ha
  have hka : ∀ i, k * a i = beadCount b i := fun i ↦ Nat.mul_div_cancel' (hb i)
  have hf_type : ∀ i j, ∑ m with b m = i, f j m = a i := by
    intro i j
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      have : beadCount b i = 0 := by simp [beadCount]
      simp [ha, this]
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have h1 := classIncr_eq_div hk (beadCDF b i) t ht T (hT i) j
    have h2 : classIncr (beadCDF b i) t T j = (∑ m with b m = i, f j m) / N :=
      classIncr_sum_div _ g N t T j
    rw [h2, beadCDF_one, beadCDF_zero, sub_zero] at h1
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have : ((a i : ℕ) : ℝ) * k = beadCount b i := by
      rw [← hka i]; push_cast; ring
    field_simp at h1
    rw [← this] at h1
    nlinarith
  -- Hall's theorem, type by type
  have hall : ∀ i, ∃ φ : {m : Fin N // b m = i} → Fin k × ℕ, Function.Injective φ ∧
      ∀ m, φ m ∈ (univ.filter fun j ↦ 0 < f j m.1) ×ˢ range (a i) := by
    intro i
    apply (Finset.all_card_le_biUnion_card_iff_existsInjective' _).mp
    intro S
    set NS : Finset (Fin k) := univ.filter fun j ↦ ∃ m ∈ S, 0 < f j m.1 with hNS
    have hsub : NS ×ˢ range (a i) ⊆
        S.biUnion (fun m ↦ (univ.filter fun j ↦ 0 < f j m.1) ×ˢ range (a i)) := by
      intro x hx
      simp only [mem_product, hNS, mem_filter, mem_univ, true_and] at hx
      obtain ⟨⟨m, hmS, hpos⟩, hr⟩ := hx
      simp only [mem_biUnion, mem_product, mem_filter, mem_univ, true_and]
      exact ⟨m, hmS, hpos, hr⟩
    refine le_trans ?_ (card_le_card hsub)
    rw [card_product, card_range]
    -- the real inequality `#S ≤ #NS * a i`
    have hreal : (#S : ℝ) ≤ (#NS : ℝ) * (a i : ℝ) := by
      have e1 : (#S : ℝ) = ∑ m ∈ S, ∑ j ∈ NS, f j m.1 := by
        rw [card_eq_sum_ones, Nat.cast_sum]
        refine sum_congr rfl (fun m hm ↦ ?_)
        rw [Nat.cast_one, ← hf_sum m.1]
        symm
        apply sum_subset (subset_univ _)
        intro j _ hj
        simp only [hNS, mem_filter, mem_univ, true_and, not_exists, not_and] at hj
        exact le_antisymm (not_lt.mp (hj m hm)) (hf_nonneg j m.1)
      rw [e1, sum_comm]
      have e2 : (#NS : ℝ) * (a i : ℝ) = ∑ j ∈ NS, ∑ m with b m = i, f j m := by
        rw [sum_congr rfl (fun j _ ↦ hf_type i j)]
        simp
      rw [e2]
      refine sum_le_sum (fun j _ ↦ ?_)
      rw [show (∑ x ∈ S, f j x.1) = ∑ x ∈ S.map (Function.Embedding.subtype _), f j x by
        rw [sum_map]; rfl]
      apply sum_le_sum_of_subset_of_nonneg
      · intro m hm
        simp only [mem_map, Function.Embedding.coe_subtype] at hm
        obtain ⟨m', _, rfl⟩ := hm
        simpa using m'.2
      · intro m _ _
        exact hf_nonneg j m
    exact_mod_cast hreal
  choose φ hφinj hφmem using hall
  have hφc : ∀ (i i' : Fin q) (h : i = i') (x : Fin N) (hx : b x = i),
      φ i ⟨x, hx⟩ = φ i' ⟨x, hx.trans h⟩ := by
    intro i i' h
    subst h
    intro x hx
    rfl
  -- the thief of each bead
  set θ : Fin N → Fin k := fun m ↦ (φ (b m) ⟨m, rfl⟩).1 with hθ
  have hθpos : ∀ m, 0 < f (θ m) m := by
    intro m
    have := hφmem (b m) ⟨m, rfl⟩
    simp only [mem_product, mem_filter, mem_univ, true_and] at this
    exact this.1
  have hθcount : ∀ i j, #{m | b m = i ∧ θ m = j} = a i := by
    intro i
    have hle : ∀ j, #{m | b m = i ∧ θ m = j} ≤ a i := by
      intro j
      have hinj : Set.InjOn (fun m : Fin N ↦ (φ (b m) ⟨m, rfl⟩).2)
          ↑(univ.filter fun m ↦ b m = i ∧ θ m = j) := by
        intro m hm m' hm' heq
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hm hm'
        obtain ⟨hbm, hθm⟩ := hm
        obtain ⟨hbm', hθm'⟩ := hm'
        subst hbm
        have h1 : φ (b m) ⟨m, rfl⟩ = φ (b m) ⟨m', hbm'⟩ := by
          have e1 : φ (b m) ⟨m', hbm'⟩ = φ (b m') ⟨m', rfl⟩ :=
            hφc (b m) (b m') hbm'.symm m' hbm'
          apply Prod.ext
          · rw [e1]
            exact hθm.trans hθm'.symm
          · rw [e1]
            exact heq
        have := hφinj (b m) h1
        simpa using congrArg Subtype.val this
      have hmaps : Set.MapsTo (fun m : Fin N ↦ (φ (b m) ⟨m, rfl⟩).2)
          ↑(univ.filter fun m ↦ b m = i ∧ θ m = j) ↑(range (a i)) := by
        intro m hm
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hm
        obtain ⟨hbm, _⟩ := hm
        have := hφmem (b m) ⟨m, rfl⟩
        simp only [mem_product, mem_range] at this
        simp only [mem_coe, mem_range]
        exact lt_of_lt_of_eq this.2 (congrArg a hbm)
      have := card_le_card_of_injOn _ hmaps hinj
      simpa using this
    have hsum : ∑ j, #{m | b m = i ∧ θ m = j} = k * a i := by
      rw [hka i, beadCount, card_eq_sum_card_fiberwise (f := θ) (t := univ)
        (fun _ _ ↦ mem_univ _)]
      refine sum_congr rfl (fun j _ ↦ ?_)
      rw [filter_filter]
    intro j
    by_contra hne
    have hlt : #{m | b m = i ∧ θ m = j} < a i := lt_of_le_of_ne (hle j) hne
    have : ∑ j', #{m | b m = i ∧ θ m = j'} < ∑ _j' : Fin k, a i :=
      sum_lt_sum (fun j' _ ↦ hle j') ⟨j, mem_univ _, hlt⟩
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega
  -- a piece of the thief of each bead that meets the bead in positive length
  have hpiece : ∀ m, ∃ p, T p = θ m ∧ 0 < g m (t p.succ) - g m (t p.castSucc) := by
    intro m
    by_contra hno
    push Not at hno
    have : f (θ m) m ≤ 0 := sum_nonpos (fun p hp ↦ hno p (mem_filter.mp hp).2)
    exact absurd (hθpos m) (not_lt.mpr this)
  choose π hπT hπpos using hpiece
  -- positive overlap of a piece and a bead
  have hover : ∀ m (p : Fin (s + 1)), 0 < g m (t p.succ) - g m (t p.castSucc) →
      (N * t p.castSucc < m + 1 ∧ (m : ℝ) < N * t p.succ) ∧ t p.castSucc < t p.succ := by
    intro m p hpos
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_contra hle
      push Not at hle
      have h1 : g m (t p.castSucc) = 1 := unitRamp_of_one_le (by linarith)
      have h2 := unitRamp_le_one (N * t p.succ - m)
      simp only [hg] at hpos h1
      linarith
    · by_contra hle
      push Not at hle
      have h1 : g m (t p.succ) = 0 := unitRamp_of_nonpos (by linarith)
      have h2 := unitRamp_nonneg (N * t p.castSucc - m)
      simp only [hg] at hpos h1
      linarith
    · rcases (ht.1 (Fin.castSucc_le_succ p)).lt_or_eq with hlt | heq
      · exact hlt
      · rw [heq, sub_self] at hpos
        exact absurd hpos (lt_irrefl _)
  have hπmono : Monotone π := by
    intro m m' hmm'
    rcases eq_or_lt_of_le hmm' with heq | hmm'
    · rw [heq]
    by_contra hlt
    push Not at hlt
    have hle : (π m').succ ≤ (π m).castSucc := by
      rw [Fin.le_def]; simp; omega
    have h1 := (hover m (π m) (hπpos m)).1.1
    have h2 := (hover m' (π m') (hπpos m')).1.2
    have h3 : N * t (π m').succ ≤ N * t (π m).castSucc :=
      mul_le_mul_of_nonneg_left (ht.1 hle) hN0
    have h4 : ((m : ℕ) : ℝ) + 1 ≤ ((m' : ℕ) : ℝ) := by exact_mod_cast hmm'
    linarith
  -- the discrete cuts
  set c : Fin (s + 2) → ℕ := fun i ↦ #{m | ((π m : ℕ)) < (i : ℕ)} with hc
  have hcmono : Monotone c := by
    intro i i' hii'
    apply card_le_card
    intro m
    simp only [mem_filter, mem_univ, true_and]
    rw [Fin.le_def] at hii'
    omega
  have hcut : IsBeadCutSeq N c := by
    refine ⟨hcmono, ?_, ?_⟩
    · simp [hc]
    · simp only [hc, Fin.val_last]
      rw [filter_true_of_mem (fun m _ ↦ by have := (π m).isLt; omega)]
      simp
  have hin : ∀ (p : Fin (s + 1)) (m : Fin N), InPiece c p m ↔ π m = p := by
    intro p m
    unfold InPiece
    rw [← not_lt, lt_card_filter_iff hπmono, lt_card_filter_iff hπmono]
    simp only [Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
    omega
  refine ⟨c, ⟨hcut, ?_⟩, ?_⟩
  · intro i j j'
    have hshare : ∀ j, beadShare b c T j i = a i := by
      intro j
      rw [← hθcount i j]
      unfold beadShare
      refine congrArg Finset.card ?_
      ext m
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hbm, p, hp, hm⟩
        rw [hin] at hm
        subst hm
        exact ⟨hbm, (hπT m).symm.trans hp⟩
      · rintro ⟨hbm, hθm⟩
        exact ⟨hbm, π m, (hπT m).trans hθm, (hin _ _).mpr rfl⟩
    rw [hshare, hshare]
  · intro p hp
    have hlt : c p.castSucc < N := hp.trans_le (by rw [← hcut.2.2]; exact hcmono (Fin.le_last _))
    have hm : InPiece c p (⟨c p.castSucc, hlt⟩ : Fin N) := ⟨le_rfl, hp⟩
    rw [hin] at hm
    have := (hover _ _ (hπpos ⟨c p.castSucc, hlt⟩)).2
    rw [hm] at this
    exact this

/-- **Alon's necklace theorem** (Theorem 2.1 of arXiv:1701.04955; for `k = 2`, Theorem 3.2.2 of
J. Matoušek, *Using the Borsuk–Ulam Theorem*): a necklace with `q` types of beads whose number of
beads of each type is divisible by `k ≥ 1` has a `k`-splitting with `(k - 1) q` cuts (repeated
cuts allowed, so of size at most `(k - 1) q`). -/
theorem exists_isSplitting (hk : 1 ≤ k) (b : Fin N → Fin q) (hb : ∀ i, k ∣ beadCount b i) :
    ∃ c : Fin ((k - 1) * q + 2) → ℕ, ∃ T : Fin ((k - 1) * q + 1) → Fin k, IsSplitting b c T := by
  obtain ⟨t, ht, T, hT⟩ :=
    splits hk q (fun i ↦ beadCDF b i) (fun i ↦ (continuous_beadCDF b i).continuousOn)
  obtain ⟨c, hc, _⟩ := exists_isSplitting_of_classIncr hk b hb t ht T hT
  exact ⟨c, T, hc⟩

end TopComb.Necklace
