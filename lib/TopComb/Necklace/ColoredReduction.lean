module

public import TopComb.Necklace.Clamp
public import TopComb.Necklace.ColoredSplitting

/-!
# Reduction of colored necklace splitting to its special case

Lemma 4.4 of arXiv:1806.02484: colored necklace splitting for color classes of size at most
`r − 1` follows from the case of `m + 1` color classes, the last one a singleton and the others of
size `r − 1`. The functions are compressed to `[0, 1/2]`, the color classes are padded, and ramp
functions on disjoint subintervals of `[1/2, 1]` take up the additional cuts.
-/

@[expose] public section

noncomputable section
open Set Finset

namespace TopComb.Necklace

/-- A function that is constant up to `a` and from `b` on, with nonzero increment in each of `r`
classes, forces at least `r − 1` cuts in `(a, b)`. -/
theorem le_card_cuts_add_one {n r : ℕ} {g : ℝ → ℝ} {a b : ℝ}
    (hlo : ∀ x, x ≤ a → g x = g a) (hhi : ∀ x, b ≤ x → g x = g b)
    {t : Fin (n + 2) → ℝ} (ht : Monotone t) (T : Fin (n + 1) → Fin r)
    (hT : ∀ i, classIncr g t T i ≠ 0) :
    r ≤ (univ.filter fun j ↦ t j ∈ Ioo a b).card + 1 := by
  classical
  set A := univ.filter fun j : Fin (n + 1) ↦ g (t j.succ) ≠ g (t j.castSucc) with hA
  have hact (j : Fin (n + 1)) (hj : j ∈ A) : a < t j.succ ∧ t j.castSucc < b := by
    simp only [A, mem_filter, Finset.mem_univ, true_and] at hj
    have hle := ht (Fin.castSucc_le_succ j)
    constructor
    · by_contra h
      push Not at h
      exact hj (by rw [hlo _ h, hlo _ (hle.trans h)])
    · by_contra h
      push Not at h
      exact hj (by rw [hhi _ (h.trans hle), hhi _ h])
  have h1 : r ≤ A.card := by
    have h := Finset.card_le_card_of_surjOn T (s := A) (t := univ) (by
      intro i _
      obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hT i)
      simp only [mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨j, ?_, hj⟩
      simp only [A, coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      intro h
      exact hne (by rw [h, sub_self]))
    simpa using h
  have h2 : (A.filter fun j ↦ t j.succ < b).card ≤
      (univ.filter fun j ↦ t j ∈ Ioo a b).card := by
    apply Finset.card_le_card_of_injOn Fin.succ
    · intro j hj
      simp only [coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hj ⊢
      exact ⟨(hact j hj.1).1, hj.2⟩
    · intro j _ j' _ h
      exact Fin.succ_injective _ h
  have h3 : (A.filter fun j ↦ ¬ t j.succ < b).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro j hj j' hj'
    simp only [mem_filter] at hj hj'
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := ht (Fin.succ_le_castSucc_iff.mpr h)
      linarith [(hact j' hj'.1).2, not_lt.mp hj.2]
    · have := ht (Fin.succ_le_castSucc_iff.mpr h)
      linarith [(hact j hj.1).2, not_lt.mp hj'.2]
  have := Finset.card_filter_add_card_filter_not (s := A) (fun j ↦ t j.succ < b)
  omega

/-- Compressing a function to `[0, 1/2]` and keeping the first `n + 1` intervals of a cut
sequence whose `(n + 1)`st cut lies in `[1/2, 1]` preserves the class increments. -/
theorem classIncr_compress {n N r : ℕ} (hnN : n ≤ N) (φ : ℝ → ℝ) {t : Fin (N + 2) → ℝ}
    (ht : Monotone t) (hhalf : 1 / 2 ≤ t ⟨n + 1, by omega⟩) (T : Fin (N + 1) → Fin r)
    (i : Fin r) :
    classIncr (fun x ↦ φ (min (2 * x) 1)) t T i =
      classIncr φ (fun j : Fin (n + 2) ↦ min (2 * t (Fin.castLE (by omega) j)) 1)
        (fun j ↦ T (Fin.castLE (by omega) j)) i := by
  classical
  have hone (j : Fin (N + 2)) (hj : n + 1 ≤ (j : ℕ)) : min (2 * t j) 1 = 1 := by
    have : t ⟨n + 1, by omega⟩ ≤ t j := ht (Fin.le_def.mpr hj)
    exact min_eq_right (by linarith)
  simp only [classIncr, Finset.sum_filter]
  let F : Fin (N + 1) → ℝ := fun j ↦
    if T j = i then φ (min (2 * t j.succ) 1) - φ (min (2 * t j.castSucc) 1) else 0
  change ∑ j, F j = _
  have hG : ∀ j : Fin (n + 1), F (Fin.castLEEmb (by omega) j) =
      (if T (Fin.castLE (by omega) j) = i then
        φ (min (2 * t (Fin.castLE (by omega) j.succ)) 1) -
          φ (min (2 * t (Fin.castLE (by omega) j.castSucc)) 1) else 0) := fun j ↦ rfl
  simp_rw [← hG]
  rw [← Finset.sum_map univ (Fin.castLEEmb (by omega : n + 1 ≤ N + 1)) F]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  have hj' : n + 1 ≤ (j : ℕ) := by
    by_contra hlt
    push Not at hlt
    exact hj (Finset.mem_map.mpr ⟨⟨j, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  simp only [F, hone j.succ (by simp only [Fin.val_succ]; omega),
    hone j.castSucc (by simp only [Fin.val_castSucc]; omega), sub_self, ite_self]

/-- Lemma 4.4 of arXiv:1806.02484: colored necklace splitting for its special case of `m + 1`
color classes, the last one a singleton and the others of size `r − 1`, implies colored necklace
splitting for all color classes of size at most `r − 1`. -/
theorem coloredSplits_of_std {r : ℕ} (hr : 2 ≤ r) (hstd : StdColoredSplits r) :
    ColoredSplits r := by
  classical
  intro m f hf ℓ C hC
  -- There are more than `m` color classes.
  have hℓ : m + 1 ≤ ℓ := by
    have hsum : ∑ a, (univ.filter fun v ↦ C v = a).card = (r - 1) * m + 1 := by
      rw [← Finset.card_eq_sum_card_fiberwise (fun v _ ↦ Finset.mem_univ (C v))]
      simp
    have hle : ∑ a : Fin ℓ, (univ.filter fun v ↦ C v = a).card ≤ ∑ _a : Fin ℓ, (r - 1) :=
      Finset.sum_le_sum (fun a _ ↦ hC a)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    by_contra h
    have := Nat.mul_le_mul_right (r - 1) (show ℓ ≤ m by omega)
    have := Nat.mul_comm m (r - 1)
    omega
  obtain ⟨K, rfl⟩ : ∃ K, ℓ = m + K := ⟨ℓ - m, by omega⟩
  have hK : 1 ≤ K := by omega
  have hnN : (r - 1) * (m + K) = (r - 1) * m + (r - 1) * K := Nat.mul_add _ _ _
  have hKr : 1 ≤ (r - 1) * K := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  -- The compressed functions and the ramps.
  let a : Fin K → ℝ := fun i ↦ 1 / 2 + i / (2 * K)
  let ramp : Fin K → ℝ → ℝ := fun i x ↦ clamp 0 1 (2 * K * (x - a i))
  let h : Fin (m + K) → ℝ → ℝ := Fin.append (fun k x ↦ f k (min (2 * x) 1)) ramp
  have hh : ∀ k, ContinuousOn (h k) (Icc 0 1) := by
    intro k
    refine Fin.addCases (fun k ↦ ?_) (fun i ↦ ?_) k
    · simp only [h, Fin.append_left]
      refine (hf k).comp (by fun_prop) (fun x hx ↦ ⟨?_, min_le_right _ _⟩)
      exact le_min (by linarith [hx.1]) zero_le_one
    · simp only [h, Fin.append_right]
      exact ((continuous_clamp 0 1).comp (by fun_prop)).continuousOn
  -- The padded coloring.
  obtain ⟨C', hC'old, hC'card⟩ := exists_extension_card_fiber
    (V := Fin ((r - 1) * (m + K) + 1)) (fun v ↦ (v : ℕ) < (r - 1) * m + 1)
    (fun v ↦ (C ⟨v.1, v.2⟩).castSucc) (Fin.lastCases 1 (fun _ ↦ r - 1)) (by
      intro b
      refine Fin.lastCases ?_ (fun b ↦ ?_) b
      · simp [Fin.castSucc_ne_last]
      · simp only [Fin.lastCases_castSucc, Fin.castSucc_inj]
        refine le_trans ?_ (hC b)
        apply Finset.card_le_card_of_injOn (fun v ↦ (⟨v.1, v.2⟩ : Fin ((r - 1) * m + 1)))
        · intro v hv
          simpa using hv
        · intro v _ w _ hvw
          have := congrArg Fin.val hvw
          simp only at this
          exact Subtype.ext (Fin.ext this))
    (by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [Nat.mul_comm])
  obtain ⟨t, ht, T, hTinj, hTeq⟩ := hstd (m + K) h hh C'
    (fun b hb ↦ by
      obtain ⟨b, rfl⟩ := Fin.exists_castSucc_eq.mpr hb
      rw [hC'card, Fin.lastCases_castSucc])
    (by rw [hC'card, Fin.lastCases_last])
  -- The ramps force the `(n + 1)`st cut past `1/2`.
  have hmid : 1 / 2 < t ⟨(r - 1) * m + 1, by omega⟩ := by
    by_contra hle
    push Not at hle
    let S : Fin K → Finset (Fin ((r - 1) * (m + K) + 2)) := fun i ↦
      univ.filter fun j ↦ t j ∈ Ioo (a i) (a i + 1 / (2 * K))
    have hramp (i : Fin K) (x : ℝ) : 2 * K * (x - a i) = 2 * K * x - K - i := by
      simp only [a]
      field_simp
      ring
    have hS (i : Fin K) : r - 1 ≤ (S i).card := by
      have hlo : ∀ x, x ≤ a i → ramp i x = ramp i (a i) := by
        intro x hx
        simp only [ramp, sub_self, mul_zero]
        rw [clamp_of_le (by nlinarith), clamp_of_le le_rfl]
      have hhi : ∀ x, a i + 1 / (2 * K) ≤ x → ramp i x = ramp i (a i + 1 / (2 * K)) := by
        intro x hx
        have h1 : 2 * K * (a i + 1 / (2 * K) - a i) = 1 := by
          rw [add_sub_cancel_left]
          field_simp
        simp only [ramp]
        rw [h1, clamp_of_ge zero_le_one le_rfl, clamp_of_ge zero_le_one]
        nlinarith
      have hne : ∀ c, classIncr (ramp i) t T c ≠ 0 := by
        intro c
        have heq : ∀ c c', classIncr (ramp i) t T c = classIncr (ramp i) t T c' := by
          intro c c'
          simpa [h, Fin.append_right] using hTeq (Fin.natAdd m i) c c'
        rw [classIncr_eq_div (by omega) _ t ht T heq c]
        have h0 : ramp i 0 = 0 := by
          simp only [ramp]
          rw [clamp_of_le]
          rw [hramp]
          linarith
        have h1 : ramp i 1 = 1 := by
          simp only [ramp]
          rw [clamp_of_ge zero_le_one]
          rw [hramp]
          have : ((i : ℕ) : ℝ) + 1 ≤ K := by exact_mod_cast i.isLt
          linarith
        rw [h0, h1]
        have : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
        positivity
      have := le_card_cuts_add_one hlo hhi ht.1 T hne
      change r - 1 ≤ (univ.filter fun j ↦ t j ∈ Ioo (a i) (a i + 1 / (2 * K))).card
      omega
    have hdisj : ∀ i ∈ (univ : Finset (Fin K)), ∀ i' ∈ (univ : Finset (Fin K)), i ≠ i' →
        Disjoint (S i) (S i') := by
      have key : ∀ i i' : Fin K, i < i' → a i + 1 / (2 * K) ≤ a i' := by
        intro i i' hii
        have : ((i : ℕ) : ℝ) + 1 ≤ (i' : ℕ) := by exact_mod_cast hii
        simp only [a]
        rw [add_assoc, ← add_div, add_le_add_iff_left]
        exact div_le_div_of_nonneg_right this (by positivity)
      intro i _ i' _ hii
      refine Finset.disjoint_left.mpr fun j hj hj' ↦ ?_
      simp only [S, mem_filter, Finset.mem_univ, true_and, Set.mem_Ioo] at hj hj'
      rcases lt_or_gt_of_ne hii with h | h
      · linarith [key i i' h]
      · linarith [key i' i h]
    have hsub : (univ : Finset (Fin K)).biUnion S ⊆
        Finset.Ioo (⟨(r - 1) * m + 1, by omega⟩ : Fin ((r - 1) * (m + K) + 2))
          (Fin.last _) := by
      intro j hj
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S, mem_filter, Set.mem_Ioo] at hj
      obtain ⟨i, hi1, hi2⟩ := hj
      have ha : 1 / 2 ≤ a i := by
        simp only [a]
        have : (0 : ℝ) ≤ (i : ℕ) / (2 * K) := by positivity
        linarith
      have hb : a i + 1 / (2 * K) ≤ 1 := by
        have : ((i : ℕ) : ℝ) + 1 ≤ K := by exact_mod_cast i.isLt
        simp only [a]
        rw [add_assoc, ← add_div]
        have : ((i : ℕ) + 1 : ℝ) / (2 * K) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        linarith
      rw [Finset.mem_Ioo]
      constructor
      · by_contra hj
        push Not at hj
        have := ht.1 hj
        linarith
      · by_contra hj
        push Not at hj
        have := ht.1 hj
        rw [ht.2.2] at this
        linarith
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj, Fin.card_Ioo] at hcard
    have hsum : ∑ _i : Fin K, (r - 1) ≤ ∑ i, (S i).card := Finset.sum_le_sum (fun i _ ↦ hS i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    simp only [Fin.val_last] at hcard
    rw [Nat.mul_comm] at hsum
    omega
  -- Reading back the first `n + 1` intervals.
  have hnN' : (r - 1) * m ≤ (r - 1) * (m + K) := by omega
  refine ⟨fun j ↦ min (2 * t (Fin.castLE (by omega) j)) 1, ⟨?_, ?_, ?_⟩,
    fun j ↦ T (Fin.castLE (by omega) j), ?_, ?_⟩
  · intro j j' hjj
    exact min_le_min_right _ (by linarith [ht.1 ((Fin.castLE_le_castLE_iff (by omega)).mpr hjj)])
  · simp only
    have : Fin.castLE (by omega) (0 : Fin ((r - 1) * m + 2)) =
        (0 : Fin ((r - 1) * (m + K) + 2)) := Fin.ext rfl
    rw [this, ht.2.1]
    simp
  · have : Fin.castLE (by omega) (Fin.last ((r - 1) * m + 1)) =
        (⟨(r - 1) * m + 1, by omega⟩ : Fin ((r - 1) * (m + K) + 2)) := Fin.ext rfl
    simp only [this]
    exact min_eq_right (by linarith)
  · intro v w hvw hT
    have hv := hC'old (Fin.castLE (by omega) v) (show (v : ℕ) < (r - 1) * m + 1 from v.isLt)
    have hw := hC'old (Fin.castLE (by omega) w) (show (w : ℕ) < (r - 1) * m + 1 from w.isLt)
    have hc : C' (Fin.castLE (by omega) v) = C' (Fin.castLE (by omega) w) := by
      rw [hv, hw]
      simpa using hvw
    exact Fin.castLE_injective _ (hTinj _ _ hc hT)
  · intro k i i'
    have hk := hTeq (Fin.castAdd K k) i i'
    simp only [h, Fin.append_left] at hk
    rwa [classIncr_compress hnN' (f k) ht.1 hmid.le, classIncr_compress hnN' (f k) ht.1 hmid.le]
      at hk

end TopComb.Necklace
