module

public import TopComb.Tverberg.ManyPartitions

/-!
# Tverberg labelings that separate given pairs of vertices

Let `p` be an odd prime, let `f` be a continuous map from the simplex with the vertices `0, …, 2 M`
to `ℝ^d` and let `(d + 1) (p - 1) ≤ 2 M`. A labeling `s` of the vertices by `ℤ/p` is *good*
(`ManyTverberg.IsGood`) if the images of the `p` faces spanned by the vertices with equal label have
a common point. The labeling *separates pairs* (`SeparatesPairs`) if the vertices `2 m` and
`2 m + 1` have different labels for every `m < M`.

* `exists_good_inL_of_le`: for all two-element sets `c m` of offsets there is a good labeling whose
  offsets `s (2 m)⁻¹ s (2 m + 1)` are in `c m`. The case `(d + 1) (p - 1) = 2 M` is
  `ManyTverberg.exists_good_inL`. In general it is applied to the face with the first
  `(d + 1) (p - 1) + 1` vertices, and the other vertices get arbitrary labels with the offsets
  allowed.
* `le_card_good_separatesPairs`: the number `a` of good labelings that separate pairs satisfies
  `p C(p - 1, 2) ^ M ≤ a (p - 2) ^ M`.

There are `C(p - 1, 2) ^ M` choices of two-element sets of offsets different from the unit element,
and each choice gives `p` good labelings, a labeling and its translates. A labeling is counted for
at most `(p - 2) ^ M` choices. This is the count in the proof of Theorem 2.2 of P. Soberón,
S. Zerbib, *Improved Tverberg theorems for certain families of polytopes*, arXiv:2404.11533.
-/

@[expose] public section

noncomputable section

open Finset TopComb.ManyTverberg

namespace TopComb.PolytopeTverberg

variable {p M d : ℕ}

/-- The vertices `2 m` and `2 m + 1` have different labels for every `m < M`. -/
def SeparatesPairs (s : Fin (2 * M + 1) → Cp p) : Prop :=
  ∀ m : Fin M, s ⟨2 * m, by omega⟩ ≠ s ⟨2 * m + 1, by omega⟩

theorem separatesPairs_iff_offset [Fact p.Prime] {s : Fin (2 * M + 1) → Cp p} :
    SeparatesPairs s ↔ ∀ m, offset s m ≠ 1 :=
  forall_congr' fun _ => not_congr inv_mul_eq_one.symm

/-! ### Extension to more vertices -/

/-- The extension of coordinates on the first `2 K + 1` vertices by zero. -/
def extendCoords (K M : ℕ) (x : Fin (2 * K + 1) → ℝ) (v : Fin (2 * M + 1)) : ℝ :=
  if h : (v : ℕ) < 2 * K + 1 then x ⟨v, h⟩ else 0

theorem continuous_extendCoords (K M : ℕ) : Continuous (extendCoords K M) := by
  refine continuous_pi fun v => ?_
  unfold extendCoords
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

theorem extendCoords_mem {K M : ℕ} (hK : K ≤ M) {x : Fin (2 * K + 1) → ℝ}
    (hx : x ∈ Simplex (2 * K)) : extendCoords K M x ∈ Simplex (2 * M) := by
  refine ⟨fun v => ?_, ?_⟩
  · unfold extendCoords
    split_ifs
    · exact hx.1 _
    · exact le_rfl
  · rw [← hx.2]
    symm
    refine sum_of_injOn (Fin.castLE (by omega)) (Fin.castLE_injective _).injOn (by simp) ?_ ?_
    · intro v _ hv
      unfold extendCoords
      rw [dite_eq_right]
      exact fun h => hv ⟨⟨v, h⟩, by simp, rfl⟩
    · intro v _
      have h : (v : ℕ) < 2 * K + 1 := v.isLt
      simp only [extendCoords, Fin.val_castLE, h, ↓reduceDIte, Fin.eta]

/-- **Good labelings with given offsets.** For all two-element sets `c m` of offsets there is a good
labeling `s` with `s (2 m)⁻¹ s (2 m + 1) ∈ c m` for all `m < M`, if `(d + 1) (p - 1) ≤ 2 M`. -/
theorem exists_good_inL_of_le [Fact p.Prime] (hp : p ≠ 2) (hN : (d + 1) * (p - 1) ≤ 2 * M)
    (c : Fin M → Finset (Cp p)) (hc : ∀ m, (c m).card = 2)
    (f : (Fin (2 * M + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex (2 * M))) :
    ∃ s, IsGood f s ∧ InL c s := by
  classical
  obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two hp
  obtain ⟨K, hK⟩ : ∃ K, (d + 1) * (p - 1) = 2 * K := ⟨(d + 1) * k, by
    rw [hk, Nat.add_sub_cancel]; ring⟩
  have hKM : K ≤ M := by omega
  obtain ⟨s₀, ⟨y, hy⟩, hs₀⟩ := exists_good_inL hK (fun m => c (Fin.castLE hKM m)) (fun m => hc _)
    (fun x => f (extendCoords K M x))
    (hf.comp (continuous_extendCoords K M).continuousOn fun x hx => extendCoords_mem hKM hx)
  have ha (m : Fin M) : ∃ a, a ∈ c m := card_pos.mp (by rw [hc m]; omega)
  choose a ha using ha
  -- The label of an even vertex, and the labels of all vertices.
  let g : ℕ → Cp p := fun i => if h : i < 2 * K + 1 then s₀ ⟨i, h⟩ else 1
  let s : Fin (2 * M + 1) → Cp p := fun v =>
    if h : (v : ℕ) < 2 * K + 1 then s₀ ⟨v, h⟩
    else if h' : (v : ℕ) % 2 = 1 then g (2 * (v / 2)) * a ⟨v / 2, by omega⟩ else 1
  have hs (v : Fin (2 * M + 1)) (h : (v : ℕ) < 2 * K + 1) : s v = s₀ ⟨v, h⟩ := by
    simp only [s, h, ↓reduceDIte]
  refine ⟨s, ⟨y, Set.mem_iInter.mpr fun i => ?_⟩, fun m => ?_⟩
  · obtain ⟨x, hx, hxy⟩ := Set.mem_iInter.mp hy i
    refine ⟨extendCoords K M x, ⟨extendCoords_mem hKM hx.1, fun v hv => ?_⟩, hxy⟩
    rw [mem_supp] at hv
    have h : (v : ℕ) < 2 * K + 1 := by
      by_contra h
      exact hv (by simp [extendCoords, h])
    rw [mem_filter, hs v h]
    refine ⟨mem_univ _, (mem_filter.mp (hx.2 (mem_supp.mpr ?_))).2⟩
    simpa [extendCoords, h] using hv
  · by_cases hm : (m : ℕ) < K
    · have h := hs₀ ⟨m, hm⟩
      rw [hs _ (by simp; omega), hs _ (by simp; omega)]
      exact h
    · have h1 : s ⟨2 * m + 1, by omega⟩ = g (2 * m) * a m := by
        have e1 : ¬ 2 * (m : ℕ) + 1 < 2 * K + 1 := by omega
        have e2 : (2 * (m : ℕ) + 1) % 2 = 1 := by omega
        have e3 : (2 * (m : ℕ) + 1) / 2 = m := by omega
        simp only [s, e1, e2, e3, ↓reduceDIte]
      have h0 : s ⟨2 * m, by omega⟩ = g (2 * m) := by
        by_cases h : 2 * (m : ℕ) < 2 * K + 1
        · rw [hs _ h]
          simp only [g, h, ↓reduceDIte]
        · have e2 : ¬ (2 * (m : ℕ)) % 2 = 1 := by omega
          simp only [s, g, h, e2, ↓reduceDIte]
      rw [h0, h1, inv_mul_cancel_left]
      exact ha m

/-! ### Counting -/

/-- At most `|S| - 1` two-element subsets of `S` contain a given element of `S`. -/
theorem card_filter_mem_powersetCard_two_le {α : Type*} [DecidableEq α] {S : Finset α} {δ : α}
    (hδ : δ ∈ S) : ((powersetCard 2 S).filter (δ ∈ ·)).card ≤ S.card - 1 := by
  rw [← card_erase_of_mem hδ]
  refine (card_le_card fun t ht => ?_).trans (card_image_le (f := fun e => ({δ, e} : Finset α)))
  obtain ⟨ht, hδt⟩ := mem_filter.mp ht
  obtain ⟨htS, ht⟩ := mem_powersetCard.mp ht
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp ht
  rw [mem_image]
  rcases mem_insert.mp hδt with rfl | h
  · exact ⟨y, mem_erase.mpr ⟨hxy.symm, htS (by simp)⟩, rfl⟩
  · rw [mem_singleton] at h
    subst h
    exact ⟨x, mem_erase.mpr ⟨hxy, htS (by simp)⟩, pair_comm _ _⟩

open Classical in
/-- **The number of good labelings that separate pairs.** For an odd prime `p` with
`(d + 1) (p - 1) ≤ 2 M` the number `a` of good labelings that give different labels to the vertices
`2 m` and `2 m + 1`, `m < M`, satisfies `p C(p - 1, 2) ^ M ≤ a (p - 2) ^ M`. -/
theorem le_card_good_separatesPairs [Fact p.Prime] (hp : p ≠ 2) (hN : (d + 1) * (p - 1) ≤ 2 * M)
    (f : (Fin (2 * M + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex (2 * M))) :
    p * (p - 1).choose 2 ^ M ≤
      (univ.filter fun s : Fin (2 * M + 1) → Cp p => IsGood f s ∧ SeparatesPairs s).card *
        (p - 2) ^ M := by
  set P2 := powersetCard 2 (univ.erase (1 : Cp p))
  set Ch := Fintype.piFinset fun _ : Fin M => P2
  set A := univ.filter fun s : Fin (2 * M + 1) → Cp p => IsGood f s ∧ SeparatesPairs s
  have hcard : (univ.erase (1 : Cp p)).card = p - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_multiplicative, ZMod.card]
  have h1 : ∑ _c ∈ Ch, p ≤ ∑ c ∈ Ch, (A.filter (InL c)).card := by
    refine sum_le_sum fun c hc => ?_
    have hc' (m : Fin M) := mem_powersetCard.mp (Fintype.mem_piFinset.mp hc m)
    obtain ⟨s, hgood, hin⟩ := exists_good_inL_of_le hp hN c (fun m => (hc' m).2) f hf
    have hinj : Function.Injective fun k : Cp p => fun v => k * s v := fun k k' h =>
      mul_right_cancel (congrFun h 0)
    calc p = (univ : Finset (Cp p)).card := by
          rw [card_univ, Fintype.card_multiplicative, ZMod.card]
      _ = (univ.image fun k : Cp p => fun v => k * s v).card :=
        (card_image_of_injective _ hinj).symm
      _ ≤ _ := card_le_card fun t ht => by
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp ht
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hgood.mul k,
          separatesPairs_iff_offset.mpr fun m => ?_⟩, hin.mul k⟩
        exact ne_of_mem_erase ((hc' m).1 (hin.mul k m))
  have h2 : ∑ c ∈ Ch, (A.filter (InL c)).card = ∑ s ∈ A, (Ch.filter fun c => InL c s).card := by
    simp only [card_filter]
    exact sum_comm
  have h3 : ∀ s ∈ A, (Ch.filter fun c => InL c s).card ≤ (p - 2) ^ M := by
    intro s hs
    have hsep := separatesPairs_iff_offset.mp (mem_filter.mp hs).2.2
    have : Ch.filter (fun c => InL c s) =
        Fintype.piFinset fun m => P2.filter (offset s m ∈ ·) := by
      ext c
      rw [Finset.mem_filter, Fintype.mem_piFinset, Fintype.mem_piFinset]
      simp only [Finset.mem_filter]
      exact ⟨fun h m => ⟨h.1 m, h.2 m⟩, fun h => ⟨fun m => (h m).1, fun m => (h m).2⟩⟩
    rw [this, Fintype.card_piFinset]
    refine (prod_le_pow_card univ _ (p - 2) fun m _ => ?_).trans_eq (by simp)
    refine (card_filter_mem_powersetCard_two_le
      (mem_erase.mpr ⟨hsep m, mem_univ _⟩)).trans_eq ?_
    rw [hcard]
    omega
  have hCh : Ch.card = (p - 1).choose 2 ^ M := by
    rw [Fintype.card_piFinset_const, card_powersetCard, hcard]
  have h4 := sum_le_sum h3
  rw [sum_const, smul_eq_mul] at h4
  rw [h2, sum_const, smul_eq_mul, hCh] at h1
  rw [mul_comm]
  exact h1.trans h4

end TopComb.PolytopeTverberg
