module

public import ErdosKneser.Section2
public import ErdosKneser.Reduction
public import ErdosKneser.Section5

/-!
# Remarks 6.1 and 6.2 of arXiv:1712.03456: arbitrary set systems

For a system `F` of subsets of `[n]`, `s_i ∈ [r - 1]`, `N = s_1 + ⋯ + s_n` and the partition `P`
of `[N]` into the consecutive blocks `P_i` of sizes `s_i`, let `F'` be the system of the sets
`⋃_{i ∈ F} P_i` for `F ∈ F` (`blowup s F`). Remark 6.2 states
`χ(KG^r_s(F)) ≥ χ(KG^r(F'; P)) ≥ ⌈tcd^r(F') / (r - 1)⌉` for a prime `r`.

* `familyColorable_blowup`: the first inequality, as in Lemma 3.1: a proper coloring of
  `KG^r_s(F)` gives one of `KG^r(F'; P)` with the same colors;
* `remark_6_2`: Remark 6.2, in colorability form and for every witness `w ≤ tcd^r(F')`;
* `remark_6_2_of_image_mem`: the same bound for every system `F'` of subsets of `[N]` whose members
  transversal to `P` project into `F`.

Remark 6.1 takes, for `s_i ∈ [r - 1]` and `N = s_1 + ⋯ + s_n`, the hypergraph `H` of the
`k`-subsets `σ ⊆ [n]` all of whose lifts (one point of `P_i` for each `i ∈ σ`) are
`(r(k - 3) + 2)`-wide (`liftWide s k (r(k - 3) + 2)`), and states
`χ(KG^r_s(H)) ≥ ⌈(N - r(k - 1)) / (r - 1)⌉`. Two lifts of the same set differ by less than the
largest block size `b` at their least and at their largest elements (`isWide_of_image_eq`), so a
`T`-wide transversal set projects into `liftWide s k w` when `w + 2(b - 1) ≤ T`. With the witnesses
of Theorem 5.1 this gives Remark 6.1 for windows shorter by `2(b - 1)`:

* `remark_6_1_of_dvd`: for `(r - 1) ∣ (k - 1)` and `w + 2(b - 1) ≤ r(k - 3) + 2`;
* `remark_6_1_weak`: for all `k` and `w + 2(b - 1) ≤ r(k - 4) + 3`;
* `remark_6_1_unit`: all parts of size one (`b = 1`), the printed width `r(k - 3) + 2`, for
  `(r - 1) ∣ (k - 1)` (every `k` for `r = 2`).
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace ErdosKneser

variable {n r L : ℕ}

/-- The system `F'` of Remark 6.2 of arXiv:1712.03456: the sets `⋃_{i ∈ F} P_i ⊆ [N]` for
`F ∈ F`, where `P_i` is the block of size `s_i` of `[N]`, `N = s_1 + ⋯ + s_n`. -/
def blowup (s : Fin n → ℕ) (F : Set (Finset (Fin n))) : Set (Finset (Fin (∑ i, s i))) :=
  (fun G => univ.filter fun x => blockCol s x ∈ G) '' F

/-- With nonempty blocks, the projection of `⋃_{i ∈ G} P_i` is `G`. -/
theorem image_blockCol_blowup (s : Fin n → ℕ) (hs : ∀ i, 1 ≤ s i) (G : Finset (Fin n)) :
    (univ.filter fun x => blockCol s x ∈ G).image (blockCol s) = G := by
  ext i
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hi
    have h : 0 < (univ.filter fun x => blockCol s x = i).card := by
      rw [card_blockCol]; exact hs i
    obtain ⟨x, hx⟩ := card_pos.mp h
    exact ⟨x, (mem_filter.mp hx).2 ▸ hi, (mem_filter.mp hx).2⟩

/-- The first inequality of Remark 6.2 of arXiv:1712.03456 for every system `F'` of subsets of
`[N]` whose members transversal to the blocks project into `F`: a proper coloring of
`KG^r_s(F)` with `L` colors gives one of `KG^r(F'; P)`. -/
theorem familyColorable_of_image_mem (s : Fin n → ℕ) {F : Set (Finset (Fin n))}
    {F' : Set (Finset (Fin (∑ i, s i)))}
    (hF' : ∀ G ∈ F', IsTransversal (blockCol s) G → G.image (blockCol s) ∈ F)
    {c : Finset (Fin n) → Fin L} (hc : MultiColoringOn r s F c) :
    FamilyColorable r L {σ | σ ∈ F' ∧ IsTransversal (blockCol s) σ} := by
  classical
  exact (multiColoringOn_blockCol s hc).mono fun σ hσ => ⟨hσ.2, hF' σ hσ.1 hσ.2⟩

/-- The first inequality of Remark 6.2 of arXiv:1712.03456,
`χ(KG^r_s(F)) ≥ χ(KG^r(F'; P))`: a proper coloring of `KG^r_s(F)` with `L` colors gives one of
`KG^r(F'; P)` with `L` colors, for `s_i ≥ 1`. -/
theorem familyColorable_blowup (s : Fin n → ℕ) (hs : ∀ i, 1 ≤ s i) {F : Set (Finset (Fin n))}
    {c : Finset (Fin n) → Fin L} (hc : MultiColoringOn r s F c) :
    FamilyColorable r L {σ | σ ∈ blowup s F ∧ IsTransversal (blockCol s) σ} := by
  classical
  refine familyColorable_of_image_mem s ?_ hc
  rintro _ ⟨G, hG, rfl⟩ -
  rwa [image_blockCol_blowup s hs]

/-- Remark 6.2 of arXiv:1712.03456 for every system `F'` of subsets of `[N]` whose members
transversal to the blocks project into `F`: for a prime `r` and `s_i ∈ [r - 1]`, `KG^r_s(F)` has
no proper coloring with `L` colors when `(r - 1) L < w ≤ tcd^r(F')`. -/
theorem remark_6_2_of_image_mem (hr : r.Prime) (s : Fin n → ℕ) (hs : ∀ i, s i ≤ r - 1)
    {F : Set (Finset (Fin n))} {F' : Set (Finset (Fin (∑ i, s i)))}
    (hF' : ∀ G ∈ F', IsTransversal (blockCol s) G → G.image (blockCol s) ∈ F) {w : ℕ}
    (hw : TcdWitness r F' w) (c : Finset (Fin n) → Fin L) (hL : (r - 1) * L < w) :
    ¬ MultiColoringOn r s F c := fun hc =>
  lemma_2_1 hr (blockCol s) (fun a => (card_blockCol s a).le.trans (hs a)) hw hL
    (familyColorable_of_image_mem s hF' hc)

/-- **Remark 6.2 of arXiv:1712.03456**, in colorability form and for a witness `w ≤ tcd^r(F')`:
for a prime `r`, a system `F` of subsets of `[n]` and `s_i ∈ [r - 1]`, with `F'` the system of
the sets `⋃_{i ∈ F} P_i`, `F ∈ F`, the hypergraph `KG^r_s(F)` has no proper coloring with `L`
colors when `(r - 1) L < w`; so `χ(KG^r_s(F)) ≥ χ(KG^r(F'; P)) ≥ ⌈tcd^r(F') / (r - 1)⌉`. -/
theorem remark_6_2 (hr : r.Prime) (s : Fin n → ℕ) (hs : ∀ i, 1 ≤ s i ∧ s i ≤ r - 1)
    {F : Set (Finset (Fin n))} {w : ℕ} (hw : TcdWitness r (blowup s F) w)
    (c : Finset (Fin n) → Fin L) (hL : (r - 1) * L < w) : ¬ MultiColoringOn r s F c := fun hc =>
  lemma_2_1 hr (blockCol s) (fun a => (card_blockCol s a).le.trans (hs a).2) hw hL
    (familyColorable_blowup s (fun i => (hs i).1) hc)

/-! ### Remark 6.1 -/

/-- The `k`-subsets of `[n]` all of whose lifts to `[N]`, `N = s_1 + ⋯ + s_n` (one point of the
block `P_i` for each element `i`), are `w`-wide: the hypergraph `H` of Remark 6.1 of
arXiv:1712.03456 for `w = r(k - 3) + 2`. -/
def liftWide (s : Fin n → ℕ) (k w : ℕ) : Set (Finset (Fin n)) :=
  {σ | σ ∈ kSets n k ∧ ∀ τ : Finset (Fin (∑ i, s i)),
    IsTransversal (blockCol s) τ → τ.image (blockCol s) = σ → IsWide w τ}

/-- Two subsets of `[N]` with the same projection, for blocks of size at most `b`: if one is
`T`-wide, `T ≤ N`, the other is `w`-wide for `w + 2(b - 1) ≤ T`. -/
theorem isWide_of_image_eq (s : Fin n → ℕ) {b T w : ℕ} (hs : ∀ i, s i ≤ b)
    (hT : T ≤ ∑ i, s i) (hwT : w + 2 * (b - 1) ≤ T) {τ τ' : Finset (Fin (∑ i, s i))}
    (himg : τ'.image (blockCol s) = τ.image (blockCol s)) (hwide : IsWide T τ) :
    IsWide w τ' := by
  intro i hi hall
  apply hwide (min (i - (b - 1)) ((∑ i, s i) - T)) (by omega)
  intro x hx
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ τ', blockCol s y = blockCol s x := by
    have : blockCol s x ∈ τ'.image (blockCol s) := himg ▸ mem_image_of_mem _ hx
    simpa using this
  have h1 := blockStart_le_and_lt s x
  have h2 := blockStart_le_and_lt s y
  have h3 := blockStart_succ s (blockCol s x)
  have h4 := hs (blockCol s x)
  have h5 := hall y hy
  have h6 := x.isLt
  rw [hxy] at h2
  omega

/-- **Remark 6.1 of arXiv:1712.03456 with windows shorter by `2(b - 1)`, case
`(r - 1) ∣ (k - 1)`**, in colorability form: for a prime `r`, `k ≥ 1` with `(r - 1) ∣ (k - 1)`,
`n ≥ k`, `s_i ∈ [b]`, `b ≤ r - 1` and `w ≥ 1` with `w + 2(b - 1) ≤ r(k - 3) + 2` (in the
integers), the hypergraph `KG^r_s(H)` of the `k`-subsets of `[n]` all of whose lifts are `w`-wide
has no proper coloring with `L` colors when `(r - 1) L < ∑ s_i - r(k - 1)`. -/
theorem remark_6_1_of_dvd {k b w : ℕ} (hr : r.Prime) (hk : 1 ≤ k) (hn : k ≤ n)
    (s : Fin n → ℕ) (hs : ∀ i, 1 ≤ s i ∧ s i ≤ b) (hb : b ≤ r - 1) (hdvd : (r - 1) ∣ (k - 1))
    (hw1 : 1 ≤ w) (hw : (w : ℤ) + 2 * ((b : ℤ) - 1) ≤ r * ((k : ℤ) - 3) + 2)
    (c : Finset (Fin n) → Fin L) (hL : (r - 1) * L < (∑ i, s i) - r * (k - 1)) :
    ¬ MultiColoringOn r s (liftWide s k w) c := by
  classical
  intro hc
  have hr2 := hr.two_le
  rcases Nat.eq_zero_or_pos L with h0 | hpos
  · subst h0
    exact (c ∅).elim0
  have hN : r * k ≤ ∑ i, s i := by
    have : r * k = r * (k - 1) + (r - 1) + 1 := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.mul_succ]
      omega
    have : r - 1 ≤ (r - 1) * L := Nat.le_mul_of_pos_right _ hpos
    omega
  have hb1 : 1 ≤ b := (hs ⟨0, by omega⟩).1.trans (hs _).2
  have hrZ : (2 : ℤ) ≤ r := by exact_mod_cast hr2
  have hbZ : (1 : ℤ) ≤ b := by exact_mod_cast hb1
  have hwZ : (1 : ℤ) ≤ w := by exact_mod_cast hw1
  have hk3 : 3 ≤ k := by
    by_contra h
    have : k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl <;> push_cast at hw <;> linarith
  set T := r * (k - 3) + 2 with hT
  have hTN : T ≤ ∑ i, s i := by
    have : r * (k - 3) + 2 ≤ r * k := by
      have := Nat.mul_le_mul_left r (show k - 3 + 1 ≤ k by omega)
      rw [Nat.mul_succ] at this
      omega
    omega
  have hwT : w + 2 * (b - 1) ≤ T := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
    simp only [hT, Nat.add_sub_cancel]
    push_cast at hw
    have : ((w + 2 * (b - 1) : ℕ) : ℤ) ≤ ((r * k' + 2 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hb1]
      linarith
    exact_mod_cast this
  have hcol : ∀ a, (univ.filter fun x => blockCol s x = a).card ≤ r - 1 :=
    fun a => (card_blockCol s a).le.trans ((hs a).2.trans hb)
  refine lemma_2_1 hr (blockCol s) hcol (tcdWitness_wide hr2 hk3
    (le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) hN) hdvd le_rfl) hL
    ((multiColoringOn_blockCol s hc).mono fun σ hσ => ⟨hσ.2, ?_, ?_⟩)
  · change (σ.image (blockCol s)).card = k
    rw [hσ.2.card_image]
    exact hσ.1.1
  · intro τ _ himg
    exact isWide_of_image_eq s (fun i => (hs i).2) hTN hwT himg hσ.1.2

/-- **Remark 6.1 of arXiv:1712.03456 for all `k`, with windows shorter by `2(b - 1)` than
`r(k - 4) + 3`**, in colorability form: for a prime `r`, `k ≥ 1`, `n ≥ k`, `s_i ∈ [b]`,
`b ≤ r - 1` and `w ≥ 1` with `w + 2(b - 1) ≤ r(k - 4) + 3` (in the integers), the hypergraph
`KG^r_s(H)` of the `k`-subsets of `[n]` all of whose lifts are `w`-wide has no proper coloring
with `L` colors when `(r - 1) L < ∑ s_i - r(k - 1)`. -/
theorem remark_6_1_weak {k b w : ℕ} (hr : r.Prime) (hk : 1 ≤ k) (hn : k ≤ n)
    (s : Fin n → ℕ) (hs : ∀ i, 1 ≤ s i ∧ s i ≤ b) (hb : b ≤ r - 1)
    (hw1 : 1 ≤ w) (hw : (w : ℤ) + 2 * ((b : ℤ) - 1) ≤ r * ((k : ℤ) - 4) + 3)
    (c : Finset (Fin n) → Fin L) (hL : (r - 1) * L < (∑ i, s i) - r * (k - 1)) :
    ¬ MultiColoringOn r s (liftWide s k w) c := by
  classical
  have hr2 := hr.two_le
  have hrZ : (2 : ℤ) ≤ r := by exact_mod_cast hr2
  by_cases hdvd : (r - 1) ∣ (k - 1)
  · exact remark_6_1_of_dvd hr hk hn s hs hb hdvd hw1 (hw.trans (by linarith)) c hL
  intro hc
  rcases Nat.eq_zero_or_pos L with h0 | hpos
  · subst h0
    exact (c ∅).elim0
  have hN : r * k ≤ ∑ i, s i := by
    have : r * k = r * (k - 1) + (r - 1) + 1 := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.mul_succ]
      omega
    have : r - 1 ≤ (r - 1) * L := Nat.le_mul_of_pos_right _ hpos
    omega
  have hb1 : 1 ≤ b := (hs ⟨0, by omega⟩).1.trans (hs _).2
  have hbZ : (1 : ℤ) ≤ b := by exact_mod_cast hb1
  have hwZ : (1 : ℤ) ≤ w := by exact_mod_cast hw1
  have hk4 : 4 ≤ k := four_le_of_not_dvd hr2 hdvd (by linarith)
  set T := r * (k - 4) + 3 with hT
  have hTN : T ≤ ∑ i, s i := by
    have : r * (k - 4) + 3 ≤ r * k := by
      have := Nat.mul_le_mul_left r (show k - 4 + 2 ≤ k by omega)
      rw [Nat.mul_add] at this
      omega
    omega
  have hwT : w + 2 * (b - 1) ≤ T := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 4 := ⟨k - 4, by omega⟩
    simp only [hT, Nat.add_sub_cancel]
    push_cast at hw
    have : ((w + 2 * (b - 1) : ℕ) : ℤ) ≤ ((r * k' + 3 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hb1]
      linarith
    exact_mod_cast this
  have hcol : ∀ a, (univ.filter fun x => blockCol s x = a).card ≤ r - 1 :=
    fun a => (card_blockCol s a).le.trans ((hs a).2.trans hb)
  refine lemma_2_1 hr (blockCol s) hcol (tcdWitness_wide_weak hr2 hk4
    (le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) hN) le_rfl) hL
    ((multiColoringOn_blockCol s hc).mono fun σ hσ => ⟨hσ.2, ?_, ?_⟩)
  · change (σ.image (blockCol s)).card = k
    rw [hσ.2.card_image]
    exact hσ.1.1
  · intro τ _ himg
    exact isWide_of_image_eq s (fun i => (hs i).2) hTN hwT himg hσ.1.2

/-- **Remark 6.1 of arXiv:1712.03456 for parts of size one**, with the printed width, in
colorability form: for a prime `r`, `k ≥ 3` with `(r - 1) ∣ (k - 1)` (every `k ≥ 3` for `r = 2`)
and `n ≥ k`, the hypergraph `KG^r_s(H)`, `s_i = 1`, of the `k`-subsets of `[n]` all of whose lifts
are `(r(k - 3) + 2)`-wide has no proper coloring with `L` colors when
`(r - 1) L < n - r(k - 1)`. -/
theorem remark_6_1_unit {k : ℕ} (hr : r.Prime) (hk : 3 ≤ k) (hn : k ≤ n)
    (hdvd : (r - 1) ∣ (k - 1)) (c : Finset (Fin n) → Fin L)
    (hL : (r - 1) * L < n - r * (k - 1)) :
    ¬ MultiColoringOn r (fun _ => 1) (liftWide (fun _ => 1) k (r * (k - 3) + 2)) c := by
  have hr2 := hr.two_le
  refine remark_6_1_of_dvd (b := 1) hr (by omega) hn _ (fun _ => ⟨le_rfl, le_rfl⟩) (by omega)
    hdvd (by omega) ?_ c (by simpa using hL)
  push_cast [Nat.cast_sub hk]
  linarith

end ErdosKneser
