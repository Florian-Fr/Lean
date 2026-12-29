module

public import TopComb.Combinatorics.SpreadEncoding
public import TopComb.Combinatorics.SpreadFamilies
public import Mathlib.SetTheory.Cardinal.Order

/-!
# Hitting a spread family by independent sampling

At each of `m` rounds, keep only fragments smaller than the next power of two. The expected
total loss is bounded by a geometric series. At the final round all surviving fragments are
empty, so the union of the samples contains a member of the original family. This proves the
fixed-error case needed for Lemma 2 of T. Bell, S. Chueluecha and L. Warnke, *Note on Sunflowers*,
arXiv:2009.09327.
-/

@[expose] public section
noncomputable section
open Finset

namespace TopComb.FiniteSample

variable {α ι : Type*} [DecidableEq α]
  {s : Finset ι} {F : ι → Finset α} {V : Finset α} {δ q N : ℝ}

/-- The union of independent samples of the same set is a Bernoulli sample. -/
theorem bernoulliMean_union_samples (δ ρ : ℝ) (V : Finset α) (f : Finset α → ℝ) :
    bernoulliMean δ V (fun W => bernoulliMean ρ V fun Z => f (W ∪ Z)) =
      bernoulliMean (δ + (1 - δ) * ρ) V f := by
  induction V using Finset.induction_on generalizing f with
  | empty => simp
  | insert a V ha ih =>
    rw [bernoulliMean_insert ha, bernoulliMean_insert ha (δ + _)]
    simp only [bernoulliMean_insert ha ρ, union_insert, insert_union, insert_idem]
    rw [bernoulliMean_add,bernoulliMean_const_mul,bernoulliMean_const_mul,
      bernoulliMean_add,bernoulliMean_const_mul,bernoulliMean_const_mul,ih,
      ih (fun S => f (insert a S))]
    ring

/-- Probability of selecting one element in at least one of `m` rounds. -/
def unionRate (δ : ℝ) : ℕ → ℝ
  | 0 => 0
  | m+1 => δ + (1 - δ) * unionRate δ m

theorem unionRate_bounds (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (m : ℕ) :
    0 ≤ unionRate δ m ∧ unionRate δ m ≤ 1 ∧ unionRate δ m ≤ m * δ := by
  induction m with
  | zero => simp [unionRate]
  | succ m ih =>
    rw [unionRate]
    push_cast
    refine ⟨add_nonneg hδ (mul_nonneg (sub_nonneg.mpr hδ') ih.1),?_,?_⟩
    · linarith [mul_le_mul_of_nonneg_left ih.2.1 (sub_nonneg.mpr hδ')]
    · linarith [ih.2.2,mul_nonneg hδ ih.1]

private def loss (m : ℕ) : ℝ := 1/2 - (1/2)^(m+1)

private theorem loss_succ (m : ℕ) : loss m + (1/4)^(2^m) ≤ loss (m+1) := by
  have h : m + 1 ≤ 2^m := Nat.lt_pow_self (by decide)
  have h' : (1/4:ℝ)^(2^m) ≤ (1/2:ℝ)^(m+2) := by
    rw [show (1/4:ℝ) = (1/2)^2 by norm_num,← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  unfold loss
  linarith [pow_succ (1/2:ℝ) (m+1)]

open scoped Classical in
private theorem prob_union_ge (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hρ : 0 ≤ q) (hρ' : q ≤ 1)
    (s : Finset ι) (F : ι → Finset α) (g : Finset α → Finset ι)
    (G : Finset α → ι → Finset α) (V : Finset α)
    (h : ∀ W, ∀ i ∈ g W, ∃ j ∈ s, F j ⊆ W ∪ G W i) :
    bernoulliMean δ V (fun W =>
      bernoulliProb q V fun Z => ∃ i ∈ g W, G W i ⊆ Z) ≤
      bernoulliProb (δ + (1-δ)*q) V fun U => ∃ j ∈ s, F j ⊆ U := by
  conv_rhs => rw [bernoulliProb, ← bernoulliMean_union_samples]
  apply bernoulliMean_mono hδ hδ'
  intro W _
  apply bernoulliProb_mono hρ hρ'
  rintro Z _ ⟨i,hi,hiZ⟩
  obtain ⟨j,hj,hsub⟩ := h W i hi
  exact ⟨j,hj,hsub.trans (union_subset_union (Subset.refl W) hiZ)⟩

private theorem iterate_bound [LinearOrder ι] (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hq : 0 ≤ q)
    (h : q ≤ δ * (1/16)) (hN : 0 ≤ N) (m : ℕ)
    (hF : ∀ T : Finset α, (#{i ∈ s | T ⊆ F i} : ℝ) ≤ q ^ #T * N)
    (hl : ∀ i ∈ s, #(F i) < 2^m) (hV : ∀ i ∈ s, F i ⊆ V) :
    (#s : ℝ) ≤ bernoulliProb (unionRate δ m) V (fun U => ∃ i ∈ s, F i ⊆ U) * N +
      loss m * N := by
  induction m generalizing s F with
  | zero =>
    rcases s.eq_empty_or_nonempty with he|⟨i,hi⟩
    · simp [he,bernoulliProb,loss]
    · have he : F i = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (by simpa using hl i hi))
      have hp (U : Finset α) : ∃ i ∈ s, F i ⊆ U := ⟨i,hi,he.symm ▸ empty_subset _⟩
      simp only [bernoulliProb,hp,↓reduceIte,bernoulliMean_const,loss]
      simpa using hF ∅
  | succ m ih =>
    let G := fragment s F
    let g (W : Finset α) := {i ∈ s | #(G W i) < 2^m}
    let b (W : Finset α) := {i ∈ s | 2^m ≤ #(G W i)}
    have h1 (W : Finset α) (i : ι) (hi : i ∈ g W) : i ∈ s := (mem_filter.mp hi).1
    have h2 (W : Finset α) (T : Finset α) :
        (#{i ∈ g W | T ⊆ G W i} : ℝ) ≤ q ^ #T * N := by
      refine (Nat.cast_le.mpr (card_le_card ?_)).trans (hF T)
      intro i hi
      obtain ⟨hi,hsub⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨h1 _ _ hi,hsub.trans fragment_subset⟩
    let P (W : Finset α) :=
      bernoulliProb (unionRate δ m) V (fun Z => ∃ i ∈ g W, G W i ⊆ Z)
    have h3 (W : Finset α) : (#s : ℝ) ≤ N * P W + loss m * N + #(b W) := by
      have hi := ih (h2 W) (fun i h => (mem_filter.mp h).2)
        (fun i h => fragment_subset.trans (hV i (h1 _ _ h)))
      have he : #(g W) + #(b W) = #s := by
        simpa [g,b] using card_filter_add_card_filter_not (s := s) (fun i => #(G W i) < 2^m)
      have he' : (#(g W) : ℝ) + #(b W) = #s := by exact_mod_cast he
      rw [← he', mul_comm N]
      exact add_le_add_left hi _
    have hb := bernoulliMean_large_fragment_le hδ hδ' hq h hN hF
      (l := 2^m) (by simpa only [pow_succ',Nat.succ_eq_add_one] using hl) hV
    have hu := unionRate_bounds hδ hδ' m
    have hp := prob_union_ge hδ hδ' hu.1 hu.2.1 s F g G V fun W i hi =>
      exists_subset_union_fragment (h1 _ _ hi) F W
    have hm := bernoulliMean_mono (V := V) hδ hδ' (fun W _ => h3 W)
    rw [bernoulliMean_const,bernoulliMean_add,bernoulliMean_add,
      bernoulliMean_const,bernoulliMean_const_mul] at hm
    rw [unionRate,mul_comm _ N]
    refine hm.trans ?_
    rw [add_assoc]
    refine add_le_add (mul_le_mul_of_nonneg_left hp hN) ?_
    exact (add_le_add le_rfl hb).trans (by rw [← add_mul]; gcongr; exact loss_succ m)


variable {𝓖 : Finset (Finset α)}

/-- The fixed-error estimate used in Lemma 2 of arXiv:2009.09327, with `m` independent
samples each of density `δ`. -/
theorem half_lt_bernoulliProb_hit_of_spread (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hq : 0 ≤ q) (h : q ≤ δ * (1/16)) (m : ℕ)
    (hs : IsSpread q 𝓖) (hl : ∀ A ∈ 𝓖, #A < 2^m) (hV : ∀ A ∈ 𝓖, A ⊆ V) :
    1/2 < bernoulliProb (unionRate δ m) V (fun W => ∃ A ∈ 𝓖, A ⊆ W) := by
  classical
  let : LinearOrder (Finset α) := linearOrderOfSTO WellOrderingRel
  have hN : (0:ℝ) < #𝓖 := Nat.cast_pos.mpr (card_pos.mpr hs.1)
  have hF (T : Finset α) : (#{A ∈ 𝓖 | T ⊆ A} : ℝ) ≤ q ^ #T * #𝓖 := by
    rcases T.eq_empty_or_nonempty with rfl|hT
    · simp
    exact hs.2 T hT
  have hb := iterate_bound (s := 𝓖) (F := id) hδ hδ' hq h hN.le m hF hl hV
  unfold id loss at hb
  apply lt_of_mul_lt_mul_right _ hN.le
  linarith [show 0 < (1/2:ℝ)^(m+1) * #𝓖 by positivity]

private theorem log_rounds_le {k : ℕ} (hk : 2 ≤ k) :
    ((k.log2 + 1 : ℕ) : ℝ) ≤ 4 * Real.log k := by
  have h2 : (2:ℝ)^k.log2 ≤ k := by exact_mod_cast Nat.log2_self_le (by omega : k ≠ 0)
  have h1 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h1
  have hg := Real.log_le_log (by norm_num) (by exact_mod_cast hk : (2:ℝ) ≤ k)
  push_cast
  nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) k.log2]

/-- A sampling rate for disjoint classes, as in Lemma 2 of arXiv:2009.09327.
The expected number of classes containing a member exceeds half their number. -/
theorem exists_rate_of_spread {k p : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p)
    (hs : IsSpread (128 * p * Real.log k)⁻¹ 𝓖)
    (hl : ∀ A ∈ 𝓖, #A ≤ k) (hV : ∀ A ∈ 𝓖, A ⊆ V) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ * (2*p) ≤ 1 ∧
      1/2 < bernoulliProb θ V (fun W => ∃ A ∈ 𝓖, A ⊆ W) := by
  let m := k.log2 + 1
  let δ : ℝ := (2 * p * (m : ℝ))⁻¹
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast Nat.le_add_left 1 k.log2
  have h2 : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have he : δ * (2*p*m) = 1 := inv_mul_cancel₀ (by positivity)
  have hq : (128 * (p:ℝ) * Real.log k)⁻¹ ≤ δ * (1/16) := by
    have hlog := log_rounds_le hk
    change (m:ℝ) ≤ _ at hlog
    rw [show δ * (1/16) = (2 * (p:ℝ) * m * 16)⁻¹ by
      rw [mul_inv,← one_div (16:ℝ)]]
    apply inv_anti₀ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hlog (by positivity : (0:ℝ) ≤ p)]
  have hb := unionRate_bounds hδ.le hδ' m
  refine ⟨_,hb.1,?_,half_lt_bernoulliProb_hit_of_spread hδ.le hδ' (by positivity) hq m hs
    (fun A hA => (hl A hA).trans_lt ((Nat.log2_lt (by omega : k ≠ 0)).mp
      (Nat.lt_succ_self _))) hV⟩
  apply (mul_le_mul_of_nonneg_right hb.2.2 (by positivity : (0:ℝ) ≤ 2*p)).trans
  linarith

end TopComb.FiniteSample
