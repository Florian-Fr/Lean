module

public import TopComb.TolerantTverberg.LargeTolerance
public import TopComb.TolerantTverberg.Sharp.Defs
public import TopComb.VCDimension.CleanTraces
import TopComb.Discrepancy.Layers

/-!
# Tolerant assignments from nets with few traces

Every site `s ∈ S` gets an action `χ s ∈ A`. A family `H` of partial assignments is bad, and every
bad assignment is avoided by one of the tests `g ∈ G`: the test `g` hits the action `a` at the site
`s` if `I g a s` holds, and no action of the bad assignment is hit.

* `TopComb.TolerantTverberg.exists_packingCond_of_card_cleanTraces_le`: a bound `C₀ (1 + l) ^ k` for
  the number of unmarked traces of the hits of each action implies the packing condition of
  Lemma 3.2 with the exponent `k`.
* `TopComb.TolerantTverberg.exists_layered_of_card_cleanTraces_le`: Corollary 6.1.
* `TopComb.TolerantTverberg.exists_forall_deleteLabels_notMem_of_card_cleanTraces_le`: an assignment
  that stays outside of `H` after the deletion of any `t < p |S| - C' |S| ^ (1 / 2 - 1 / (2 k))`
  sites. This is the common part of the proofs of (ii) and (iii) of Theorem 6.2.
* `TopComb.TolerantTverberg.exists_forall_lt_sub_rpow`: inversion of this bound.

For each test choose a maximal family of good assignments with small disjoint supports and without
hits. If the deletion of the set `Y` of sites makes the assignment bad, then for some test `Y`
contains all hits and meets the support of every chosen assignment that is realized.

Source: M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with tolerance*,
arXiv:2612.30206, Section 6.
-/

@[expose] public section

open Finset TopComb.Discrepancy TopComb.VCDimension

namespace TopComb.TolerantTverberg

/-! ### Traces and packing -/

section Traces

variable {G S : Type} [Fintype G] {x : G → S → Bool} {M : G → S → Prop} {l : ℕ} {ω : Fin l → S}

/-- If all patterns are unmarked traces, then every pattern is the trace of an unmarked row. -/
theorem exists_eq_of_cleanTraces_eq_univ (h : cleanTraces x M ω = univ) (e : Fin l → Bool) :
    ∃ g, (∀ j, ¬ M g (ω j)) ∧ ∀ j, x g (ω j) = e j := by
  have he : e ∈ cleanTraces x M ω := h ▸ mem_univ e
  simp only [cleanTraces, mem_image, mem_filter, mem_univ, true_and] at he
  obtain ⟨g, hg, rfl⟩ := he
  exact ⟨g, hg, fun _ => rfl⟩

/-- If all patterns are unmarked traces, then the tests are different. -/
theorem injective_of_cleanTraces_eq_univ (h : cleanTraces x M ω = univ) :
    Function.Injective ω := by
  intro i j hij
  by_contra hne
  obtain ⟨g, -, hg⟩ := exists_eq_of_cleanTraces_eq_univ h fun k => decide (k = i)
  have h1 := hg i
  have h2 := hg j
  rw [← hij, h1] at h2
  simp [Ne.symm hne] at h2

end Traces

/-- **A bound for the unmarked traces implies the packing condition**, with `E = 0` (proof of
Corollary 6.1 of arXiv:2612.30206). -/
theorem exists_packingCond_of_card_cleanTraces_le (C₀ : ℝ) (k n : ℕ) : ∃ C η : ℝ, 0 < C ∧ 0 < η ∧
    ∀ (S G A : Type) [Fintype G] [Fintype A] [DecidableEq S] (I : G → A → S → Bool)
      (T : G → Finset S), Fintype.card A = n →
      (∀ (a : A) (l : ℕ) (ω : Fin l → S),
        (#(cleanTraces (fun g s => I g a s) (fun g s => s ∈ T g) ω) : ℝ) ≤ C₀ * (1 + l) ^ k) →
      PackingCond k 0 C η I T := by
  classical
  obtain ⟨C, c, hC, hc, key⟩ := exists_card_le_mul_div_pow C₀ k
  refine ⟨(n + 1) * C, c, by positivity, hc, fun S G A _ _ _ I T hA htr U h hh hhU P hT hsep => ?_⟩
  have h1 : ∀ a : A, (#{p ∈ P | p.2 = a} : ℝ) ≤ C * ((#U : ℝ) / h) ^ k := by
    intro a
    have h2 : #{p ∈ P | p.2 = a} = Fintype.card {g : G // (g, a) ∈ P} := by
      rw [Fintype.card_subtype]
      refine card_bij' (fun p _ => p.1) (fun g _ => (g, a)) ?_ ?_ ?_ ?_
      · rintro ⟨g, b⟩ hp
        obtain ⟨hp, rfl⟩ := mem_filter.1 hp
        simpa using hp
      · intro g hg
        simpa using hg
      · rintro ⟨g, b⟩ hp
        obtain ⟨hp, rfl⟩ := mem_filter.1 hp
        rfl
      · intro g _
        rfl
    rw [h2]
    refine key {g : G // (g, a) ∈ P} S (fun g s => I g.1 a s) (fun g s => s ∈ T g.1) U h
      (fun l ω => le_trans (Nat.cast_le.2 (card_le_card ?_)) (htr a l ω)) hh hhU
      (fun g g' hg => ?_) fun g => ?_
    · intro x hx
      simp only [cleanTraces, mem_image, mem_filter, mem_univ, true_and] at hx ⊢
      obtain ⟨g, hg, hx⟩ := hx
      exact ⟨g, hg, hx⟩
    · have := hsep _ g.2 _ g'.2 fun h => hg (Subtype.ext (congrArg Prod.fst h))
      exact this.trans (card_le_card fun s hs => by simpa using hs)
    · refine le_trans (Nat.cast_le.2 (card_le_card (t := T g.1) fun s hs => ?_)) (hT _ g.2)
      simp only [mem_filter] at hs
      exact hs.2
  have h3 : (#P : ℝ) = ∑ a : A, (#{p ∈ P | p.2 = a} : ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) (by simp)
  rw [pow_zero, mul_one, h3]
  refine (sum_le_sum fun a _ => h1 a).trans ?_
  rw [sum_const, card_univ, hA, nsmul_eq_mul, mul_assoc]
  gcongr
  linarith

open Classical in
/-- **Corollary 6.1 of arXiv:2612.30206.** In Lemma 3.3 the packing condition may be replaced by a
bound `C₀ (1 + l) ^ k` for the number of traces of the hits of each action on `l` sites, where only
the tests without a mark at these sites are counted. -/
theorem exists_layered_of_card_cleanTraces_le (r k K : ℕ) (hr : 1 ≤ r) (hk : 2 ≤ k) (hK : 1 ≤ K)
    (c₀ C₀ p ε : ℝ) (hε : 0 < ε) : ∃ C' : ℝ, 0 < C' ∧
    ∀ (S G A : Type) [Fintype S] [Fintype G] [Fintype A]
      (I : G → A → S → Bool) (Q : G → Finset S) (W : G → Finset (S → Option A)),
      0 < Fintype.card S → Fintype.card A = r →
      Real.log (2 * Fintype.card G) ≤ c₀ * Real.log (Real.exp 1 * Fintype.card S) ^ 2 →
      (∀ g s, p * r ≤ #{a | I g a s}) → (∀ g, ∀ s ∈ Q g, (p + ε) * r ≤ #{a | I g a s}) →
      (∀ g, ∀ w ∈ W g, (assigned w).Nonempty ∧ #(assigned w) ≤ K) →
      (∀ g, ∀ w ∈ W g, ∀ w' ∈ W g, w ≠ w' → Disjoint (assigned w) (assigned w')) →
      (∀ (a : A) (l : ℕ) (ω : Fin l → S), (#(cleanTraces (fun g s => I g a s)
        (fun g s => s ∈ Q g ∪ (W g).biUnion assigned) ω) : ℝ) ≤ C₀ * (1 + l) ^ k) →
      ∃ χ : S → A, ∀ g, p * Fintype.card S - C' * rho k (Fintype.card S) ≤
        #{s | I g (χ s) s} + #{w ∈ W g | Realizes χ w} := by
  obtain ⟨C, η, -, hη, key⟩ := exists_packingCond_of_card_cleanTraces_le C₀ k r
  obtain ⟨C', hC', h⟩ :=
    exists_forall_le_card_hits_add_card_realizes r k 0 K hr hk hK c₀ C η p ε hη hε
  exact ⟨C', hC', fun S G A _ _ _ I Q W hS hA hlog h1 h2 h3 h4 h5 =>
    h S G A I Q W hS hA hlog h1 h2 h3 h4 (key S G A I _ hA h5)⟩

/-! ### Tolerant assignments -/

section Family

variable {S A : Type} [Fintype S] [Fintype A]

/-- A maximal family of good assignments with at most `K` sites, with disjoint supports and without
hits of the test `J`. -/
private theorem exists_maximal_family (H : Set (S → Option A)) (K : ℕ) (J : A → S → Bool)
    (hne : ∀ h ∉ H, (assigned h).Nonempty) :
    ∃ W : Finset (S → Option A),
      (∀ w ∈ W, w ∉ H ∧ #(assigned w) ≤ K ∧ ∀ s a, w s = some a → J a s = false) ∧
      (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → Disjoint (assigned w) (assigned w')) ∧
      ∀ h ∉ H, #(assigned h) ≤ K → (∀ s a, h s = some a → J a s = false) →
        ∃ w ∈ W, ¬ Disjoint (assigned h) (assigned w) := by
  classical
  let P : Finset (S → Option A) → Prop := fun W =>
    (∀ w ∈ W, w ∉ H ∧ #(assigned w) ≤ K ∧ ∀ s a, w s = some a → J a s = false) ∧
      ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → Disjoint (assigned w) (assigned w')
  obtain ⟨W, hW, hmax⟩ := exists_max_image (univ.filter P) card ⟨∅, by simp [P]⟩
  have hPW : P W := (mem_filter.1 hW).2
  refine ⟨W, hPW.1, hPW.2, fun h hh hK hJ => ?_⟩
  by_contra! hcon
  have hhW : h ∉ W := fun hm => by
    have := hcon h hm
    rw [disjoint_self_iff_empty] at this
    exact (hne h hh).ne_empty this
  have h1 := hmax (insert h W) (mem_filter.2 ⟨mem_univ _, ?_, ?_⟩)
  · rw [card_insert_of_notMem hhW] at h1
    omega
  · intro w hw
    rcases mem_insert.1 hw with rfl | hw
    · exact ⟨hh, hK, hJ⟩
    · exact hPW.1 w hw
  · intro w hw w' hw' hne
    rcases mem_insert.1 hw with h1 | h1 <;> rcases mem_insert.1 hw' with h2 | h2
    · exact (hne (h1.trans h2.symm)).elim
    · exact h1 ▸ hcon w' h2
    · exact h2 ▸ (hcon w h1).symm
    · exact hPW.2 w h1 w' h2 hne

omit [Fintype A] in
open Classical in
/-- The deleted sites contain the hits and meet the support of every realized assignment. -/
private theorem card_hits_add_card_le {H : Set (S → Option A)} {J : A → S → Bool}
    {W : Finset (S → Option A)} {χ : S → A} {Y : Finset S}
    (hmono : ∀ h ∉ H, ∀ h' : S → Option A, (∀ s a, h s = some a → h' s = some a) → h' ∉ H)
    (hW : ∀ w ∈ W, w ∉ H ∧ ∀ s a, w s = some a → J a s = false)
    (hd : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → Disjoint (assigned w) (assigned w'))
    (hY : deleteLabels χ Y ∈ H) (hJ : ∀ s a, deleteLabels χ Y s = some a → J a s = false) :
    #{s | J (χ s) s} + #{w ∈ W | Realizes χ w} ≤ #Y := by
  have h1 : ({s | J (χ s) s} : Finset S) ⊆ Y := by
    intro s hs
    by_contra hsY
    have := hJ s (χ s) (deleteLabels_eq_some.2 ⟨rfl, hsY⟩)
    simp [this] at hs
  have h2 : ∀ w ∈ ({w ∈ W | Realizes χ w} : Finset _), (assigned w ∩ Y).Nonempty := by
    intro w hw
    obtain ⟨hw, hχ⟩ := mem_filter.1 hw
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    refine hmono w (hW w hw).1 (deleteLabels χ Y) (fun s a hs => ?_) hY
    refine deleteLabels_eq_some.2 ⟨hχ s a hs, fun hsY => ?_⟩
    have : s ∈ assigned w ∩ Y := mem_inter.2 ⟨by simp [assigned, hs], hsY⟩
    simp [hemp] at this
  have h3 : #{w ∈ W | Realizes χ w} ≤
      #(({w ∈ W | Realizes χ w} : Finset _).biUnion fun w => assigned w ∩ Y) := by
    rw [card_biUnion]
    · exact (card_eq_sum_ones _).le.trans (sum_le_sum fun w hw => card_pos.2 (h2 w hw))
    · intro w hw w' hw' hne
      exact (hd w (mem_filter.1 hw).1 w' (mem_filter.1 hw').1 hne).mono inter_subset_left
        inter_subset_left
  have h4 : Disjoint ({s | J (χ s) s} : Finset S)
      (({w ∈ W | Realizes χ w} : Finset _).biUnion fun w => assigned w ∩ Y) := by
    rw [disjoint_left]
    intro s hs hs'
    obtain ⟨w, hw, hsw⟩ := mem_biUnion.1 hs'
    obtain ⟨hw, hχ⟩ := mem_filter.1 hw
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (mem_filter.1 (mem_inter.1 hsw).1).2
    have h5 := (hW w hw).2 s a ha
    rw [← hχ s a ha] at h5
    simp [h5] at hs
  calc _ ≤ _ := Nat.add_le_add_left h3 _
    _ = _ := (card_union_of_disjoint h4).symm
    _ ≤ #Y := card_le_card (union_subset h1 (biUnion_subset.2 fun w _ => inter_subset_right))

end Family

open Classical in
/-- **Tolerant assignments** (common part of the proofs of Theorem 6.2 (ii) and (iii) of
arXiv:2612.30206). Let `H` be a family of bad partial assignments of `r` actions to the sites, such
that every bad assignment is avoided by a test `g ∈ G`. At every site a share of at least `p` of the
actions is hit by `g`, and a share of at least `p + ε` at the sites in `Q g`. Suppose that the
number of traces of the hits of each action on `l` sites is at most `C₀ (1 + l) ^ k`, if every test
marks the sites in `Q g` and at least one site of every good assignment without hits on at most `K`
sites, and only unmarked tests are counted. Then some assignment stays good after the deletion of
any `t < p |S| - C' |S| ^ (1 / 2 - 1 / (2 k))` sites. -/
theorem exists_forall_deleteLabels_notMem_of_card_cleanTraces_le (r k K : ℕ) (hr : 1 ≤ r)
    (hk : 2 ≤ k) (hK : 1 ≤ K) (c₀ C₀ p ε : ℝ) (hε : 0 < ε) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (S G A : Type) [Fintype S] [Fintype G] [Fintype A]
      (I : G → A → S → Bool) (Q : G → Finset S) (H : Set (S → Option A)),
      0 < Fintype.card S → Fintype.card A = r →
      Real.log (2 * Fintype.card G) ≤ c₀ * Real.log (Real.exp 1 * Fintype.card S) ^ 2 →
      (∀ g s, p * r ≤ #{a | I g a s}) → (∀ g, ∀ s ∈ Q g, (p + ε) * r ≤ #{a | I g a s}) →
      (∀ h ∈ H, ∃ g, ∀ s a, h s = some a → I g a s = false) →
      (∀ h ∉ H, ∀ h' : S → Option A, (∀ s a, h s = some a → h' s = some a) → h' ∉ H) →
      (∀ h ∉ H, (assigned h).Nonempty) →
      (∀ T : G → Finset S, (∀ g, Q g ⊆ T g) →
        (∀ g, ∀ h ∉ H, #(assigned h) ≤ K → (∀ s a, h s = some a → I g a s = false) →
          ¬ Disjoint (assigned h) (T g)) →
        ∀ (a : A) (l : ℕ) (ω : Fin l → S),
          (#(cleanTraces (fun g s => I g a s) (fun g s => s ∈ T g) ω) : ℝ) ≤ C₀ * (1 + l) ^ k) →
      ∃ χ : S → A, ∀ t : ℕ,
        (t : ℝ) < p * Fintype.card S - C' * (Fintype.card S : ℝ) ^ alpha k →
        ∀ Y : Finset S, #Y ≤ t → deleteLabels χ Y ∉ H := by
  obtain ⟨C', hC', key⟩ :=
    exists_layered_of_card_cleanTraces_le r k K hr hk hK c₀ C₀ p ε hε
  refine ⟨C', hC', fun S G A _ _ _ I Q H hS hA hlog h1 h2 hnet hmono hne htr => ?_⟩
  choose W hW hd hmax using fun g => exists_maximal_family H K (I g) hne
  obtain ⟨χ, hχ⟩ := key S G A I Q W hS hA hlog h1 h2
    (fun g w hw => ⟨hne w (hW g w hw).1, (hW g w hw).2.1⟩) hd
    (htr (fun g => Q g ∪ (W g).biUnion assigned) (fun g => subset_union_left)
      fun g h hh hK hI hdis => by
        obtain ⟨w, hw, hw'⟩ := hmax g h hh hK hI
        exact hw' (hdis.mono_right ((subset_biUnion_of_mem assigned hw).trans subset_union_right)))
  refine ⟨χ, fun t ht Y hY hmem => ?_⟩
  obtain ⟨g, hg⟩ := hnet _ hmem
  have h3 := card_hits_add_card_le hmono (fun w hw => ⟨(hW g w hw).1, (hW g w hw).2.2⟩) (hd g)
    hmem hg
  have h4 : ((#{s | I g (χ s) s} : ℝ) + #{w ∈ W g | Realizes χ w}) ≤ t := by
    exact_mod_cast h3.trans hY
  have h5 := (hχ g).trans h4
  rw [rho] at h5
  rw [alpha] at ht
  linarith

/-! ### Inversion of the bound -/

/-- **Inversion of the bounds of Theorem 6.2 of arXiv:2612.30206.** Let `p > 0` and
`0 ≤ α ≤ 1 / 2`. For all `C'` and `m` there is a constant `C` such that for all integers `t ≥ 1` and
all real numbers `n ≥ t / p + C t ^ α` one has `n ≥ m` and `t < p n - C' n ^ α`. -/
theorem exists_forall_lt_sub_rpow {p α : ℝ} (hp : 0 < p) (hα : 0 ≤ α) (hα' : α ≤ 1 / 2)
    (C' m : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℕ) (n : ℝ), 1 ≤ t → t / p + C * (t : ℝ) ^ α ≤ n →
      m ≤ n ∧ t < p * n - C' * n ^ α := by
  set D := |C'| with hD
  have hD0 : 0 ≤ D := abs_nonneg _
  set b := (1 / p) ^ α with hb
  have hb0 : 0 ≤ b := by positivity
  refine ⟨|m| + (2 * D * b / p + 1) + (2 * D / p) ^ 2, by positivity, fun t n ht hn => ?_⟩
  set C := |m| + (2 * D * b / p + 1) + (2 * D / p) ^ 2 with hC
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ha : 0 ≤ 2 * D * b / p := by positivity
  have hm := abs_nonneg m
  have hs := sq_nonneg (2 * D / p)
  set τ := (t : ℝ) ^ α with hτ
  have hτ1 : 1 ≤ τ := Real.one_le_rpow ht1 hα
  set y := n - t / p with hy
  have hyC : C * τ ≤ y := by rw [hy]; linarith
  have hC0 : 0 ≤ C := by positivity
  have hyC' : C ≤ y := (le_mul_of_one_le_right hC0 hτ1).trans hyC
  have hy1 : 1 ≤ y := by linarith
  have htp : 0 ≤ (t : ℝ) / p := by positivity
  refine ⟨by linarith [le_abs_self m], ?_⟩
  -- the two parts of `n ^ α`
  have h1 : n ^ α ≤ b * τ + √y := by
    have h2 : n = t / p + y := by rw [hy]; ring
    rw [h2]
    refine (Real.rpow_add_le_add_rpow htp (by linarith) hα (by linarith)).trans ?_
    refine add_le_add (le_of_eq ?_) ?_
    · rw [hb, hτ, ← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      ring
    · rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hy1 hα'
  have h3 : C' * n ^ α ≤ D * (b * τ + √y) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C')
      (Real.rpow_nonneg (by linarith) _)).trans (mul_le_mul_of_nonneg_left h1 hD0)
  have h4 : D * √y ≤ p * y / 2 := by
    have h5 : 2 * D / p ≤ √y := Real.le_sqrt_of_sq_le (by linarith)
    rw [div_le_iff₀ hp] at h5
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ y), Real.sqrt_nonneg y]
  have h6 : D * (b * τ) < p * y / 2 := by
    have h7 : (2 * D * b / p + 1) * τ ≤ y :=
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hyC
    have h8 : p * ((2 * D * b / p + 1) * τ) = 2 * (D * (b * τ)) + p * τ := by
      field_simp
    nlinarith [mul_le_mul_of_nonneg_left h7 hp.le]
  have h9 : p * n = t + p * y := by
    rw [hy]
    field_simp
    ring
  rw [h9]
  linarith

end TopComb.TolerantTverberg
