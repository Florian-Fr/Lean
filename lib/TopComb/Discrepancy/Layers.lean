module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import TopComb.Discrepancy.Rounding

/-!
# Balanced assignments that realize prescribed partial assignments

Letters of a finite alphabet `A` are assigned to `n` sites. For every test `g` there are rows
`I g a` of hits, a set `Q g` of sites where hits are more likely, and a family `W g` of partial
assignments with disjoint supports of bounded size. If the rows satisfy the packing condition with
the marked sets `Q g ∪ ⋃ supports`, then some assignment has at least `p n - O(ρ_n)` hits and
realized partial assignments together, for every test
(`TopComb.Discrepancy.exists_forall_le_card_hits_add_card_realizes`).

The proof has two parts.

* The sites are distributed over `K` layers such that for every test a fixed part of the partial
  assignments has at most one site in every layer, up to a term `log (2 |G|)`
  (`exists_layers`). This is a count of all distributions with exponential weights; for disjoint
  supports the sum of a product is estimated factor by factor (`sum_prod_le_of_disjoint`).
* The letters are chosen layer by layer by the rounding lemma
  (`exists_rounding_of_packingCond`). The number that is controlled is the
  expected number of hits and realized partial assignments if the letters on the remaining layers
  are random. It is written as an explicit sum (`potential`).

Source: M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with tolerance*,
arXiv:2612.30206, Lemma 3.3.
-/

@[expose] public section

open Finset

namespace TopComb.Discrepancy

/-! ### Sums over all maps for disjoint supports -/

section Disjoint

variable {S T ι : Type*} [Fintype S] [DecidableEq S] [Fintype T]

/-- Two functions of a random map that depend on disjoint sets of sites are independent. -/
private theorem card_mul_sum_mul (G H : (S → T) → ℝ) {A B : Finset S} (hAB : Disjoint A B)
    (hG : ∀ l m : S → T, (∀ s ∈ A, l s = m s) → G l = G m)
    (hH : ∀ l m : S → T, (∀ s ∈ B, l s = m s) → H l = H m) :
    (Fintype.card (S → T) : ℝ) * ∑ l, G l * H l = (∑ l, G l) * ∑ l, H l := by
  let e : (S → T) × (S → T) → (S → T) × (S → T) := fun p =>
    (A.piecewise p.1 p.2, A.piecewise p.2 p.1)
  have he : Function.Involutive e := by
    rintro ⟨l, m⟩
    refine Prod.ext (funext fun s => ?_) (funext fun s => ?_) <;>
      by_cases hs : s ∈ A <;> simp [e, hs]
  calc (Fintype.card (S → T) : ℝ) * ∑ l, G l * H l
      = ∑ p : (S → T) × (S → T), G p.1 * H p.1 := by
        rw [Fintype.sum_prod_type]
        simp [mul_sum]
    _ = ∑ p : (S → T) × (S → T), G (e p).1 * H (e p).1 :=
        (Fintype.sum_equiv he.toPerm _ _ fun _ => rfl).symm
    _ = ∑ p : (S → T) × (S → T), G p.1 * H p.2 := by
        refine sum_congr rfl fun p _ => ?_
        rw [hG (e p).1 p.1 fun s hs => by simp [e, hs],
          hH (e p).1 p.2 fun s hs => by simp [e, disjoint_right.1 hAB hs]]
    _ = _ := by rw [Fintype.sum_prod_type, sum_mul_sum]

/-- The sum over all maps `l : S → T` of a product of nonnegative functions that depend on pairwise
disjoint sets of sites, if every function has mean at most `m`. -/
theorem sum_prod_le_of_disjoint [Nonempty T] (W : Finset ι) (F : ι → (S → T) → ℝ)
    (D : ι → Finset S) (hF : ∀ i l, 0 ≤ F i l)
    (hFD : ∀ i, ∀ l m : S → T, (∀ s ∈ D i, l s = m s) → F i l = F i m)
    (hD : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → Disjoint (D i) (D j)) {m : ℝ} (hm : 0 ≤ m)
    (hFm : ∀ i ∈ W, ∑ l, F i l ≤ Fintype.card (S → T) * m) :
    ∑ l, ∏ i ∈ W, F i l ≤ Fintype.card (S → T) * m ^ #W := by
  classical
  have hN : (0 : ℝ) < Fintype.card (S → T) := by exact_mod_cast Fintype.card_pos
  induction W using Finset.induction_on with
  | empty => simp
  | insert i W hi ih =>
    have h1 := card_mul_sum_mul (F i) (fun l => ∏ j ∈ W, F j l) (A := D i) (B := W.biUnion D)
      ((disjoint_biUnion_right _ _ _).2 fun j hj => hD i (mem_insert_self _ _) j
        (mem_insert_of_mem hj) fun h => hi (h ▸ hj)) (hFD i)
      fun l m' hlm => prod_congr rfl fun j hj => hFD j _ _ fun s hs =>
        hlm s (mem_biUnion.2 ⟨j, hj, hs⟩)
    have h2 := ih (fun a ha b hb => hD a (mem_insert_of_mem ha) b (mem_insert_of_mem hb))
      fun a ha => hFm a (mem_insert_of_mem ha)
    have h3 := hFm i (mem_insert_self _ _)
    simp_rw [prod_insert hi]
    refine le_of_mul_le_mul_left ?_ hN
    rw [h1, card_insert_of_notMem hi]
    calc _ ≤ (Fintype.card (S → T) * m) * (Fintype.card (S → T) * m ^ #W) :=
          mul_le_mul h3 h2 (sum_nonneg fun l _ => prod_nonneg fun j _ => hF j l) (by positivity)
      _ = _ := by ring

/-- At least the part `K^(-K)` of all maps `S → Fin K` is injective on a given set of at most `K`
sites. -/
private theorem card_le_mul_card_injOn {K : ℕ} {D : Finset S} (hD : #D ≤ K) :
    open Classical in
    Fintype.card (S → Fin K) ≤ #{l : S → Fin K | Set.InjOn l D} * K ^ K := by
  classical
  obtain ⟨e⟩ : Nonempty (D ↪ Fin K) := Function.Embedding.nonempty_of_card_le (by simpa using hD)
  let f : (S → Fin K) → {l : S → Fin K // Set.InjOn l D} × (D → Fin K) := fun l =>
    (⟨fun s => if h : s ∈ D then e ⟨s, h⟩ else l s, fun s hs t ht hst => by
      simpa [mem_coe.1 hs, mem_coe.1 ht] using hst⟩, fun s => l s)
  have hf : f.Injective := by
    intro l m hlm
    simp only [f, Prod.mk.injEq] at hlm
    funext s
    by_cases hs : s ∈ D
    · exact congrFun hlm.2 ⟨s, hs⟩
    · simpa [hs] using congrFun (congrArg Subtype.val hlm.1) s
  refine (Fintype.card_le_of_injective f hf).trans ?_
  rw [Fintype.card_prod, Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe]
  rcases K.eq_zero_or_pos with rfl | hK
  · obtain rfl : D = ∅ := by simpa using hD
    simp
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hK hD)

open Classical in
/-- **Layers.** For every `g` let `W g` be a set of indices with pairwise disjoint sets `D g w` of
at most `K` sites. Then the sites can be distributed over `K` layers such that for every `g` at
least `K^(-K) / 2 |W g| - log (2 |G|)` of the sets `D g w` have their sites in distinct layers. -/
theorem exists_layers {G : Type*} [Fintype G] {K : ℕ} (hK : 1 ≤ K) (W : G → Finset ι)
    (D : ι → Finset S) (hDK : ∀ g, ∀ w ∈ W g, #(D w) ≤ K)
    (hD : ∀ g, ∀ w ∈ W g, ∀ w' ∈ W g, w ≠ w' → Disjoint (D w) (D w')) :
    ∃ l : S → Fin K, ∀ g, ((K : ℝ) ^ K)⁻¹ / 2 * #(W g) - Real.log (2 * Fintype.card G) ≤
      #{w ∈ W g | Set.InjOn l (D w)} := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hK0 : (0 : ℝ) < (K : ℝ) ^ K := by positivity
  have hK1 : (1 : ℝ) ≤ (K : ℝ) ^ K := one_le_pow₀ (by exact_mod_cast hK)
  set c : ℝ := ((K : ℝ) ^ K)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ hK1
  set N : ℝ := (Fintype.card (S → Fin K) : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  rcases isEmpty_or_nonempty G with hG | hG
  · exact ⟨Classical.arbitrary _, fun g => hG.elim g⟩
  have hG0 : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  by_contra! hcon
  let F : ι → (S → Fin K) → ℝ := fun w l => if Set.InjOn l (D w) then Real.exp (-1) else 1
  have he : Real.exp (-1) ≤ 1 / 2 := by
    have := Real.exp_neg_one_lt_d9
    linarith
  have hFsum : ∀ g, ∀ w ∈ W g, ∑ l, F w l ≤ N * (1 - c / 2) := by
    intro g w hw
    have h1 : N * c ≤ #{l : S → Fin K | Set.InjOn l (D w)} := by
      rw [hc, ← div_eq_mul_inv, div_le_iff₀ hK0, hN]
      exact_mod_cast card_le_mul_card_injOn (hDK g w hw)
    have h2 : ∀ l, F w l ≤ 1 - 1 / 2 * if Set.InjOn l (D w) then 1 else 0 := fun l => by
      simp only [F]
      split_ifs <;> linarith
    refine (sum_le_sum fun l _ => h2 l).trans ?_
    rw [sum_sub_distrib, ← mul_sum, sum_boole]
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
    linarith
  have hprod : ∀ g l, ∏ w ∈ W g, F w l = Real.exp (-#{w ∈ W g | Set.InjOn l (D w)}) := by
    intro g l
    simp only [F]
    rw [prod_ite]
    simp [← Real.exp_nat_mul]
  have h1 : ∀ g, ∑ l, ∏ w ∈ W g, F w l ≤ N * Real.exp (-(c / 2 * #(W g))) := by
    intro g
    refine (sum_prod_le_of_disjoint (W g) F D (fun w l => ?_) (fun w l m hlm => ?_) (hD g)
      (m := 1 - c / 2) (by linarith) (hFsum g)).trans ?_
    · simp only [F]
      split_ifs <;> positivity
    · simp only [F, show Set.InjOn l (D w) ↔ Set.InjOn m (D w) from Set.EqOn.injOn_iff hlm]
    · gcongr
      calc (1 - c / 2) ^ #(W g) ≤ Real.exp (-(c / 2)) ^ #(W g) :=
            pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) _
        _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
  have h2 : ∀ l : S → Fin K, 1 ≤ ∑ g, Real.exp (c / 2 * #(W g) -
      Real.log (2 * Fintype.card G)) * ∏ w ∈ W g, F w l := by
    intro l
    obtain ⟨g, hg⟩ := hcon l
    refine le_trans ?_ (single_le_sum (f := fun g => Real.exp (c / 2 * #(W g) -
      Real.log (2 * Fintype.card G)) * ∏ w ∈ W g, F w l) (fun g _ => ?_) (mem_univ g))
    · rw [hprod, ← Real.exp_add, Real.one_le_exp_iff]
      linarith
    · rw [hprod]
      positivity
  have h3 : N ≤ N / 2 := by
    calc N = ∑ _l : S → Fin K, (1 : ℝ) := by simp [hN]
      _ ≤ _ := sum_le_sum fun l _ => h2 l
      _ = ∑ g, Real.exp (c / 2 * #(W g) - Real.log (2 * Fintype.card G)) *
          ∑ l, ∏ w ∈ W g, F w l := by
        rw [sum_comm]
        simp_rw [mul_sum]
      _ ≤ ∑ g : G, Real.exp (c / 2 * #(W g) - Real.log (2 * Fintype.card G)) *
          (N * Real.exp (-(c / 2 * #(W g)))) := by
        gcongr with g _
        exact h1 g
      _ = ∑ _g : G, N * (2 * Fintype.card G : ℝ)⁻¹ := by
        refine sum_congr rfl fun g _ => ?_
        rw [mul_left_comm, ← Real.exp_add, show c / 2 * #(W g) - Real.log (2 * Fintype.card G) +
          -(c / 2 * #(W g)) = -Real.log (2 * Fintype.card G) by ring, Real.exp_neg,
          Real.exp_log (by positivity)]
      _ = N / 2 := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        field_simp
  linarith

end Disjoint

/-! ### The conditional expectation -/

section Potential

variable {S A : Type} [Fintype S] [Fintype A] {K : ℕ}

omit [Fintype A] in
private theorem mem_assigned_iff {w : S → Option A} {s : S} :
    s ∈ assigned w ↔ ∃ a, w s = some a := by
  simp [assigned, Option.isSome_iff_exists]

open Classical in
/-- The probability that `w` is realized if the letters on the layers below `i` are those of `χ`,
the layers from `j` on are random, and the layers between are ignored. -/
private noncomputable def value (l : S → Fin K) (i j : ℕ) (χ : S → A) (w : S → Option A) : ℝ :=
  if ∀ s a, w s = some a → (l s : ℕ) < i → χ s = a then
    (1 / Fintype.card A : ℝ) ^ #{s ∈ assigned w | j ≤ (l s : ℕ)} else 0

private theorem value_nonneg (l : S → Fin K) (i j : ℕ) (χ : S → A) (w : S → Option A) :
    0 ≤ value l i j χ w := by
  unfold value
  split_ifs <;> positivity

private theorem value_le_one (l : S → Fin K) (i j : ℕ) (χ : S → A) (w : S → Option A) :
    value l i j χ w ≤ 1 := by
  unfold value
  split_ifs
  · refine pow_le_one₀ (by positivity) ?_
    rw [one_div]
    exact Nat.cast_inv_le_one _
  · exact zero_le_one

open Classical in
/-- The change of the conditional expectation for one partial assignment with at most one site in
the layer `j`, if the letters `ψ` are chosen on this layer. -/
private theorem value_step [Nonempty A] {l : S → Fin K} {w : S → Option A}
    (hl : Set.InjOn l (assigned w)) (j : ℕ) (χ ψ : S → A) :
    value l (j + 1) (j + 1) (fun s => if (l s : ℕ) = j then ψ s else χ s) w - value l j j χ w =
      ∑ s with (l s : ℕ) = j, ((if w s = some (ψ s) then value l j (j + 1) χ w else 0) -
        (1 / Fintype.card A : ℝ) * ∑ a, if w s = some a then value l j (j + 1) χ w else 0) := by
  have hA : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  by_cases h : ∃ s ∈ assigned w, (l s : ℕ) = j
  · obtain ⟨s₀, hs₀, hj⟩ := h
    obtain ⟨a₀, ha₀⟩ := mem_assigned_iff.1 hs₀
    have huniq : ∀ s, (l s : ℕ) = j → s ≠ s₀ → w s = none := by
      intro s hs hne
      by_contra hw
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hw
      exact hne (hl (mem_assigned_iff.2 ⟨a, ha⟩) hs₀ (Fin.ext (hs.trans hj.symm)))
    rw [sum_eq_single s₀ (fun s hs hne => by
      simp [huniq s (mem_filter.1 hs).2 hne]) (fun h0 => absurd (by simp [hj]) h0)]
    have h1 : (∑ a, if w s₀ = some a then value l j (j + 1) χ w else 0) =
        value l j (j + 1) χ w := by
      simp [ha₀]
    have h2 : value l j j χ w = (1 / Fintype.card A : ℝ) * value l j (j + 1) χ w := by
      have h3 : #{s ∈ assigned w | j ≤ (l s : ℕ)} =
          #{s ∈ assigned w | j + 1 ≤ (l s : ℕ)} + 1 := by
        rw [← card_insert_of_notMem (a := s₀) (by simp [hj])]
        congr 1
        ext s
        simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨hs, hjs⟩
          rcases hjs.eq_or_lt with h4 | h4
          · exact Or.inl (hl hs hs₀ (Fin.ext (h4.symm.trans hj.symm)))
          · exact Or.inr ⟨hs, h4⟩
        · rintro (rfl | ⟨hs, hjs⟩)
          · exact ⟨hs₀, hj.ge⟩
          · exact ⟨hs, by omega⟩
      unfold value
      rw [h3, pow_succ]
      split_ifs <;> ring
    have h5 : value l (j + 1) (j + 1) (fun s => if (l s : ℕ) = j then ψ s else χ s) w =
        if w s₀ = some (ψ s₀) then value l j (j + 1) χ w else 0 := by
      have h6 : (∀ s a, w s = some a → (l s : ℕ) < j + 1 →
          (if (l s : ℕ) = j then ψ s else χ s) = a) ↔ w s₀ = some (ψ s₀) ∧
            ∀ s a, w s = some a → (l s : ℕ) < j → χ s = a := by
        constructor
        · intro h
          refine ⟨?_, fun s a hs hsj => ?_⟩
          · have := h s₀ a₀ ha₀ (by omega)
            rw [ha₀, ← this, ite_eq_left hj]
          · simpa [hsj.ne] using h s a hs (by omega)
        · rintro ⟨h7, h8⟩ s a hs hsj
          by_cases hs' : (l s : ℕ) = j
          · have h9 : s = s₀ := by
              by_contra hne
              simp [huniq s hs' hne] at hs
            subst h9
            rw [ite_eq_left hs']
            exact Option.some.inj (h7.symm.trans hs)
          · rw [ite_eq_right hs']
            exact h8 s a hs (by omega)
      unfold value
      simp only [h6]
      by_cases h7 : w s₀ = some (ψ s₀) <;> simp [h7]
    rw [h1, h2, h5]
  · push Not at h
    have h0 : ∀ s, (l s : ℕ) = j → w s = none := by
      intro s hs
      by_contra hw
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hw
      exact h s (mem_assigned_iff.2 ⟨a, ha⟩) hs
    rw [sum_eq_zero fun s hs => by simp [h0 s (mem_filter.1 hs).2]]
    have h1 : {s ∈ assigned w | j ≤ (l s : ℕ)} = {s ∈ assigned w | j + 1 ≤ (l s : ℕ)} :=
      filter_congr fun s hs => ⟨fun h2 => lt_of_le_of_ne h2 (h s hs).symm, fun h2 => by omega⟩
    have h2 : (∀ s a, w s = some a → (l s : ℕ) < j + 1 →
        (if (l s : ℕ) = j then ψ s else χ s) = a) ↔
          ∀ s a, w s = some a → (l s : ℕ) < j → χ s = a := by
      refine forall₂_congr fun s a => forall_congr' fun hs => ?_
      have h3 := h s (mem_assigned_iff.2 ⟨a, hs⟩)
      rw [ite_eq_right h3]
      exact imp_congr_left ⟨fun h4 => by omega, fun h4 => by omega⟩
    unfold value
    simp only [h1, h2, sub_self]

open Classical in
/-- The conditional expectation of the number of hits and of realized members of `W`, if the letters
on the layers below `j` are those of `χ` and the others are random. -/
private noncomputable def potential (I : A → S → Bool) (W : Finset (S → Option A)) (l : S → Fin K)
    (j : ℕ) (χ : S → A) : ℝ :=
  ∑ s, (if (l s : ℕ) < j then (if I (χ s) s then 1 else 0) else
    (1 / Fintype.card A : ℝ) * ∑ a, if I a s then 1 else 0) + ∑ w ∈ W, value l j j χ w

open Classical in
/-- The corrections of the rows on the layer `j`. -/
private noncomputable def correction (W : Finset (S → Option A)) (l : S → Fin K) (j : ℕ)
    (χ : S → A) (a : A) (s : S) : ℝ :=
  ∑ w ∈ W, if w s = some a then value l j (j + 1) χ w else 0

open Classical in
private theorem correction_mem {W : Finset (S → Option A)}
    (hW : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → Disjoint (assigned w) (assigned w')) (l : S → Fin K) (j : ℕ)
    (χ : S → A) (a : A) (s : S) : 0 ≤ correction W l j χ a s ∧ correction W l j χ a s ≤ 1 ∧
      (s ∉ W.biUnion assigned → correction W l j χ a s = 0) := by
  unfold correction
  refine ⟨sum_nonneg fun w _ => ?_, ?_, fun hs => sum_eq_zero fun w hw => ?_⟩
  · split_ifs
    · exact value_nonneg _ _ _ _ _
    · exact le_rfl
  · rw [← sum_filter]
    have h1 : #{w ∈ W | w s = some a} ≤ 1 := by
      refine card_le_one.2 fun w hw w' hw' => ?_
      rw [mem_filter] at hw hw'
      by_contra hne
      exact disjoint_left.1 (hW w hw.1 w' hw'.1 hne) (mem_assigned_iff.2 ⟨a, hw.2⟩)
        (mem_assigned_iff.2 ⟨a, hw'.2⟩)
    calc _ ≤ ∑ w ∈ W with w s = some a, (1 : ℝ) := sum_le_sum fun w _ => value_le_one _ _ _ _ _
      _ ≤ 1 := by simpa using h1
  · refine ite_eq_right fun h => hs (mem_biUnion.2 ⟨w, hw, mem_assigned_iff.2 ⟨a, h⟩⟩)

open Classical in
/-- The choice of the letters `ψ` on the layer `j` changes the conditional expectation by the
deviation of the sums of the corrected rows from their means. -/
private theorem potential_step [Nonempty A] (I : A → S → Bool) {W : Finset (S → Option A)}
    {l : S → Fin K} (hl : ∀ w ∈ W, Set.InjOn l (assigned w)) (j : ℕ) (χ ψ : S → A) :
    potential I W l (j + 1) (fun s => if (l s : ℕ) = j then ψ s else χ s) - potential I W l j χ =
      ∑ b, (∑ s ∈ ({s | (l s : ℕ) = j} : Finset S) with ψ s = b,
          ((if I b s then 1 else 0) + correction W l j χ b s) -
        (1 / Fintype.card A : ℝ) * ∑ s with (l s : ℕ) = j,
          ((if I b s then 1 else 0) + correction W l j χ b s)) := by
  have h1 : ∀ R : A → S → ℝ, ∑ b, (∑ s ∈ ({s | (l s : ℕ) = j} : Finset S) with ψ s = b, R b s -
      (1 / Fintype.card A : ℝ) * ∑ s with (l s : ℕ) = j, R b s) =
      ∑ s with (l s : ℕ) = j, (R (ψ s) s - (1 / Fintype.card A : ℝ) * ∑ a, R a s) := by
    intro R
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_comm (s := univ)]
    congr 1
    rw [← sum_fiberwise_of_maps_to (g := ψ) (t := univ) fun _ _ => mem_univ _]
    refine sum_congr rfl fun b _ => sum_congr rfl fun s hs => ?_
    rw [(mem_filter.1 hs).2]
  have h2 : ∑ s, (if (l s : ℕ) < j + 1 then
        (if I (if (l s : ℕ) = j then ψ s else χ s) s then (1 : ℝ) else 0) else
        (1 / Fintype.card A : ℝ) * ∑ a, if I a s then 1 else 0) -
      ∑ s, (if (l s : ℕ) < j then (if I (χ s) s then (1 : ℝ) else 0) else
        (1 / Fintype.card A : ℝ) * ∑ a, if I a s then 1 else 0) =
      ∑ s with (l s : ℕ) = j, ((if I (ψ s) s then (1 : ℝ) else 0) -
        (1 / Fintype.card A : ℝ) * ∑ a, if I a s then 1 else 0) := by
    rw [← sum_sub_distrib, sum_filter]
    refine sum_congr rfl fun s _ => ?_
    rcases lt_trichotomy (l s : ℕ) j with h | h | h
    · simp [h, h.ne, h.trans (Nat.lt_succ_self j)]
    · simp [h]
    · simp [h.not_gt, h.ne', show ¬ (l s : ℕ) < j + 1 by omega]
  have h3 : ∑ w ∈ W, value l (j + 1) (j + 1) (fun s => if (l s : ℕ) = j then ψ s else χ s) w -
      ∑ w ∈ W, value l j j χ w = ∑ s with (l s : ℕ) = j, (correction W l j χ (ψ s) s -
        (1 / Fintype.card A : ℝ) * ∑ a, correction W l j χ a s) := by
    rw [← sum_sub_distrib, sum_congr rfl fun w hw => value_step (hl w hw) j χ ψ, sum_comm]
    refine sum_congr rfl fun s _ => ?_
    unfold correction
    rw [sum_sub_distrib, ← mul_sum, sum_comm (s := W)]
  rw [h1 fun b s => (if I b s then 1 else 0) + correction W l j χ b s]
  unfold potential
  rw [add_sub_add_comm, h2, h3, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_add_distrib]
  ring

open Classical in
/-- After the last layer the conditional expectation is the number itself. -/
private theorem potential_last (I : A → S → Bool) (W : Finset (S → Option A)) (l : S → Fin K)
    (χ : S → A) : potential I W l K χ = #{s | I (χ s) s} + #{w ∈ W | Realizes χ w} := by
  unfold potential value Realizes
  congr 1
  · simp
  · rw [card_filter]
    push_cast
    refine sum_congr rfl fun w _ => ?_
    have h1 : #{s ∈ assigned w | K ≤ (l s : ℕ)} = 0 := by simp
    simp [h1]

open Classical in
/-- The expected number of hits and realized partial assignments for random letters. -/
private theorem le_potential_zero [Nonempty A] {I : A → S → Bool} {W : Finset (S → Option A)}
    (l : S → Fin K) (χ : S → A) {p ε : ℝ} {Q : Finset S}
    (hp : ∀ s, p * Fintype.card A ≤ #{a | I a s})
    (hQ : ∀ s ∈ Q, (p + ε) * Fintype.card A ≤ #{a | I a s}) (hW : ∀ w ∈ W, #(assigned w) ≤ K) :
    p * Fintype.card S + ε * #Q + (1 / Fintype.card A : ℝ) ^ K * #W ≤ potential I W l 0 χ := by
  have hA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  unfold potential
  refine add_le_add ?_ ?_
  · calc p * Fintype.card S + ε * #Q = ∑ s, (p + if s ∈ Q then ε else 0) := by
          rw [sum_add_distrib, sum_ite_mem]
          simp [mul_comm]
      _ ≤ _ := by
          refine sum_le_sum fun s _ => ?_
          simp only [Nat.not_lt_zero, ite_false, sum_boole]
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hA]
          split_ifs with hs
          · exact hQ s hs
          · simpa using hp s
  · rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun w hw => ?_
    unfold value
    simp only [Nat.not_lt_zero, false_imp_iff, implies_true, ite_true, Nat.zero_le, filter_true]
    refine pow_le_pow_of_le_one (by positivity) ?_ (hW w hw)
    rw [one_div]
    exact Nat.cast_inv_le_one _

end Potential

/-! ### The lemma -/

private theorem log_sq_le_rho {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    Real.log (Real.exp 1 * n) ^ 2 ≤ 192 * rho k n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk1 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h0 : 0 ≤ Real.log (Real.exp 1 * n) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le he hn1)
  have h1 := Real.log_le_rpow_div (x := Real.exp 1 * n) (by positivity) (ε := 1 / 8) (by norm_num)
  have h2 : (Real.exp 1 * n) ^ (1 / 4 : ℝ) ≤ 3 * rho k n := by
    rw [Real.mul_rpow (by positivity) (by positivity)]
    refine mul_le_mul ?_ ?_ (by positivity) (by norm_num)
    · calc Real.exp 1 ^ (1 / 4 : ℝ) ≤ Real.exp 1 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le he (by norm_num)
        _ ≤ 3 := by
            rw [Real.rpow_one]
            linarith [Real.exp_one_lt_d9]
    · refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
      have : 1 / (2 * (k : ℝ)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
  calc _ ≤ ((Real.exp 1 * n) ^ (1 / 8 : ℝ) / (1 / 8)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = 64 * (Real.exp 1 * n) ^ (1 / 4 : ℝ) := by
        rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
        ring
    _ ≤ _ := by linarith

private theorem le_rho_pow_four {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) : (n : ℝ) ≤ rho k n ^ 4 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk1 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  unfold rho
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  refine Real.self_le_rpow_of_one_le hn1 ?_
  have : 1 / (2 * (k : ℝ)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  push_cast
  linarith

open Classical in
/-- **Lemma 3.3 of arXiv:2612.30206.** Let every site have at least `p r` letters that are hits for
`g`, and at least `(p + ε) r` at the sites of `Q g`, let the members of `W g` have pairwise disjoint
nonempty supports of at most `K` sites, and let the rows satisfy the packing condition for the
marked sets `Q g ∪ ⋃ supports`. Then some assignment `χ` has at least `p n - C' ρ_n` hits and
realized members of `W g` together, for every `g`. -/
theorem exists_forall_le_card_hits_add_card_realizes
    (r k E K : ℕ) (hr : 1 ≤ r) (hk : 2 ≤ k) (hK : 1 ≤ K) (c₀ C η p ε : ℝ)
    (hη : 0 < η) (hε : 0 < ε) : ∃ C' : ℝ, 0 < C' ∧
    ∀ (S G A : Type) [Fintype S] [Fintype G] [Fintype A]
      (I : G → A → S → Bool) (Q : G → Finset S) (W : G → Finset (S → Option A)),
      0 < Fintype.card S → Fintype.card A = r →
      Real.log (2 * Fintype.card G) ≤ c₀ * Real.log (Real.exp 1 * Fintype.card S) ^ 2 →
      (∀ g s, p * r ≤ #{a | I g a s}) → (∀ g, ∀ s ∈ Q g, (p + ε) * r ≤ #{a | I g a s}) →
      (∀ g, ∀ w ∈ W g, (assigned w).Nonempty ∧ #(assigned w) ≤ K) →
      (∀ g, ∀ w ∈ W g, ∀ w' ∈ W g, w ≠ w' → Disjoint (assigned w) (assigned w')) →
      PackingCond k E C η I (fun g => Q g ∪ (W g).biUnion assigned) →
      ∃ χ : S → A, ∀ g, p * Fintype.card S - C' * rho k (Fintype.card S) ≤
        #{s | I g (χ s) s} + #{w ∈ W g | Realizes χ w} := by
  obtain ⟨D, hD, H⟩ := exists_rounding_of_packingCond r k E hr hk c₀ C η hη
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  -- the constants
  set β : ℝ := (1 / r : ℝ) ^ K with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : β ≤ 1 := pow_le_one₀ (by positivity) (by rw [one_div]; exact Nat.cast_inv_le_one _)
  set κ : ℝ := ((K : ℝ) ^ K)⁻¹ / 2 with hκ
  have hκ0 : 0 < κ := by positivity
  set c₁ : ℝ := min ε (β * κ / K) with hc₁
  have hc₁0 : 0 < c₁ := lt_min hε (by positivity)
  set D' : ℝ := K * (r * D) with hD'
  have hD'0 : 0 < D' := by positivity
  set R : ℝ := (D' / c₁) ^ 2 with hR
  refine ⟨D' + 192 * |c₀| + R ^ 4, by positivity, ?_⟩
  intro S G A _ _ _ I Q W hS hA hG hp hQ hWK hWd hpack
  set n := Fintype.card S with hn
  have hn1 : 1 ≤ n := hS
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hA' : Nonempty A := Fintype.card_pos_iff.1 (by omega)
  have hS' : Nonempty S := Fintype.card_pos_iff.1 hS
  set ρ := rho k n with hρ
  have hρ1 : 1 ≤ ρ := by
    refine Real.one_le_rpow hn1' ?_
    have h1 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have : 1 / (2 * (k : ℝ)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  rcases isEmpty_or_nonempty G with hGe | ⟨⟨g₀⟩⟩
  · exact ⟨fun _ => Classical.arbitrary A, fun g => hGe.elim g⟩
  have hp1 : p ≤ 1 := by
    have h1 := hp g₀ (Classical.arbitrary S)
    have h2 : (#{a | I g₀ a (Classical.arbitrary S)} : ℝ) ≤ r := by
      rw [← hA]
      exact_mod_cast card_le_univ _
    nlinarith
  rcases lt_or_ge ρ R with hsmall | hlarge
  · -- small `n`
    refine ⟨fun _ => Classical.arbitrary A, fun g => ?_⟩
    have h1 : (n : ℝ) ≤ R ^ 4 := (le_rho_pow_four hk hn1).trans
      (pow_le_pow_left₀ (by linarith) hsmall.le 4)
    have h2 : p * n ≤ 1 * n := by gcongr
    have h3 : R ^ 4 * 1 ≤ R ^ 4 * ρ := by gcongr
    have h4 : 0 ≤ (D' + 192 * |c₀|) * ρ := by positivity
    have h5 : (0 : ℝ) ≤ #{s | I g (Classical.arbitrary A) s} +
      #{w ∈ W g | Realizes (fun _ => Classical.arbitrary A) w} := by positivity
    linarith
  -- the layers
  obtain ⟨l, hl⟩ := exists_layers hK W assigned (fun g w hw => (hWK g w hw).2) hWd
  let W' : G → Finset (S → Option A) := fun g => {w ∈ W g | Set.InjOn l (assigned w)}
  have hW'W : ∀ g, W' g ⊆ W g := fun g => filter_subset _ _
  have hW'l : ∀ g, ∀ w ∈ W' g, Set.InjOn l (assigned w) := fun g w hw => (mem_filter.1 hw).2
  let T : G → Finset S := fun g => Q g ∪ (W g).biUnion assigned
  -- one layer after the other
  have hstep : ∀ j : ℕ, ∃ χ : S → A, ∀ g, potential (I g) (W' g) l 0 (fun _ =>
      Classical.arbitrary A) - j * (r * (D * (ρ + #(T g) / √ρ))) ≤
        potential (I g) (W' g) l j χ := by
    intro j
    induction j with
    | zero => exact ⟨fun _ => Classical.arbitrary A, fun g => by simp⟩
    | succ j ih =>
      obtain ⟨χ, hχ⟩ := ih
      obtain ⟨ψ, hψ⟩ := H S G A I T hS hA hG hpack {s | (l s : ℕ) = j}
        (fun g => correction (W' g) l j χ) fun g a s => by
          obtain ⟨h1, h2, h3⟩ := correction_mem (W := W' g)
            (fun w hw w' hw' => hWd g w (hW'W g hw) w' (hW'W g hw')) l j χ a s
          exact ⟨h1, h2, fun hs => h3 fun hs' => hs (mem_union_right _
            (biUnion_subset_biUnion_of_subset_left _ (hW'W g) hs'))⟩
      refine ⟨fun s => if (l s : ℕ) = j then ψ s else χ s, fun g => ?_⟩
      have h1 := potential_step (I g) (hW'l g) j χ ψ
      have h2 : -(r * (D * (ρ + #(T g) / √ρ))) ≤
          potential (I g) (W' g) l (j + 1) (fun s => if (l s : ℕ) = j then ψ s else χ s) -
            potential (I g) (W' g) l j χ := by
        rw [h1]
        calc -(r * (D * (ρ + #(T g) / √ρ))) = ∑ _b : A, -(D * (ρ + #(T g) / √ρ)) := by
              rw [sum_const, card_univ, hA, nsmul_eq_mul]
              ring
          _ ≤ _ := sum_le_sum fun b _ => by
              have := (abs_le.1 (hψ g b b)).1
              rwa [hA]
      have h3 := hχ g
      push_cast
      linarith
  obtain ⟨χ, hχ⟩ := hstep K
  refine ⟨χ, fun g => ?_⟩
  have h1 := hχ g
  rw [potential_last] at h1
  have h2 := le_potential_zero (I := I g) (W := W' g) l (fun _ => Classical.arbitrary A)
    (p := p) (ε := ε) (Q := Q g) (by simpa only [hA] using hp g) (by simpa only [hA] using hQ g)
    fun w hw => (hWK g w (hW'W g hw)).2
  rw [hA, ← hβ] at h2
  have h3 : (#{w ∈ W' g | Realizes χ w} : ℝ) ≤ #{w ∈ W g | Realizes χ w} := by
    exact_mod_cast card_le_card (filter_subset_filter _ (hW'W g))
  have h4 : κ * #(W g) - Real.log (2 * Fintype.card G) ≤ #(W' g) := hl g
  have h5 : Real.log (2 * Fintype.card G) ≤ 192 * |c₀| * ρ := by
    calc _ ≤ _ := hG
      _ ≤ |c₀| * Real.log (Real.exp 1 * n) ^ 2 := by
          gcongr
          exact le_abs_self _
      _ ≤ |c₀| * (192 * ρ) := by
          gcongr
          exact log_sq_le_rho hk hn1
      _ = _ := by ring
  have h6 : β * (κ * #(W g)) - 192 * |c₀| * ρ ≤ β * #(W' g) := by
    have h7 : β * (κ * #(W g) - 192 * |c₀| * ρ) ≤ β * #(W' g) := by gcongr; linarith
    have h8 : β * (192 * |c₀| * ρ) ≤ 1 * (192 * |c₀| * ρ) := by gcongr
    linarith
  -- the gain on the marked sites
  have h9 : (#(T g) : ℝ) ≤ #(Q g) + K * #(W g) := by
    have h10 : #((W g).biUnion assigned) ≤ #(W g) * K :=
      card_biUnion_le_card_mul _ _ _ fun w hw => (hWK g w hw).2
    have h11 : #(T g) ≤ #(Q g) + #(W g) * K := (card_union_le _ _).trans (by omega)
    calc (#(T g) : ℝ) ≤ #(Q g) + #(W g) * K := by exact_mod_cast h11
      _ = _ := by ring
  have h12 : c₁ * #(T g) ≤ ε * #(Q g) + β * (κ * #(W g)) := by
    calc c₁ * #(T g) ≤ c₁ * (#(Q g) + K * #(W g)) := by gcongr
      _ = c₁ * #(Q g) + c₁ * (K * #(W g)) := by ring
      _ ≤ ε * #(Q g) + β * κ / K * (K * #(W g)) := by
          gcongr
          · exact min_le_left _ _
          · exact min_le_right _ _
      _ = _ := by field_simp
  have h13 : D' * (#(T g) / √ρ) ≤ c₁ * #(T g) := by
    have h14 : D' / c₁ ≤ √ρ := Real.le_sqrt_of_sq_le hlarge
    have h15 : D' ≤ c₁ * √ρ := by rwa [div_le_iff₀' hc₁0] at h14
    have h16 : 0 < √ρ := Real.sqrt_pos.2 (by linarith)
    rw [mul_div_assoc', div_le_iff₀ h16]
    calc D' * #(T g) ≤ c₁ * √ρ * #(T g) := by gcongr
      _ = _ := by ring
  have h17 : K * (r * (D * (ρ + #(T g) / √ρ))) = D' * ρ + D' * (#(T g) / √ρ) := by
    rw [hD']
    ring
  have h18 : 0 ≤ R ^ 4 * ρ := by positivity
  rw [h17] at h1
  linarith

end TopComb.Discrepancy
