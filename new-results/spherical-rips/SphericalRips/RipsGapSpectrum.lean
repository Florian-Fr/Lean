import SphericalRips.RipsGap
import SphericalRips.RipsCardinalEq

/-!
# The stationary spectrum of `S^n` up to `r*_n`

Manuscript, (MW3) ("the smallest positive stationary diameter is `ζ_n`", cited there from
Mémoli–Wang, Theorem 5.1) and Theorem `thm:gap`. We prove:

* `not_stationaryDiam_of_lt_zeta`: no diameter in `(0, ζ_n)` is stationary (Lemma `lem:norm`
  and Carathéodory: a balanced law needs a positive basis, hence diameter at least `ζ_n`);
* `stationary_zeta`: `ζ_n` is stationary, realized by the regular simplex, built as the iterated
  lift of the equilateral triangle (`simplexCfg`);
* `stationary_spectrum_upto_rStar`: for `n ≥ 2`, the stationary diameters of `S^n` in
  `(0, r*_n]` are exactly `ζ_n` and `r*_n`, given `PentagonBound n` (Theorem `thm:pent`,
  discharged by `pentagonBound`; unconditional form `stationary_spectrum` in `RipsFinal`).
  Stationarity is the stress form `StationaryDiam` (any labels).
-/

noncomputable section

open Finset Real
open scoped RealInnerProductSpace

namespace SphericalRips

/-! ## A balanced vector from a symmetric stress -/

/-- Summing the equilibrium equations of a symmetric stress gives `∑ hᵥ v = 0`, hence a
balanced vector with all coordinates positive on `S` (manuscript §`subsec:critical`). -/
theorem IsStressedSet.exists_bal_pos {m : ℕ} {S : Finset (Eu m)} {α : ℝ}
    (hS : IsStressedSet S α) (hα : α ≠ -1) :
    ∃ p, IsBal id S p ∧ ∀ v ∈ S, 0 < p v := by
  classical
  obtain ⟨⟨v₀, hv₀⟩, -, -, W, hW0, -, hWeq, hWdeg, hWsym⟩ := hS
  set h : Eu m → ℝ := fun v => ∑ u ∈ S, W v u with hh
  have hsum : ∑ v ∈ S, h v • v = 0 := by
    have e1 : ∑ v ∈ S, ∑ u ∈ S, W v u • u = ∑ u ∈ S, h u • u := by
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [hh, sum_smul]; exact sum_congr rfl fun v _ => by rw [hWsym]
    have e2 : ∑ v ∈ S, ∑ u ∈ S, W v u • u = (-α) • ∑ v ∈ S, h v • v := by
      rw [smul_sum]; exact sum_congr rfl fun v hv => by rw [hWeq v hv, smul_smul]
    rw [e1] at e2
    have : (1 + α) • ∑ v ∈ S, h v • v = 0 := by
      rw [add_smul, one_smul]; nth_rewrite 1 [e2]; rw [neg_smul]; exact neg_add_cancel _
    exact (smul_eq_zero.mp this).resolve_left (by intro e; apply hα; linarith)
  set H := ∑ v ∈ S, h v with hH
  have hHpos : 0 < H := lt_of_lt_of_le (hWdeg v₀ hv₀)
    (single_le_sum (fun v hv => (hWdeg v hv).le) hv₀)
  refine ⟨fun v => if v ∈ S then h v / H else 0, ⟨fun v => ?_, fun v hv => by simp [hv], ?_, ?_⟩,
    fun v hv => by simp only [hv, ↓reduceIte]; exact div_pos (hWdeg v hv) hHpos⟩
  · show 0 ≤ (if v ∈ S then h v / H else 0)
    split_ifs with hv
    · exact div_nonneg (hWdeg v hv).le hHpos.le
    · exact le_rfl
  · rw [sum_congr rfl (g := fun v => h v / H) fun v hv => by simp only [hv, ↓reduceIte],
      ← sum_div,
      div_self hHpos.ne']
  · simp only [id]
    rw [sum_congr rfl fun v hv => by
      simp only [hv, ↓reduceIte]; rw [div_eq_inv_mul, ← smul_smul],
      ← smul_sum, hsum, smul_zero]

/-! ## No stationary diameter below `ζ_n` -/

/-- **(MW3), second sentence**: no diameter in `(0, ζ_n)` is stationary on `S^n`. -/
theorem not_stationaryDiam_of_lt_zeta {n : ℕ} {D : ℝ} (h0 : 0 < D) (h1 : D < zeta n) :
    ¬ StationaryDiam n D := by
  classical
  rintro ⟨-, -, ι, _, x, hx, hb, w, hw, hw0⟩
  have hz : zeta n ≤ π := arccos_le_pi _
  have hcos : cos (zeta n) < cos D :=
    cos_lt_cos_of_nonneg_of_le_pi h0.le hz h1
  have hcz : cos (zeta n) = -1 / ((n : ℝ) + 1) := by
    rw [zeta, cos_arccos]
    · rw [le_div_iff₀ (by positivity)]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
    · rw [div_le_iff₀ (by positivity)]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  rw [hcz] at hcos
  have hα1 : -cos D ≠ -1 := by
    intro e
    have : cos D = 1 := by linarith
    have hD2 : D < 2 * π := by linarith [pi_pos]
    rw [cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) hD2] at this
    linarith
  have hS := isStressedSet_stressedSupport x hx hα1 hb hw hw0
  obtain ⟨p, hp, -⟩ := hS.exists_bal_pos hα1
  -- work with the nonnegative bound `α' = max α 0`
  set α' := max (-cos D) 0 with hα'
  have hα'0 : 0 ≤ α' := le_max_right _ _
  have hα'lt : α' * ((n : ℝ) + 1) < 1 := by
    rcases le_total (-cos D) 0 with h | h
    · rw [hα', max_eq_right h]; norm_num
    · rw [hα', max_eq_left h]
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp
        (show -cos D < 1 / ((n : ℝ) + 1) by
          rw [show 1 / ((n : ℝ) + 1) = -(-1 / ((n : ℝ) + 1)) by ring]; linarith)
      linarith
  obtain ⟨-, hunit, hpair, -⟩ := hS
  have hpair' : ∀ v ∈ stressedSupport x w, ∀ u ∈ stressedSupport x w, v ≠ u →
      -α' ≤ ⟪v, u⟫ := fun v hv u hu hvu =>
    le_trans (neg_le_neg (le_max_left _ _)) (hpair v hv u hu hvu)
  have hN : NoSmall id (stressedSupport x w) :=
    noSmall_of_pairBound hunit hα'0 (by push_cast; nlinarith) hpair'
  obtain ⟨q, hq⟩ := exists_vert hN hp
  -- `q` is a positive dependence on `n + 2` points: impossible below `ζ_n`
  set T := spt (stressedSupport x w) q with hT
  have hTS : T ⊆ stressedSupport x w := spt_subset q
  have hsumq : ∑ i : T, q i = 1 := by
    rw [sum_coe_sort T q, hT, spt, sum_filter_ne_zero, hq.1.2.2.1]
  have hsmul : ∑ i : T, q i • (i : Eu (n + 1)) = 0 := by
    rw [sum_coe_sort T (fun i => q i • i)]
    have := hq.1.2.2.2; simp only [id] at this; rw [← this]
    exact sum_subset hTS fun i _ hiT => by rw [hq.1.eq_zero_of_not_mem hiT, zero_smul]
  refine wsum_ne_zero (fun i : T => (i : Eu (n + 1))) (fun i => hunit i (hTS i.2)) hα'0 ?_
    (fun i j hij => hpair' i (hTS i.2) j (hTS j.2) (fun e => hij (Subtype.ext e)))
    (fun i => q i) (fun i => hq.1.1 i) hsumq hsmul
  rw [Fintype.card_coe, hq.2]; push_cast; linarith

/-! ## The regular simplex is stationary at `ζ_n` -/

/-- Index types: `Fin 3` for the triangle, one more apex label per lift. -/
def SIdx : ℕ → Type
  | 0 => Fin 3
  | k + 1 => Option (SIdx k)

instance instFintypeSIdx : (k : ℕ) → Fintype (SIdx k)
  | 0 => inferInstanceAs (Fintype (Fin 3))
  | k + 1 => @instFintypeOption _ (instFintypeSIdx k)

instance instNonemptySIdx : (k : ℕ) → Nonempty (SIdx k)
  | 0 => inferInstanceAs (Nonempty (Fin 3))
  | _ + 1 => ⟨none⟩

/-- The pair-bound parameters `1/(k+2)`. -/
def simpA (k : ℕ) : ℝ := 1 / ((k : ℝ) + 2)

/-- The regular simplex of `ℝ^{k+2}` as the `k`-fold lift of the equilateral triangle. -/
def simplexCfg : (k : ℕ) → SIdx k → Eu (k + 2)
  | 0 => poly 3
  | k + 1 => lift (simpA (k + 1)) (simplexCfg k)

theorem simpA_zero : simpA 0 = cos (π / 3) := by rw [simpA, cos_pi_div_three]; norm_num

theorem simpA_pos (k : ℕ) : 0 < simpA k := by unfold simpA; positivity

theorem simpA_rel (k : ℕ) : simpA (k + 1) * (1 + simpA k) = simpA k := by
  unfold simpA; push_cast; field_simp; ring

theorem simplex_props (k : ℕ) :
    IsUnit (simplexCfg k) ∧ PairBound (simplexCfg k) (simpA k) ∧
      PosStressed (simplexCfg k) (simpA k) := by
  induction k with
  | zero =>
    have h3 : Odd 3 := by decide
    refine ⟨poly_unit, ?_, ?_⟩
    · rw [simpA_zero]; exact_mod_cast poly_pairBound h3
    · rw [simpA_zero]; exact_mod_cast poly_posStressed h3 (by norm_num)
  | succ k ih =>
    obtain ⟨hu, hb, hs⟩ := ih
    have ha := simpA_pos k
    have hh := simpA_pos (k + 1)
    have hh1 : simpA (k + 1) < 1 := by unfold simpA; rw [div_lt_one (by positivity)]; linarith
    refine ⟨lift_unit _ (by nlinarith) hu, lift_pairBound _ ha.le (simpA_rel k) hb,
      @lift_posStressed _ _ _ _ _ (instNonemptySIdx k) _ ha (simpA_rel k) hs⟩

/-- `ζ_n` is a stationary diameter of `S^n` for every `n ≥ 1`, realized by the regular
simplex. -/
theorem stationary_zeta (k : ℕ) : StationaryDiam (k + 1) (zeta (k + 1)) := by
  have hc : -cos (zeta (k + 1)) = simpA k := by
    rw [zeta, cos_arccos]
    · unfold simpA; push_cast; ring
    · rw [le_div_iff₀ (by positivity)]; push_cast; linarith
    · rw [div_le_iff₀ (by positivity)]; push_cast; linarith
  obtain ⟨hu, hb, w, hw, hdeg⟩ := simplex_props k
  refine ⟨zeta_pos _, zeta_lt_pi (by omega), SIdx k, inferInstance, simplexCfg k, hu,
    by rw [hc]; exact hb, w, by rw [hc]; exact hw, ?_⟩
  exact @posStressed_ne_zero _ _ (instNonemptySIdx k) _ hdeg

/-! ## The spectrum up to `r*_n` -/

/-- **The stationary diameters of `S^n` in `(0, r*_n]` are exactly `ζ_n` and `r*_n`** (for
`n ≥ 2`; (MW3) and Theorem `thm:gap`), given the pentagon threshold `PentagonBound n` (Theorem
`thm:pent`; discharged by `pentagonBound`, unconditional form `stationary_spectrum` in
`RipsFinal`). -/
theorem stationary_spectrum_upto_rStar {n : ℕ} (hn : 2 ≤ n) (hP : PentagonBound n) {D : ℝ}
    (h0 : 0 < D) (h1 : D ≤ rStar n) :
    StationaryDiam n D ↔ D = zeta n ∨ D = rStar n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  constructor
  · intro hs
    rcases lt_trichotomy D (zeta (k + 1)) with h | h | h
    · exact absurd hs (not_stationaryDiam_of_lt_zeta h0 h)
    · exact Or.inl h
    · rcases lt_or_eq_of_le h1 with h' | h'
      · exact absurd hs (not_stationaryDiam_of_lt_rStar hn hP h h')
      · exact Or.inr h'
  · rintro (rfl | rfl)
    · exact stationary_zeta k
    · exact stationary_rStar k

/-! ## The stressed support at `ζ_n` is a regular simplex -/

section Simplex

variable {m : ℕ}

/-- `m + 1` unit vectors of `ℝ^m` with pairwise inner products `-1/m` sum to zero. -/
theorem sum_eq_zero_of_regular {T : Finset (Eu m)} (hm : 1 ≤ m) (hcard : T.card = m + 1)
    (hunit : ∀ t ∈ T, ‖t‖ = 1) (hreg : ∀ t ∈ T, ∀ s ∈ T, t ≠ s → ⟪t, s⟫ = -1 / m) :
    ∑ t ∈ T, t = 0 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have : ⟪∑ t ∈ T, t, ∑ t ∈ T, t⟫ = 0 := by
    rw [sum_inner]
    have e : ∀ t ∈ T, ⟪t, ∑ s ∈ T, s⟫ = 0 := by
      intro t ht
      rw [inner_sum, ← add_sum_erase T _ ht, real_inner_self_eq_norm_sq, hunit t ht,
        sum_congr rfl fun s hs => hreg t ht s (mem_of_mem_erase hs) (Ne.symm (ne_of_mem_erase hs)),
        sum_const, card_erase_of_mem ht, hcard, nsmul_eq_mul]
      push_cast; field_simp; ring
    exact sum_eq_zero e
  exact inner_self_eq_zero.mp this

/-- The reconstruction formula for a regular simplex: every `y ∈ ℝ^m` satisfies
`y = (m/(m+1)) ∑ₜ ⟪y, t⟫ t`. -/
theorem eq_sum_of_regular {T : Finset (Eu m)} (hm : 1 ≤ m) (hcard : T.card = m + 1)
    (hunit : ∀ t ∈ T, ‖t‖ = 1) (hreg : ∀ t ∈ T, ∀ s ∈ T, t ≠ s → ⟪t, s⟫ = -1 / m)
    (y : Eu m) : y = ((m : ℝ) / (m + 1)) • ∑ t ∈ T, ⟪y, t⟫ • t := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hsum := sum_eq_zero_of_regular hm hcard hunit hreg
  set z := y - ((m : ℝ) / (m + 1)) • ∑ t ∈ T, ⟪y, t⟫ • t with hz
  -- `z` is orthogonal to every point of `T`
  have horth : ∀ s ∈ T, ⟪z, s⟫ = 0 := by
    intro s hs
    have e1 : ⟪∑ t ∈ T, ⟪y, t⟫ • t, s⟫ = ⟪y, s⟫ + 1 / m * ⟪y, s⟫ := by
      rw [sum_inner, ← add_sum_erase T _ hs, real_inner_smul_left, real_inner_self_eq_norm_sq,
        hunit s hs]
      have e2 : ∑ t ∈ T.erase s, ⟪⟪y, t⟫ • t, s⟫ = -1 / m * ∑ t ∈ T.erase s, ⟪y, t⟫ := by
        rw [mul_sum]
        exact sum_congr rfl fun t ht => by
          rw [real_inner_smul_left, hreg t (mem_of_mem_erase ht) s hs (ne_of_mem_erase ht)]
          ring
      have e3 : ∑ t ∈ T.erase s, ⟪y, t⟫ = -⟪y, s⟫ := by
        have : ∑ t ∈ T, ⟪y, t⟫ = 0 := by rw [← inner_sum, hsum, inner_zero_right]
        rw [← add_sum_erase T _ hs] at this; linarith
      rw [e2, e3]; ring
    rw [hz, inner_sub_left, real_inner_smul_left, e1]
    field_simp; ring
  -- `m` points of `T` are independent, so `T` spans `ℝ^m`
  obtain ⟨t₀, ht₀⟩ : T.Nonempty := card_pos.mp (by omega)
  set T' := T.erase t₀ with hT'
  have hT'card : T'.card = m := by rw [card_erase_of_mem ht₀, hcard]; rfl
  have hli : LinearIndependent ℝ (fun t : T' => (t : Eu m)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    set c : Eu m → ℝ := fun t => if h : t ∈ T' then g ⟨t, h⟩ else 0 with hc
    have hg' : ∑ t ∈ T', c t • t = 0 := by
      rw [← hg, ← sum_coe_sort T']; exact sum_congr rfl fun t _ => by simp [hc, t.2]
    set C := ∑ t ∈ T', c t with hCdef
    have hrow : ∀ r ∈ T', c r * (1 + 1 / m) = C / m := by
      intro r hr
      have := congrArg (fun v => ⟪v, r⟫) hg'
      simp only [sum_inner, inner_zero_left, real_inner_smul_left] at this
      rw [← add_sum_erase T' _ hr, real_inner_self_eq_norm_sq,
        hunit r (mem_of_mem_erase hr)] at this
      have e : ∑ t ∈ T'.erase r, c t * ⟪t, r⟫ = -1 / m * ∑ t ∈ T'.erase r, c t := by
        rw [mul_sum]; exact sum_congr rfl fun t ht => by
          rw [hreg t (mem_of_mem_erase (mem_of_mem_erase ht)) r (mem_of_mem_erase hr)
            (ne_of_mem_erase ht)]; ring
      have e' : ∑ t ∈ T'.erase r, c t = C - c r := by
        rw [hCdef]; linarith [add_sum_erase T' c hr]
      rw [e, e'] at this
      field_simp at this ⊢; linarith
    have hC : C = 0 := by
      have : ∑ r ∈ T', c r * (1 + 1 / m) = ∑ r ∈ T', C / m := sum_congr rfl hrow
      rw [← sum_mul, sum_const, hT'card, nsmul_eq_mul] at this
      field_simp at this
      nlinarith
    have := hrow i.1 i.2
    rw [hC, zero_div] at this
    have hci : c i = g i := by simp [hc, i.2]
    rw [← hci]
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exfalso; have : (0 : ℝ) < 1 + 1 / m := by positivity
      linarith
  have hspan : Submodule.span ℝ (Set.range (fun t : T' => (t : Eu m))) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_coe, hT'card, finrank_euclideanSpace_fin]
  have hz0 : z = 0 := by
    have hmem : z ∈ (Submodule.span ℝ (Set.range (fun t : T' => (t : Eu m))))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨t, rfl⟩ := hu
        rw [real_inner_comm]; exact horth t (mem_of_mem_erase t.2)
      | zero => exact inner_zero_left _
      | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
      | smul r u _ hu => rw [real_inner_smul_left, hu, mul_zero]
    rw [hspan, Submodule.top_orthogonal_eq_bot] at hmem
    exact (Submodule.mem_bot ℝ).mp hmem
  rw [hz, sub_eq_zero] at hz0
  exact hz0

/-- **A compatible point of a regular simplex is a vertex** (manuscript, after Lemma
`lem:norm`): a unit vector at inner product at least `-1/m` with all vertices of a regular
simplex of `ℝ^m` is one of them. -/
theorem mem_of_compatible_regular {T : Finset (Eu m)} (hm : 1 ≤ m) (hcard : T.card = m + 1)
    (hunit : ∀ t ∈ T, ‖t‖ = 1) (hreg : ∀ t ∈ T, ∀ s ∈ T, t ≠ s → ⟪t, s⟫ = -1 / m)
    {y : Eu m} (hy : ‖y‖ = 1) (hc : ∀ t ∈ T, -1 / m ≤ ⟪y, t⟫) : y ∈ T := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hrec := eq_sum_of_regular hm hcard hunit hreg y
  have hsum := sum_eq_zero_of_regular hm hcard hunit hreg
  have hb0 : ∑ t ∈ T, ⟪y, t⟫ = 0 := by rw [← inner_sum, hsum, inner_zero_right]
  have hb2 : ∑ t ∈ T, ⟪y, t⟫ ^ 2 = (m + 1) / m := by
    have h1 : ⟪y, y⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hy, one_pow]
    nth_rewrite 2 [hrec] at h1
    rw [real_inner_smul_right, inner_sum] at h1
    simp only [real_inner_smul_right] at h1
    have : ∑ t ∈ T, ⟪y, t⟫ * ⟪y, t⟫ = ∑ t ∈ T, ⟪y, t⟫ ^ 2 := sum_congr rfl fun t _ => by ring
    rw [this] at h1
    field_simp at h1 ⊢; linarith
  have hle1 : ∀ t ∈ T, ⟪y, t⟫ ≤ 1 := fun t ht => by
    have := real_inner_le_norm y t; rw [hy, hunit t ht, one_mul] at this; exact this
  -- `∑ (bₜ + 1/m)(1 - bₜ) = 0` with nonnegative terms
  have hterm : ∀ t ∈ T, 0 ≤ (⟪y, t⟫ + 1 / m) * (1 - ⟪y, t⟫) := fun t ht =>
    mul_nonneg (by have := hc t ht; rw [neg_div] at this; linarith) (by linarith [hle1 t ht])
  have htot : ∑ t ∈ T, (⟪y, t⟫ + 1 / m) * (1 - ⟪y, t⟫) = 0 := by
    have : ∀ t ∈ T, (⟪y, t⟫ + 1 / m) * (1 - ⟪y, t⟫) =
        (1 - 1 / m) * ⟪y, t⟫ - ⟪y, t⟫ ^ 2 + 1 / m := fun t _ => by ring
    rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, ← mul_sum, hb0, hb2, sum_const,
      hcard, nsmul_eq_mul]
    push_cast; field_simp; ring
  have hzero := (sum_eq_zero_iff_of_nonneg hterm).mp htot
  -- some `bₜ = 1`, otherwise all `bₜ = -1/m` and the sum is not zero
  by_contra hyT
  have hall : ∀ t ∈ T, ⟪y, t⟫ = -1 / m := by
    intro t ht
    rcases mul_eq_zero.mp (hzero t ht) with h | h
    · rw [neg_div]; linarith
    · exfalso; apply hyT
      have h1 : ⟪y, t⟫ = 1 := by linarith
      have : ‖y - t‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hy, hunit t ht, h1]; ring
      rw [sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this))]
      exact ht
  rw [sum_congr rfl hall, sum_const, hcard, nsmul_eq_mul] at hb0
  field_simp at hb0; push_cast at hb0; linarith

end Simplex

/-- **The stressed support at `ζ_n` is a regular simplex** (manuscript, after Lemma
`lem:norm`): a positively stressed set of `ℝ^m` at pair bound `-1/m` has `m + 1` points with all
pairs tight. -/
theorem IsStressedSet.regular_of_zeta {m : ℕ} (hm : 2 ≤ m) {S : Finset (Eu m)}
    (hS : IsStressedSet S (1 / m)) :
    S.card = m + 1 ∧ ∀ v ∈ S, ∀ u ∈ S, v ≠ u → ⟪v, u⟫ = -1 / m := by
  classical
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hα : (0 : ℝ) < 1 / m := by positivity
  obtain ⟨p, hp, -⟩ := hS.exists_bal_pos (by intro h; linarith)
  obtain ⟨-, hunit, hpair, -⟩ := hS
  have hk : (1 / m : ℝ) * ((m : ℝ) - 1) < 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by linarith)]; linarith
  have hN : NoSmall id S := noSmall_of_pairBound hunit hα.le hk hpair
  obtain ⟨q, hq⟩ := exists_vert hN hp
  set T := spt S q with hT
  have hTS : T ⊆ S := spt_subset q
  -- equality in Lemma `lem:norm`: all pairs of `T` are tight
  have hexp : ∑ i ∈ T, ∑ j ∈ T, q i * q j * ⟪i, j⟫ = 0 := by
    have h0 : ∑ i ∈ T, q i • i = 0 := by
      have := hq.1.2.2.2; simp only [id] at this; rw [← this]
      exact sum_subset hTS fun i _ hiT => by rw [hq.1.eq_zero_of_not_mem hiT, zero_smul]
    have := congrArg (fun v => ⟪v, v⟫) h0
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      inner_zero_left] at this
    rw [← this]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [real_inner_comm]; ring
  have hsumT : ∑ i ∈ T, q i = 1 := by rw [hT, spt, sum_filter_ne_zero, hq.1.2.2.1]
  have hTcard : T.card = m + 1 := hq.2
  have hqpos : ∀ i ∈ T, 0 < q i := fun i hi => hq.1.pos_of_mem hi
  have hcs : 1 ≤ ((m : ℝ) + 1) * ∑ i ∈ T, q i ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq T q (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, sum_const, nsmul_eq_mul] at h
    rw [hsumT, hTcard] at h; push_cast at h; linarith
  -- the off-diagonal excess `E = ∑_{i ≠ j} qᵢqⱼ(⟪i,j⟫ + 1/m)` is `≤ 0`
  set X : Eu m → Eu m → ℝ := fun i j => q i * q j * (⟪i, j⟫ + 1 / m) with hX
  have hF : ∑ i ∈ T, ∑ j ∈ T, X i j = 1 / m := by
    have e : ∀ i ∈ T, ∑ j ∈ T, X i j = ∑ j ∈ T, q i * q j * ⟪i, j⟫ + q i * (1 / m) := by
      intro i _
      simp only [hX, mul_add, sum_add_distrib]
      rw [← sum_mul, ← mul_sum, hsumT]; ring
    rw [sum_congr rfl e, sum_add_distrib, hexp, zero_add, ← sum_mul, hsumT, one_mul]
  have hsplit : ∀ i ∈ T, ∑ j ∈ T, X i j = q i ^ 2 * (1 + 1 / m) + ∑ j ∈ T.erase i, X i j := by
    intro i hi
    rw [← add_sum_erase T _ hi, hX]
    simp only [real_inner_self_eq_norm_sq, hunit i (hTS hi)]; ring
  have hE : ∑ i ∈ T, ∑ j ∈ T.erase i, X i j ≤ 0 := by
    rw [sum_congr rfl hsplit, sum_add_distrib, ← sum_mul] at hF
    have : (1 + 1 / (m : ℝ)) * ∑ i ∈ T, q i ^ 2 ≥ 1 / m := by
      have hm0 : (0 : ℝ) < m := by linarith
      rw [ge_iff_le, div_le_iff₀ hm0]
      have : (1 + 1 / (m : ℝ)) * m = m + 1 := by field_simp
      nlinarith
    linarith
  have hXnn : ∀ i ∈ T, ∀ j ∈ T.erase i, 0 ≤ X i j := by
    intro i hi j hj
    have hp := hpair i (hTS hi) j (hTS (mem_of_mem_erase hj)) (Ne.symm (ne_of_mem_erase hj))
    exact mul_nonneg (mul_nonneg (hqpos i hi).le (hqpos j (mem_of_mem_erase hj)).le)
      (by linarith)
  have hE0 := (sum_eq_zero_iff_of_nonneg fun i hi => sum_nonneg (hXnn i hi)).mp
    (le_antisymm hE (sum_nonneg fun i hi => sum_nonneg (hXnn i hi)))
  have hregT : ∀ t ∈ T, ∀ s ∈ T, t ≠ s → ⟪t, s⟫ = -1 / m := by
    intro t ht s hs hts
    have hs' : s ∈ T.erase t := mem_erase.mpr ⟨Ne.symm hts, hs⟩
    have := (sum_eq_zero_iff_of_nonneg (hXnn t ht)).mp (hE0 t ht) s hs'
    simp only [hX] at this
    rcases mul_eq_zero.mp this with h | h
    · exfalso; exact (mul_pos (hqpos t ht) (hqpos s hs)).ne' h
    · rw [neg_div]; linarith
  -- every point of `S` is a vertex of the simplex `T`
  have hST : S ⊆ T := by
    intro v hv
    refine mem_of_compatible_regular (by omega) hTcard (fun t ht => hunit t (hTS ht)) hregT
      (hunit v hv) fun t ht => ?_
    by_cases h : v = t
    · rw [h, real_inner_self_eq_norm_sq, hunit t (hTS ht)]
      have : (0 : ℝ) < (m : ℝ)⁻¹ := by rw [← one_div]; exact hα
      rw [neg_div]; norm_num; linarith
    · have := hpair v hv t (hTS ht) h; rw [neg_div]; exact this
  have hTeq : T = S := Subset.antisymm hTS hST
  rw [← hTeq]
  exact ⟨hTcard, hregT⟩

/-- At `D = ζ_n` the stressed support of every stationary configuration (stress form, any
labels) is a regular simplex: `n + 2` points with pairwise inner products `-1/(n+1)`. -/
theorem stressedSupport_regular_of_zeta {k : ℕ} {ι : Type*} [Fintype ι] (x : ι → Eu (k + 2))
    (hx : IsUnit x) (hb : PairBound x (-cos (zeta (k + 1)))) {w : ι → ι → ℝ}
    (hw : IsStress x (-cos (zeta (k + 1))) w) (hw0 : w ≠ 0) :
    (stressedSupport x w).card = k + 3 ∧ ∀ v ∈ stressedSupport x w,
      ∀ u ∈ stressedSupport x w, v ≠ u → ⟪v, u⟫ = -1 / ((k : ℝ) + 2) := by
  have hc : -cos (zeta (k + 1)) = 1 / (((k + 2 : ℕ) : ℝ)) := by
    rw [zeta, cos_arccos]
    · push_cast; ring
    · rw [le_div_iff₀ (by positivity)]; push_cast; linarith
    · rw [div_le_iff₀ (by positivity)]; push_cast; linarith
  rw [hc] at hb hw
  have hS := isStressedSet_stressedSupport x hx (by
    have : (0 : ℝ) < 1 / (((k + 2 : ℕ) : ℝ)) := by positivity
    linarith) hb hw hw0
  obtain ⟨h1, h2⟩ := hS.regular_of_zeta (m := k + 2) (by omega)
  refine ⟨h1, fun v hv u hu hvu => ?_⟩
  rw [h2 v hv u hu hvu]; push_cast; ring

/-- **The stationary spectrum of `S^n` up to `r*_n`, with supports** (`n = k + 1 ≥ 2`):
given the pentagon threshold (`PentagonBound n`, `PentagonEquality k`; discharged by
`pentagonBound` and `pentagonEquality`, unconditional form `stationary_spectrum_supports` in
`RipsFinal`), the stationary diameters in `(0, r*_n]` are exactly `ζ_n` and `r*_n`; the stressed
supports at `ζ_n` are regular simplices, and those at `r*_n` are congruent to `X^*_d`. -/
theorem stationary_spectrum_with_supports {k : ℕ} (hk : 1 ≤ k) (hP : PentagonBound (k + 1))
    (hE : PentagonEquality k) :
    (∀ D, 0 < D → D ≤ rStar (k + 1) →
      (StationaryDiam (k + 1) D ↔ D = zeta (k + 1) ∨ D = rStar (k + 1))) ∧
    (∀ {ι : Type} [Fintype ι] (x : ι → Eu (k + 2)), IsUnit x →
      PairBound x (-cos (zeta (k + 1))) → ∀ w, IsStress x (-cos (zeta (k + 1))) w → w ≠ 0 →
        (stressedSupport x w).card = k + 3 ∧ ∀ v ∈ stressedSupport x w,
          ∀ u ∈ stressedSupport x w, v ≠ u → ⟪v, u⟫ = -1 / ((k : ℝ) + 2)) ∧
    (∀ {ι : Type} [Fintype ι] (x : ι → Eu (k + 2)), IsUnit x →
      PairBound x (alphaStar (k + 1)) → ∀ w, IsStress x (alphaStar (k + 1)) w → w ≠ 0 →
        ∃ e : Idx k ≃ stressedSupport x w, ∃ L : Eu (k + 2) ≃ₗᵢ[ℝ] Eu (k + 2),
          ∀ i, L (crit k i) = e i) :=
  ⟨fun _ h0 h1 => stationary_spectrum_upto_rStar (by omega) hP h0 h1,
    fun x hx hb w hw hw0 => stressedSupport_regular_of_zeta x hx hb hw hw0,
    fun x hx hb w hw hw0 => stressedSupport_congr_crit hE x hx hb hw hw0⟩

end SphericalRips
