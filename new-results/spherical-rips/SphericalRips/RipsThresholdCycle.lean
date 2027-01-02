import SphericalRips.RipsThresholdGraph

/-!
# Pentagon threshold: the single odd cycle

Proposition `prop:pentstress` of the manuscript (`SphericalRips.tex`), step *"A single
odd cycle"*.  If the balancing polytope of a positively stressed configuration of `d + 3`
points in the band has five distinct vertices, then the variations `V₀` (the kernel of
`A = G + αJ`) are carried by one cycle `u₀, …, u_{m-1}` of the non-tight graph, of odd length
`m ≥ 5` (`PosStressSupport.exists_cycle`).

The manuscript argues with the block decomposition of `A` along the components of the
non-tight graph.  Here the cycle is found by walking along non-tight edges whose endpoint
coordinates are independent on `V₀` (`walk`), starting at a branching point, which exists by
`false_of_noBranch`.  Even cycles are excluded by the sign-flip argument behind the
Perron–Frobenius statement of the manuscript (`false_of_even`), and triangles because the
vertices of `P(X)` have their zero coordinates on the cycle (`false_of_three`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

open Finset Real
open scoped RealInnerProductSpace

namespace SphericalRips

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {x : ι → Eu d} {α : ℝ} {w : ι → ι → ℝ}

open Classical in
/-- The non-tight neighbour of `b` other than `a` (if any). -/
def nextNb (x : ι → Eu d) (α : ℝ) (a b : ι) : ι :=
  if h : ∃ c, NT x α b c ∧ c ≠ a then h.choose else b

/-- Pairs of consecutive points of the walk. -/
def walkPair (x : ι → Eu d) (α : ℝ) (j₀ j₁ : ι) : ℕ → ι × ι
  | 0 => (j₀, j₁)
  | t + 1 => ((walkPair x α j₀ j₁ t).2,
      nextNb x α (walkPair x α j₀ j₁ t).1 (walkPair x α j₀ j₁ t).2)

/-- The walk along non-tight edges starting with `j₀, j₁`. -/
def walk (x : ι → Eu d) (α : ℝ) (j₀ j₁ : ι) (t : ℕ) : ι := (walkPair x α j₀ j₁ t).1

theorem walk_zero (j₀ j₁ : ι) : walk x α j₀ j₁ 0 = j₀ := rfl
theorem walk_one (j₀ j₁ : ι) : walk x α j₀ j₁ 1 = j₁ := rfl
theorem walk_add_two (j₀ j₁ : ι) (t : ℕ) :
    walk x α j₀ j₁ (t + 2) = nextNb x α (walk x α j₀ j₁ t) (walk x α j₀ j₁ (t + 1)) := rfl

/-- One step of the walk: from a non-tight edge with independent coordinates we move to the
other non-tight neighbour, keeping both properties. -/
theorem PosStressSupport.walk_step (hS : PosStressSupport x α w) {a b : ι} (hab : NT x α a b)
    (hinj : InjPair x a b) :
    NT x α b (nextNb x α a b) ∧ nextNb x α a b ≠ a ∧ InjPair x b (nextNb x α a b) := by
  have hex : ∃ c, NT x α b c ∧ c ≠ a := by
    by_contra hne; push Not at hne
    obtain ⟨v, hv, hva, hvb⟩ := hS.exists_of_inj hinj 0 1
    have := hS.kernel_one hv hab.1.symm hne
    rw [hva, hvb] at this; linarith [hS.pos]
  have hnx : nextNb x α a b = hex.choose := by
    unfold nextNb; split_ifs
    rfl
  obtain ⟨hbc, hca⟩ := hex.choose_spec
  rw [hnx]
  refine ⟨hbc, hca, fun v hv hvb hvc => hinj v hv ?_ hvb⟩
  have := hS.kernel_two hv hab.1.symm hbc.1 hca.symm
    (fun e he => (hS.NT_mem_pair hab.symm hbc hca.symm he))
  rw [hvb, hvc] at this
  have hpos := hS.coef_pos hab.symm
  have : coef x α b a * v a = 0 := by linarith
  exact (mul_eq_zero.mp this).resolve_left hpos.ne'

/-- The walk invariant. -/
theorem PosStressSupport.walk_good (hS : PosStressSupport x α w) {j₀ j₁ : ι}
    (h01 : NT x α j₀ j₁) (hinj : InjPair x j₀ j₁) (t : ℕ) :
    NT x α (walk x α j₀ j₁ t) (walk x α j₀ j₁ (t + 1)) ∧
      InjPair x (walk x α j₀ j₁ t) (walk x α j₀ j₁ (t + 1)) ∧
      walk x α j₀ j₁ (t + 2) ≠ walk x α j₀ j₁ t := by
  induction t with
  | zero =>
    have := hS.walk_step h01 hinj
    exact ⟨h01, hinj, this.2.1⟩
  | succ t ih =>
    have h1 := hS.walk_step ih.1 ih.2.1
    have h2 := hS.walk_step h1.1 h1.2.2
    refine ⟨?_, ?_, ?_⟩
    · rw [show t + 1 + 1 = t + 2 from rfl, walk_add_two]; exact h1.1
    · rw [show t + 1 + 1 = t + 2 from rfl, walk_add_two]; exact h1.2.2
    · rw [show t + 1 + 2 = (t + 1) + 2 from rfl, walk_add_two, show t + 1 + 1 = t + 2 from rfl,
        walk_add_two]
      exact h2.2.1

/-- A closed walk: the first repetition returns to the start and the walk is periodic. -/
theorem PosStressSupport.exists_period (hS : PosStressSupport x α w) {j₀ j₁ : ι}
    (h01 : NT x α j₀ j₁) (hinj : InjPair x j₀ j₁) :
    ∃ m, 3 ≤ m ∧ (∀ a b, walk x α j₀ j₁ a = walk x α j₀ j₁ b ↔ a % m = b % m) := by
  set u := walk x α j₀ j₁ with hu
  have good : ∀ t, NT x α (u t) (u (t + 1)) ∧ InjPair x (u t) (u (t + 1)) ∧ u (t + 2) ≠ u t :=
    hS.walk_good h01 hinj
  have hrep : ∃ t, ∃ s < t, u s = u t := by
    obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (Fintype.card ι + 1) => u k) (by simp)
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hab) with h | h
    · exact ⟨b, a, h, he⟩
    · exact ⟨a, b, h, he.symm⟩
  classical
  set m := Nat.find hrep with hm
  obtain ⟨s, hsm, hs⟩ := Nat.find_spec hrep
  rw [← hm] at hsm hs
  have hmin : ∀ t < m, ∀ s < t, u s ≠ u t := fun t ht s hst he =>
    Nat.find_min hrep ht ⟨s, hst, he⟩
  have hnbr : ∀ t c, NT x α (u (t + 1)) c → c = u t ∨ c = u (t + 2) := fun t c hc =>
    hS.NT_mem_pair (good t).1.symm (good (t + 1)).1 (good t).2.2.symm hc
  -- the repetition returns to the start
  have hs0 : s = 0 := by
    by_contra hs0
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have em : u (m' + 1) = u (s' + 1) := by rw [← hm']; exact hs.symm
    have hNT : NT x α (u (s' + 1)) (u m') := by have := (good m').1.symm; rwa [em] at this
    rcases hnbr s' _ hNT with h | h
    · exact hmin m' (by omega) s' (by omega) h.symm
    · rcases lt_trichotomy (s' + 2) m' with h1 | h1 | h1
      · exact hmin m' (by omega) (s' + 2) h1 h.symm
      · have := (good (s' + 1)).2.2
        rw [show s' + 1 + 2 = m' + 1 by omega, em] at this; exact this rfl
      · have hsm' : s' + 1 = m' := by omega
        have := (good m').1.1; rw [em, hsm'] at this; exact this rfl
  subst hs0
  have hm3 : 3 ≤ m := by
    rcases (by omega : m = 1 ∨ m = 2 ∨ 3 ≤ m) with h | h | h
    · have := (good 0).1.1; rw [show 0 + 1 = m by omega] at this; exact absurd hs this
    · have := (good 0).2.2; rw [show 0 + 2 = m by omega] at this; exact absurd hs.symm this
    · exact h
  -- periodicity
  have hper1 : u (m + 1) = u 1 := by
    obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hNT : NT x α (u (m' + 1)) (u (m' + 2)) := (good (m' + 1)).1
    rcases hnbr m' _ hNT with h | h
    · exact absurd h (good m').2.2
    · have hne : u (m' + 2) = u 1 ∨ u (m' + 2) = u m' := by
        have h0 : NT x α (u 0) (u 1) := (good 0).1
        have h0' : NT x α (u 0) (u m') := by
          have := (good m').1.symm; rwa [← hm', ← hs] at this
        have hne1 : u 1 ≠ u m' := hmin m' (by omega) 1 (by omega)
        have := hS.NT_mem_pair h0 h0' hne1 (by rw [hs, hm']; exact (good (m' + 1)).1)
        exact this
      rcases hne with h2 | h2
      · rw [show m + 1 = m' + 2 by omega]; exact h2
      · exact absurd h2 (good m').2.2
  have hper : ∀ t, u (t + m) = u t ∧ u (t + 1 + m) = u (t + 1) := by
    intro t; induction t with
    | zero => exact ⟨by rw [zero_add]; exact hs.symm, by rw [zero_add, add_comm]; exact hper1⟩
    | succ t ih =>
      refine ⟨ih.2, ?_⟩
      rw [show t + 1 + 1 + m = (t + m) + 2 by omega, hu, walk_add_two, ← hu,
        show t + m + 1 = t + 1 + m by omega, ih.1, ih.2, ← walk_add_two]
  have hmod : ∀ n, u n = u (n % m) := by
    intro n
    conv_lhs => rw [← Nat.mod_add_div n m]
    induction n / m with
    | zero => simp
    | succ q ih => rw [mul_add, mul_one, ← add_assoc, (hper _).1, ih]
  refine ⟨m, hm3, fun a b => ⟨fun h => ?_, fun h => by rw [hmod a, hmod b, h]⟩⟩
  rw [hmod a, hmod b] at h
  have ha := Nat.mod_lt a (by omega : 0 < m); have hb := Nat.mod_lt b (by omega : 0 < m)
  by_contra hne
  rcases lt_or_gt_of_ne hne with h' | h'
  · exact hmin _ hb _ h' h
  · exact hmin _ ha _ h' h.symm

theorem mod_add_ne {m a k : ℕ} (hk0 : 0 < k) (hkm : k < m) : (a + k) % m ≠ a % m := by
  intro h
  have h1 : a + k ≡ a + 0 [MOD m] := by rw [add_zero]; exact h
  have h2 := Nat.ModEq.add_left_cancel' a h1
  have h3 := (Nat.modEq_zero_iff_dvd).mp h2
  exact absurd (Nat.le_of_dvd hk0 h3) (by omega)

/-- The non-tight neighbours along a closed walk. -/
theorem PosStressSupport.cycle_nbrs (hS : PosStressSupport x α w) {m : ℕ} {u : ℕ → ι}
    (hm3 : 3 ≤ m) (hiff : ∀ a b, u a = u b ↔ a % m = b % m) (hNT : ∀ t, NT x α (u t) (u (t + 1)))
    (t : ℕ) : ∀ c, NT x α (u t) c → c = u (t + 1) ∨ c = u (t + (m - 1)) := by
  have hprev : NT x α (u t) (u (t + (m - 1))) := by
    have := (hNT (t + (m - 1))).symm
    rwa [show u (t + (m - 1) + 1) = u t by
      rw [hiff, show t + (m - 1) + 1 = t + m by omega, Nat.add_mod_right]] at this
  have hne : u (t + 1) ≠ u (t + (m - 1)) := by
    rw [Ne, hiff, show t + (m - 1) = (t + 1) + (m - 2) by omega]
    exact fun h => mod_add_ne (a := t + 1) (by omega : 0 < m - 2) (by omega) h.symm
  exact fun c hc => hS.NT_mem_pair (hNT t) hprev hne hc

/-- **Even cycles are impossible** (the sign-flip argument behind the Perron–Frobenius step of
the manuscript: the kernel of an even cycle block is at most one-dimensional). -/
theorem PosStressSupport.false_of_even (hS : PosStressSupport x α w) {m : ℕ} {u : ℕ → ι}
    (hm3 : 3 ≤ m) (heven : Even m) (hiff : ∀ a b, u a = u b ↔ a % m = b % m)
    (hNT : ∀ t, NT x α (u t) (u (t + 1))) (hinj : InjPair x (u 0) (u 1))
    (hS0 : ∀ v ∈ V0 x, ∀ i, (∀ t, u t ≠ i) → v i = 0) : False := by
  classical
  have nbrs := hS.cycle_nbrs hm3 hiff hNT
  obtain ⟨v, hv, hv0, hv1⟩ := hS.exists_of_inj hinj 0 1
  set ε : ι → ℝ := fun i => if h : ∃ t, u t = i then (-1) ^ (Nat.find h) else 0 with hεdef
  have hε : ∀ t, ε (u t) = (-1) ^ t := by
    intro t
    simp only [hεdef]
    split_ifs with h
    swap; · exact absurd ⟨t, rfl⟩ h
    have h1 : Nat.find h % m = t % m := (hiff _ _).mp (Nat.find_spec h)
    have h2 : Nat.find h % 2 = t % 2 := by
      rw [← Nat.mod_mod_of_dvd _ (even_iff_two_dvd.mp heven), h1,
        Nat.mod_mod_of_dvd _ (even_iff_two_dvd.mp heven)]
    rw [neg_one_pow_eq_pow_mod_two, h2, ← neg_one_pow_eq_pow_mod_two]
  have hε0 : ∀ i, (∀ t, u t ≠ i) → ε i = 0 := by
    intro i hi; simp only [hεdef]; split_ifs with h
    · obtain ⟨t, ht⟩ := h; exact absurd ht (hi t)
    · rfl
  have hsq : ∀ t, ε (u t) * ε (u t) = 1 := by
    intro t; rw [hε, ← pow_add, ← two_mul, pow_mul]; norm_num
  have hflip : ∀ t c, NT x α (u t) c → ε (u t) * ε c = -1 := by
    intro t c hc
    rcases nbrs t c hc with e | e <;> rw [e, hε, hε]
    · rw [← pow_add, show t + (t + 1) = 2 * t + 1 by ring, pow_succ, pow_mul]; norm_num
    · obtain ⟨k, hk⟩ := heven
      rw [← pow_add, show t + (t + (m - 1)) = 2 * (t + k - 1) + 1 by omega, pow_succ, pow_mul]
      norm_num
  set y : ι → ℝ := fun i => ε i * |v i| with hy
  have hterm : ∀ i j, y i * y j * coef x α i j ≤ v i * v j * coef x α i j := by
    intro i j
    by_cases hi : ∃ t, u t = i
    · obtain ⟨t, rfl⟩ := hi
      by_cases hij : u t = j
      · subst hij
        have : y (u t) * y (u t) = v (u t) * v (u t) := by
          simp only [hy]
          rw [show ε (u t) * |v (u t)| * (ε (u t) * |v (u t)|)
            = (ε (u t) * ε (u t)) * (|v (u t)| * |v (u t)|) by ring, hsq, one_mul, abs_mul_abs_self]
        rw [this]
      · by_cases hc : NT x α (u t) j
        · have hcoef := hS.coef_pos hc
          have : y (u t) * y j = -(|v (u t)| * |v j|) := by
            simp only [hy]
            rw [show ε (u t) * |v (u t)| * (ε j * |v j|)
              = (ε (u t) * ε j) * (|v (u t)| * |v j|) by ring, hflip t j hc]; ring
          rw [this]
          have : -(|v (u t)| * |v j|) ≤ v (u t) * v j := by
            rw [← abs_mul]; exact neg_abs_le _
          exact mul_le_mul_of_nonneg_right this hcoef.le
        · rw [coef_eq_zero_of_not_NT hij hc]; simp
    · push Not at hi
      have h1 : v i = 0 := hS0 v hv i hi
      have h2 : y i = 0 := by simp [hy, hε0 i hi]
      rw [h1, h2]; simp
  have hle : bform x α y y ≤ 0 := by
    rw [bform_eq, ← bform_V0 (α := α) hv, bform_eq]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => hterm i j
  have hyV : y ∈ V0 x := mem_V0_of_bform hS.pos
    (le_antisymm hle (bform_self_nonneg hS.pos.le y))
  -- the kernel equation at `u 0`
  have hne01 : u 0 ≠ u 1 := (hNT 0).1
  have hnb0 := nbrs 0
  simp only [zero_add] at hnb0
  have hne0m : u 0 ≠ u (m - 1) := by
    rw [Ne, hiff]; have := mod_add_ne (a := 0) (m := m) (k := m - 1) (by omega) (by omega)
    rw [zero_add] at this; exact fun h => this h.symm
  have hne1m : u 1 ≠ u (m - 1) := by
    rw [Ne, hiff, show m - 1 = 1 + (m - 2) by omega]
    exact fun h => mod_add_ne (a := 1) (by omega : 0 < m - 2) (by omega) h.symm
  have hk := hS.kernel_two hyV hne01 hne0m hne1m hnb0
  have y0 : y (u 0) = 0 := by simp [hy, hv0]
  have y1 : y (u 1) = -1 := by simp [hy, hε, hv1]
  have ym : y (u (m - 1)) = -|v (u (m - 1))| := by
    simp only [hy, hε]
    obtain ⟨k, hk⟩ := heven
    rw [show m - 1 = 2 * (k - 1) + 1 by omega, pow_succ, pow_mul]; norm_num
  rw [y0, y1, ym] at hk
  have c1 := hS.coef_pos (hNT 0)
  have c2 := hS.coef_nonneg hne0m
  have := abs_nonneg (v (u (m - 1)))
  nlinarith

/-- The positive balanced vector of stressed degrees. -/
theorem PosStressSupport.exists_pos_balanced (hS : PosStressSupport x α w) :
    ∃ p, Balanced x p ∧ ∀ i, 0 < p i := by
  set s : ι → ℝ := fun i => ∑ j, w i j
  have hs : ∀ i, 0 < s i := hS.deg
  have hpos : 0 < ∑ i, s i := by
    have ⟨i⟩ : Nonempty ι := by
      rw [← Fintype.card_pos_iff, hS.card]; omega
    exact sum_pos (fun i _ => hs i) ⟨i, mem_univ _⟩
  have hbal := sum_degree_smul_eq_zero x (by linarith [hS.pos] : α ≠ -1) hS.stress
  refine ⟨fun i => s i / ∑ k, s k, ⟨fun i => (div_pos (hs i) hpos).le, ?_, ?_⟩,
    fun i => div_pos (hs i) hpos⟩
  · rw [← sum_div, div_self hpos.ne']
  · simp only [div_eq_inv_mul, ← smul_smul, ← smul_sum]
    rw [show (∑ i, s i • x i) = ∑ i, (∑ j, w i j) • x i from rfl, hbal, smul_zero]

/-- Triangles are impossible: the five vertices would have their zero pairs among three
points. -/
theorem PosStressSupport.false_of_three (hS : PosStressSupport x α w) (hV : FiveVertices x)
    {u : ℕ → ι} (hiff : ∀ a b, u a = u b ↔ a % 3 = b % 3)
    (hzero : ∀ p, IsVertex x p → ∀ a, p a = 0 → ∃ t, u t = a) : False := by
  obtain ⟨p, hpinj, hpv⟩ := hV
  have hu : ∀ t, u t = u (t % 3) := fun t => (hiff _ _).mpr (Nat.mod_mod t 3).symm
  have hdist : ∀ a b, a < 3 → b < 3 → a ≠ b → u a ≠ u b := fun a b ha hb hab h => by
    rw [hiff, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h; exact hab h
  -- each vertex is nonzero at some point of the triangle
  have hr : ∀ k, ∃ r : Fin 3, p k (u r) ≠ 0 := by
    intro k
    by_contra hc; push Not at hc
    have hb := (hpv k).1
    exact hS.no_three_zeros hb.1 hb.sum_pos hb.2.2 (hdist 0 1 (by omega) (by omega) (by omega))
      (hdist 0 2 (by omega) (by omega) (by omega)) (hdist 1 2 (by omega) (by omega) (by omega))
      (hc 0) (hc 1) (hc 2)
  choose r hr using hr
  obtain ⟨k, l, hkl, hrkl⟩ := Fintype.exists_ne_map_eq_of_card_lt r (by simp)
  -- both vertices vanish at the two other points of the triangle
  have hvan : ∀ n, ∀ s : Fin 3, s ≠ r n → p n (u s) = 0 := by
    intro n s hs
    obtain ⟨_, a, b, hab, ha, hb⟩ := hpv n
    obtain ⟨ta, rfl⟩ := hzero _ (hpv n) a ha
    obtain ⟨tb, rfl⟩ := hzero _ (hpv n) b hb
    rw [hu ta] at ha hab; rw [hu tb] at hb hab
    have hta : ta % 3 ≠ (r n).val := fun e => hr n (by
      rw [show ((r n : Fin 3) : ℕ) = ta % 3 from e.symm]; exact ha)
    have htb : tb % 3 ≠ (r n).val := fun e => hr n (by
      rw [show ((r n : Fin 3) : ℕ) = tb % 3 from e.symm]; exact hb)
    have htab : ta % 3 ≠ tb % 3 := fun e => hab (by rw [e])
    have hs' : s.val ≠ (r n).val := fun e => hs (Fin.ext e)
    have h3a := Nat.mod_lt ta (by omega : 0 < 3); have h3b := Nat.mod_lt tb (by omega : 0 < 3)
    have hsl := s.isLt; have hrl := (r n).isLt
    rcases (by omega : s.val = ta % 3 ∨ s.val = tb % 3) with e | e
    · rw [show ((s : Fin 3) : ℕ) = ta % 3 from e]; exact ha
    · rw [show ((s : Fin 3) : ℕ) = tb % 3 from e]; exact hb
  set s₁ : Fin 3 := r k + 1
  set s₂ : Fin 3 := r k + 2
  have h1 : s₁ ≠ r k := by simp [s₁]
  have h2 : s₂ ≠ r k := by simp [s₂]
  have h12 : s₁ ≠ s₂ := by simp [s₁, s₂]
  have hne : u s₁ ≠ u s₂ := hdist _ _ s₁.isLt s₂.isLt (fun e => h12 (Fin.ext e))
  exact hkl (hpinj (hS.vertex_unique (hpv k).1 (hpv l).1 hne (hvan k s₁ h1) (hvan k s₂ h2)
    (hvan l s₁ (hrkl ▸ h1)) (hvan l s₂ (hrkl ▸ h2))))

/-- **A single odd cycle** (Proposition `prop:pentstress`).  If the balancing polytope of a
positively stressed configuration of `d + 3` points in the band has five distinct vertices,
there is a closed walk `u` of odd length `m ≥ 5` along non-tight pairs that carries all
variations and all zero coordinates of vertices. -/
theorem PosStressSupport.exists_cycle (hS : PosStressSupport x α w) (hV : FiveVertices x) :
    ∃ (m : ℕ) (u : ℕ → ι), Odd m ∧ 5 ≤ m ∧ (∀ a b, u a = u b ↔ a % m = b % m) ∧
      (∀ t, NT x α (u t) (u (t + 1))) ∧ InjPair x (u 0) (u 1) ∧
      (∀ v ∈ V0 x, ∀ i, (∀ t, u t ≠ i) → v i = 0) ∧
      (∀ p, IsVertex x p → ∀ a, p a = 0 → ∃ t, u t = a) := by
  by_cases hbr : ∃ i j k, NT x α i j ∧ NT x α i k ∧ j ≠ k ∧ InjPair x j k
  swap
  · exact (hS.false_of_noBranch hV (fun i j k hij hik hjk hinj =>
      hbr ⟨i, j, k, hij, hik, hjk, hinj⟩)).elim
  obtain ⟨i₀, j, k, hij, hik, hjk, hinj⟩ := hbr
  have h01 : NT x α j i₀ := hij.symm
  have hinj01 : InjPair x j i₀ := by
    intro v hv hvj hvi
    refine hinj v hv hvj ?_
    have := hS.kernel_two hv hij.1 hik.1 hjk (fun c hc => hS.NT_mem_pair hij hik hjk hc)
    rw [hvj, hvi] at this
    have hpos := hS.coef_pos hik
    have : coef x α i₀ k * v k = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hpos.ne'
  set u := walk x α j i₀ with hu
  have good : ∀ t, NT x α (u t) (u (t + 1)) ∧ InjPair x (u t) (u (t + 1)) ∧ u (t + 2) ≠ u t :=
    hS.walk_good h01 hinj01
  obtain ⟨m, hm3, hiff⟩ := hS.exists_period h01 hinj01
  rw [← hu] at hiff
  have hNT : ∀ t, NT x α (u t) (u (t + 1)) := fun t => (good t).1
  have hinjU : InjPair x (u 0) (u 1) := (good 0).2.1
  have nbrs := hS.cycle_nbrs hm3 hiff hNT
  -- the variations vanish off the cycle
  have hS0 : ∀ v ∈ V0 x, ∀ i, (∀ t, u t ≠ i) → v i = 0 := by
    intro v hv i hi
    set T := (range m).image u with hT
    have hmemT : ∀ t, u t ∈ T := fun t => by
      rw [hT, mem_image]
      exact ⟨t % m, mem_range.mpr (Nat.mod_lt _ (by omega)), (hiff _ _).mpr (Nat.mod_mod _ _)⟩
    have hclos : ∀ a ∈ T, ∀ b ∉ T, v b ≠ 0 → coef x α a b = 0 := by
      intro a ha b hb _
      rw [hT, mem_image] at ha
      obtain ⟨t, -, rfl⟩ := ha
      have hne : u t ≠ b := fun e => hb (e ▸ hmemT t)
      by_contra hc
      have hNTb : NT x α (u t) b := ⟨hne, fun e => hc (by simp [coef, e])⟩
      rcases nbrs t b hNTb with e | e <;> exact hb (e ▸ hmemT _)
    have hres := restrict_mem_V0 hS.toBandConfig hv T hclos
    have hr : v - (fun a => if a ∈ T then v a else 0) = 0 := hinjU _ (sub_mem hv hres)
      (by simp [hmemT 0]) (by simp [hmemT 1])
    have hiT : i ∉ T := by
      rw [hT, mem_image]; rintro ⟨t, -, ht⟩; exact hi t ht
    have := congrFun hr i
    simpa [hiT] using this
  -- zero coordinates of vertices lie on the cycle
  obtain ⟨p₀, hp₀, hp₀pos⟩ := hS.exists_pos_balanced
  have hzero : ∀ p, IsVertex x p → ∀ a, p a = 0 → ∃ t, u t = a := by
    intro p hp a ha
    by_contra hc; push Not at hc
    have := hS0 _ (hp.1.sub_mem_V0 hp₀) a hc
    simp only [Pi.sub_apply, ha, zero_sub, neg_eq_zero] at this
    exact (hp₀pos a).ne' this
  -- parity and length
  have hodd : Odd m := by
    rcases Nat.even_or_odd m with h | h
    · exact (hS.false_of_even hm3 h hiff hNT hinjU hS0).elim
    · exact h
  have hm5 : 5 ≤ m := by
    rcases (by omega : m = 3 ∨ m = 4 ∨ 5 ≤ m) with h | h | h
    · subst h; exact (hS.false_of_three hV hiff hzero).elim
    · subst h; exact absurd hodd (by decide)
    · exact h
  exact ⟨m, u, hodd, hm5, hiff, hNT, hinjU, hS0, hzero⟩

end SphericalRips
