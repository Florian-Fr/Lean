module

public import RandomInvolution.Theorem28Upper
public import TopComb.Probability.RandomGraph.MomentTail

/-!
# Theorem 28 of arXiv:2210.11316 with overwhelming probability

The paper states Theorem 28 "with overwhelming probability". `Theorem28.lean` proves the face
number comparisons with high probability, through Chebyshev's and Markov's inequalities. This
file proves them with overwhelming probability (failure probability `n^{-ω(1)}`, `WOP`):

* `wop_splitCount_lower`: the lower tail of the number of faces of a split `(k, ℓ)` with
  `k, ℓ ≤ K` and `α (K − 1) < 2`. The faces are the pairs of disjoint cliques without crossing
  edges. Janson's inequality bounds the lower tail of the number of pairs of disjoint cliques
  (`pairCount`), with the overlap sum of `Theorem28.lean`; the pairs with a crossing edge
  (`crossCount`) are fewer by a power of `n`, by the moment method
  (`TopComb.RandomGraph.wop_evCount_le`).
* `wop_faceCount_le`: the upper tail of the number of faces with `m` vertices. It is at most a sum
  of products of two clique counts, and the number of `k`-cliques is at most
  `n^{max(φ(k), 0) + δ}` with overwhelming probability, `φ(k) = k − α C(k, 2)`
  (`TopComb.RandomGraph.wop_cliqueCount_le`).
* `theorem_28_lower_wop`: the first part of Theorem 28 as printed, for every `γ < 1 − α ⌊i/2⌋`.
* `theorem_28_upper_wop`: the second part, for every `γ < α ⌊i/2⌋ − 1`, when
  `α (⌈(i+1)/2⌉ − 1) ≤ 2` and `α (⌊(i+1)/2⌋ − 1) ≤ 1`; `theorem_28_upper_two_d_two_wop` is the
  case `i = 2d + 2` with `α < 1/d`, used for Theorem 9 (4).
* The same for `Z(G)` (`theorem_28_lower_Z_wop`, `theorem_28_upper_Z_wop`,
  `theorem_28_upper_two_d_two_Z_wop`).
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace RandomInvolution

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval Finset Filter TopComb
  TopComb.RandomGraph

variable {α : ℝ}

/-! ### General tools -/

theorem wop_of_eventually {Q : ℕ → Prop} (h : ∀ᶠ n in atTop, Q n) :
    WOP (pw α) fun n (_ : SimpleGraph (Fin n)) => Q n := by
  refine SuperPolySmall.of_nonpos ?_
  filter_upwards [h] with n hn
  simp [hn]

/-- **Comparison of two counts with overwhelming probability.** If `Y ≥ c n^M p^A` and, for every
`δ > 0`, `X ≤ C n^{Φ + δ}` with overwhelming probability, and `γ + Φ < M − α A`, then
`n^γ X ≤ Y` with overwhelming probability. -/
theorem wop_rpow_mul_le (hα0 : 0 < α) {M A : ℕ} {c C γ Φ : ℝ} (hc : 0 < c)
    (hgap : γ + Φ < (M : ℝ) - α * A) {X Y : ∀ n, SimpleGraph (Fin n) → ℝ}
    (hlow : WOP (pw α) fun n G => c * (n : ℝ) ^ M * (pw α n : ℝ) ^ A ≤ Y n G)
    (hup : ∀ δ : ℝ, 0 < δ → WOP (pw α) fun n G => X n G ≤ C * (n : ℝ) ^ (Φ + δ)) :
    WOP (pw α) fun n G => (n : ℝ) ^ γ * X n G ≤ Y n G := by
  set g := (M : ℝ) - α * A - (γ + Φ)
  have hg : 0 < g := by simp only [g]; linarith
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (g / 2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hg)).comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ |C| / c ≤ (n : ℝ) ^ (g / 2) :=
    (eventually_ge_atTop 1).and (ht.eventually_ge_atTop (|C| / c))
  refine ((hlow.and (hup (g / 2) (half_pos hg))).and (wop_of_eventually hev)).mono ?_
  rintro n G ⟨⟨hY, hX⟩, hn1, hCc⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hγ0 : 0 ≤ (n : ℝ) ^ γ := Real.rpow_nonneg hn0.le _
  refine le_trans ?_ hY
  have hCabs : C * (n : ℝ) ^ (Φ + g / 2) ≤ |C| * (n : ℝ) ^ (Φ + g / 2) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hn0.le _)
  calc (n : ℝ) ^ γ * X n G
      ≤ (n : ℝ) ^ γ * (|C| * (n : ℝ) ^ (Φ + g / 2)) :=
        mul_le_mul_of_nonneg_left (hX.trans hCabs) hγ0
    _ = |C| * (n : ℝ) ^ (γ + g / 2 + Φ) := by
        rw [Real.rpow_add hn0, Real.rpow_add hn0, Real.rpow_add hn0]; ring
    _ ≤ c * (n : ℝ) ^ (g / 2) * (n : ℝ) ^ (γ + g / 2 + Φ) := by
        gcongr
        rw [div_le_iff₀ hc] at hCc; linarith
    _ = c * (n : ℝ) ^ M * (pw α n : ℝ) ^ A := by
        rw [mul_assoc, ← Real.rpow_add hn0, pw_pow hα0.le hn1, ← Real.rpow_natCast, mul_assoc,
          ← Real.rpow_add hn0]
        congr 2
        simp only [g]; ring

/-! ### Exponents -/

/-- `φ(k) + φ(m − k) ≤ m − α bal m`: the balanced split has the fewest required edges. -/
theorem phi_add_phi_le (hα : 0 ≤ α) {m k : ℕ} (hk : k ≤ m) :
    ((k : ℝ) - α * k.choose 2) + (((m - k : ℕ) : ℝ) - α * (m - k).choose 2) ≤
      (m : ℝ) - α * bal m := by
  have h := bal_le hk
  have h' : (bal m : ℝ) ≤ (k.choose 2 : ℝ) + ((m - k).choose 2 : ℝ) := by exact_mod_cast h
  have hm : (k : ℝ) + ((m - k : ℕ) : ℝ) = m := by rw [Nat.cast_sub hk]; ring
  nlinarith

/-- `φ(j) ≤ j − α bal j`. -/
theorem phi_le_exponent (hα : 0 ≤ α) (j : ℕ) :
    (j : ℝ) - α * j.choose 2 ≤ (j : ℝ) - α * bal j := by
  have h := bal_le (le_refl j)
  rw [Nat.sub_self, Nat.choose_zero_succ, add_zero] at h
  have h' : (bal j : ℝ) ≤ j.choose 2 := by exact_mod_cast h
  nlinarith

/-- The exponent `e(j) = j − α bal j` is nondecreasing up to `i` when `α ⌊j/2⌋ ≤ 1` for
`j < i`. -/
theorem exponent_mono_of_le {i : ℕ} (hmono : ∀ j < i, α * ((j / 2 : ℕ) : ℝ) ≤ 1) {j : ℕ}
    (hj : j ≤ i) : (j : ℝ) - α * bal j ≤ (i : ℝ) - α * bal i := by
  induction i with
  | zero =>
    rw [Nat.le_zero.mp hj]
  | succ i ih =>
    rcases Nat.lt_or_ge j (i + 1) with h | h
    · have h1 := ih (fun j' hj' => hmono j' (Nat.lt_succ_of_lt hj')) (Nat.lt_succ_iff.mp h)
      have h2 := hmono i (Nat.lt_succ_self i)
      rw [bal_succ]
      push_cast
      linarith
    · rw [le_antisymm hj h]

/-- **Exponents for the first part.** If `α ⌊j/2⌋ ≤ 1` for all `j < i`, then
`max(φ(k), 0) + max(φ(i − k), 0) ≤ i − α bal i` for every `k ≤ i`. -/
theorem phiPos_add_le_of_mono (hα : 0 ≤ α) {i : ℕ}
    (hmono : ∀ j < i, α * ((j / 2 : ℕ) : ℝ) ≤ 1) {k : ℕ} (hk : k ≤ i) :
    max ((k : ℝ) - α * k.choose 2) 0 + max (((i - k : ℕ) : ℝ) - α * (i - k).choose 2) 0 ≤
      (i : ℝ) - α * bal i := by
  have hF1 := phi_add_phi_le hα hk
  have hek := exponent_mono_of_le hmono hk
  have hek' := exponent_mono_of_le hmono (Nat.sub_le i k)
  have he0 := exponent_mono_of_le hmono (Nat.zero_le i)
  have hb0 : bal 0 = 0 := rfl
  rw [hb0] at he0
  push_cast at he0
  have h3k := phi_le_exponent hα k
  have h3k' := phi_le_exponent hα (i - k)
  rcases le_total 0 ((k : ℝ) - α * k.choose 2) with h1 | h1 <;>
  rcases le_total 0 (((i - k : ℕ) : ℝ) - α * (i - k).choose 2) with h2 | h2
  · rw [max_eq_left h1, max_eq_left h2]; exact hF1
  · rw [max_eq_left h1, max_eq_right h2]; linarith
  · rw [max_eq_right h1, max_eq_left h2]; linarith
  · rw [max_eq_right h1, max_eq_right h2]; linarith

/-- **Exponents for the second part.** Write `a = ⌈m/2⌉`, `b = ⌊m/2⌋`. If `α (a − 1) ≤ 2` and
`α (b − 1) ≤ 1`, then `max(φ(k), 0) + max(φ(m − k), 0) ≤ m − α bal m` for every `k ≤ m`. -/
theorem phiPos_add_le_of_balanced (hα : 0 ≤ α) {m : ℕ}
    (h1 : α * ((((m + 1) / 2 : ℕ) : ℝ) - 1) ≤ 2) (h2 : α * (((m / 2 : ℕ) : ℝ) - 1) ≤ 1) {k : ℕ}
    (hk : k ≤ m) :
    max ((k : ℝ) - α * k.choose 2) 0 + max (((m - k : ℕ) : ℝ) - α * (m - k).choose 2) 0 ≤
      (m : ℝ) - α * bal m := by
  let φ : ℕ → ℝ := fun j => (j : ℝ) - α * j.choose 2
  have hφ2 : ∀ j : ℕ, φ j = (j : ℝ) - α * ((j : ℝ) * ((j : ℝ) - 1) / 2) := by
    intro j; simp only [φ, Nat.cast_choose_two]
  set a := (m + 1) / 2 with ha
  set b := m / 2 with hb
  have hab : a + b = m := by omega
  have hba : b ≤ a := by omega
  have hem : (m : ℝ) - α * bal m = φ a + φ b := by
    simp only [φ, bal, ← ha, ← hb]
    rw [← hab]; push_cast; ring
  -- `φ(a) ≥ 0`, hence `φ ≥ 0` on `[0, a]`
  have hφa : 0 ≤ φ a := by
    rw [hφ2]
    have : (a : ℝ) * (1 - α * ((a : ℝ) - 1) / 2) =
        (a : ℝ) - α * ((a : ℝ) * ((a : ℝ) - 1) / 2) := by ring
    rw [← this]
    exact mul_nonneg (Nat.cast_nonneg a) (by linarith)
  have hφpos : ∀ t ≤ a, 0 ≤ φ t := by
    intro t ht
    have := sub_choose_two_le_max hα ht
    rw [max_eq_left hφa] at this
    simp only [φ] at this ⊢
    linarith
  -- `φ` is nondecreasing on `[0, b]`
  have hstep : ∀ c, c < b → φ c ≤ φ (c + 1) := by
    intro c hc
    rw [hφ2, hφ2]
    push_cast
    have hcb : (c : ℝ) ≤ (b : ℝ) - 1 := by
      have : ((c + 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast hc
      push_cast at this; linarith
    have hαc : α * c ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hcb hα
      linarith
    nlinarith
  have hφmono : ∀ t j, t ≤ j → j ≤ b → φ t ≤ φ j := by
    intro t j
    induction j with
    | zero => intro ht _; rw [Nat.le_zero.mp ht]
    | succ j ih =>
      intro ht hj
      rcases Nat.lt_or_ge t (j + 1) with h | h
      · exact (ih (Nat.lt_succ_iff.mp h) (by omega)).trans (hstep j (by omega))
      · rw [le_antisymm ht h]
  have hφb : 0 ≤ φ b := hφpos b hba
  have hF1 := phi_add_phi_le hα hk
  change max (φ k) 0 + max (φ (m - k)) 0 ≤ _
  change φ k + φ (m - k) ≤ _ at hF1
  rw [hem] at hF1 ⊢
  rcases le_total 0 (φ k) with hk0 | hk0 <;> rcases le_total 0 (φ (m - k)) with hk1 | hk1
  · rw [max_eq_left hk0, max_eq_left hk1]; exact hF1
  · rw [max_eq_left hk0, max_eq_right hk1]
    rcases Nat.lt_or_ge b k with hkb | hkb
    · have : 0 ≤ φ (m - k) := hφpos (m - k) (by omega)
      linarith
    · have := hφmono k b hkb le_rfl
      linarith
  · rw [max_eq_right hk0, max_eq_left hk1]
    rcases Nat.lt_or_ge b (m - k) with hkb | hkb
    · have : 0 ≤ φ k := hφpos k (by omega)
      linarith
    · have := hφmono (m - k) b hkb le_rfl
      linarith
  · rw [max_eq_right hk0, max_eq_right hk1]; linarith

/-! ### Upper tails of the face numbers -/

/-- A face of a split `(k, ℓ)` is a pair of a `k`-clique and an `ℓ`-clique. -/
theorem splitCount_le_cliqueCount_mul {V : Type} [Fintype V] (k ℓ : ℕ) (G : SimpleGraph V) :
    splitCount k ℓ G ≤ cliqueCount k G * cliqueCount ℓ G := by
  let cl : Finset V → ℝ := fun S =>
    {G : SimpleGraph V | ∀ e ∈ pairsIn S, e ∈ G.edgeSet}.indicator 1 G
  have hcl0 : ∀ S, 0 ≤ cl S := fun S => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hsub : splitIdx V k ℓ ⊆ powersetCard k univ ×ˢ powersetCard ℓ univ := by
    intro x hx
    obtain ⟨h1, h2, -⟩ := mem_splitIdx.1 hx
    simp [h1, h2]
  calc splitCount k ℓ G = ∑ x ∈ splitIdx V k ℓ, (splitEvent x).indicator 1 G := rfl
    _ ≤ ∑ x ∈ splitIdx V k ℓ, cl x.1 * cl x.2 := by
        refine sum_le_sum fun x hx => ?_
        by_cases hG : G ∈ splitEvent x
        · obtain ⟨-, -, hd⟩ := mem_splitIdx.1 hx
          have hs := ((isSplitFace_iff G hd).mp hG).1
          have hP : G ∈ {G : SimpleGraph V | ∀ e ∈ pairsIn x.1, e ∈ G.edgeSet} :=
            fun e he => hs e (mem_union_left _ he)
          have hU : G ∈ {G : SimpleGraph V | ∀ e ∈ pairsIn x.2, e ∈ G.edgeSet} :=
            fun e he => hs e (mem_union_right _ he)
          simp only [cl, Set.indicator_of_mem hG, Set.indicator_of_mem hP,
            Set.indicator_of_mem hU, Pi.one_apply, mul_one, le_refl]
        · rw [Set.indicator_of_notMem hG]
          exact mul_nonneg (hcl0 _) (hcl0 _)
    _ ≤ ∑ x ∈ powersetCard k univ ×ˢ powersetCard ℓ univ, cl x.1 * cl x.2 :=
        sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => mul_nonneg (hcl0 _) (hcl0 _)
    _ = cliqueCount k G * cliqueCount ℓ G := by
        rw [sum_product, cliqueCount, cliqueCount, evCount, evCount, sum_mul_sum]

/-- **Upper tail of the face numbers.** If `max(φ(k), 0) + max(φ(m − k), 0) ≤ Φ` for every
`k ≤ m`, then for every `δ > 0`, with overwhelming probability `f(m) ≤ (m + 1) n^{Φ + δ}` for the
number `f(m)` of faces of `Z̃(G)` with `m` vertices. -/
theorem wop_faceCount_le (hα : 0 ≤ α) (m : ℕ) {Φ : ℝ}
    (hΦ : ∀ k ≤ m, max ((k : ℝ) - α * k.choose 2) 0 +
      max (((m - k : ℕ) : ℝ) - α * (m - k).choose 2) 0 ≤ Φ) {δ : ℝ} (hδ : 0 < δ) :
    WOP (pw α) fun n G => faceCount m G ≤ ((m : ℝ) + 1) * (n : ℝ) ^ (Φ + δ) := by
  have hcl : WOP (pw α) fun n G => ∀ k ∈ range (m + 1),
      cliqueCount k G ≤ (n : ℝ) ^ (max ((k : ℝ) - α * k.choose 2) 0 + δ / 2) :=
    WOP.finset_forall _ fun k _ => wop_cliqueCount_le hα k (half_pos hδ)
  refine (hcl.and (wop_of_eventually (eventually_ge_atTop 1))).mono ?_
  rintro n G ⟨h, hn1⟩
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  calc faceCount m G = ∑ k ∈ range (m + 1), splitCount k (m - k) G := rfl
    _ ≤ ∑ k ∈ range (m + 1), cliqueCount k G * cliqueCount (m - k) G :=
        sum_le_sum fun k _ => splitCount_le_cliqueCount_mul k (m - k) G
    _ ≤ ∑ _k ∈ range (m + 1), (n : ℝ) ^ (Φ + δ) := by
        refine sum_le_sum fun k hk => ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
        have h1 := h k hk
        have h2 := h (m - k) (mem_range.mpr (by omega))
        calc cliqueCount k G * cliqueCount (m - k) G
            ≤ (n : ℝ) ^ (max ((k : ℝ) - α * k.choose 2) 0 + δ / 2) *
                (n : ℝ) ^ (max (((m - k : ℕ) : ℝ) - α * (m - k).choose 2) 0 + δ / 2) :=
              mul_le_mul h1 h2 (evCount_nonneg _ _ _) (Real.rpow_nonneg hn0.le _)
          _ = (n : ℝ) ^ (max ((k : ℝ) - α * k.choose 2) 0 +
                max (((m - k : ℕ) : ℝ) - α * (m - k).choose 2) 0 + δ) := by
              rw [← Real.rpow_add hn0]; congr 1; ring
          _ ≤ (n : ℝ) ^ (Φ + δ) :=
              Real.rpow_le_rpow_of_exponent_le hn1' (by linarith [hΦ k hkm])
    _ = ((m : ℝ) + 1) * (n : ℝ) ^ (Φ + δ) := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-! ### Lower tails of the face numbers -/

/-- The number of pairs `(P, U)` of disjoint cliques of sizes `k` and `ℓ`. -/
def pairCount {V : Type} [Fintype V] (k ℓ : ℕ) (G : SimpleGraph V) : ℝ :=
  evCount (fun x : Finset V × Finset V => samePairs x.1 x.2) (splitIdx V k ℓ) G

/-- The pairs `((P, U), e)` of disjoint sets of sizes `k`, `ℓ` and a pair `e` between them. -/
def crossIdx (V : Type) [Fintype V] (k ℓ : ℕ) : Finset (Σ _ : Finset V × Finset V, Sym2 V) :=
  (splitIdx V k ℓ).sigma fun x => crossPairs x.1 x.2

/-- The pairs required by `((P, U), e)`: those inside `P`, inside `U`, and `e`. -/
def crossReq {V : Type} (z : Σ _ : Finset V × Finset V, Sym2 V) : Finset (Sym2 V) :=
  insert z.2 (samePairs z.1.1 z.1.2)

/-- The vertices `P ∪ U` of `((P, U), e)`. -/
def crossVerts {V : Type} (z : Σ _ : Finset V × Finset V, Sym2 V) : Finset V := z.1.1 ∪ z.1.2

/-- The number of pairs of disjoint cliques of sizes `k` and `ℓ` with a marked edge between
them. -/
def crossCount {V : Type} [Fintype V] (k ℓ : ℕ) (G : SimpleGraph V) : ℝ :=
  evCount crossReq (crossIdx V k ℓ) G

theorem crossReq_subset {V : Type} [Fintype V] {k ℓ : ℕ}
    {z : Σ _ : Finset V × Finset V, Sym2 V} (hz : z ∈ crossIdx V k ℓ) :
    crossReq z ⊆ pairsIn (crossVerts z) := by
  obtain ⟨hx, hze⟩ := mem_sigma.mp hz
  obtain ⟨-, -, hd⟩ := mem_splitIdx.1 hx
  exact insert_subset (crossPairs_subset_pairsIn hd hze) samePairs_subset

theorem card_crossVerts_le {V : Type} [Fintype V] {k ℓ : ℕ}
    {z : Σ _ : Finset V × Finset V, Sym2 V} (hz : z ∈ crossIdx V k ℓ) :
    #(crossVerts z) ≤ k + ℓ := by
  obtain ⟨hx, -⟩ := mem_sigma.mp hz
  obtain ⟨h1, h2, -⟩ := mem_splitIdx.1 hx
  exact (card_union_le _ _).trans (by rw [h1, h2])

theorem pairCount_le_splitCount_add {V : Type} [Fintype V] (k ℓ : ℕ) (G : SimpleGraph V) :
    pairCount k ℓ G ≤ splitCount k ℓ G + crossCount k ℓ G := by
  rw [pairCount, crossCount, evCount, evCount, crossIdx, sum_sigma, splitCount, ← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨-, -, hd⟩ := mem_splitIdx.1 hx
  have hnn : (0 : ℝ) ≤ ∑ e ∈ crossPairs x.1 x.2,
      {G : SimpleGraph V | ∀ f ∈ crossReq ⟨x, e⟩, f ∈ G.edgeSet}.indicator
        (1 : SimpleGraph V → ℝ) G :=
    sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  by_cases hs : G ∈ {G : SimpleGraph V | ∀ e ∈ samePairs x.1 x.2, e ∈ G.edgeSet}
  · rw [Set.indicator_of_mem hs, Pi.one_apply]
    by_cases hG : G ∈ splitEvent x
    · rw [Set.indicator_of_mem hG, Pi.one_apply]; linarith
    · rw [Set.indicator_of_notMem hG, zero_add]
      have hcross : ∃ e ∈ crossPairs x.1 x.2, e ∈ G.edgeSet := by
        by_contra hne
        push Not at hne
        exact hG ((isSplitFace_iff G hd).mpr ⟨hs, hne⟩)
      obtain ⟨e, he, heG⟩ := hcross
      have hmem : G ∈ {G : SimpleGraph V | ∀ f ∈ crossReq ⟨x, e⟩, f ∈ G.edgeSet} := by
        intro f hf
        rcases mem_insert.mp hf with rfl | hf
        · exact heG
        · exact hs f hf
      calc (1 : ℝ) = {G : SimpleGraph V | ∀ f ∈ crossReq ⟨x, e⟩, f ∈ G.edgeSet}.indicator 1 G := by
            rw [Set.indicator_of_mem hmem, Pi.one_apply]
        _ ≤ _ := single_le_sum (f := fun e => {G : SimpleGraph V |
              ∀ f ∈ crossReq ⟨x, e⟩, f ∈ G.edgeSet}.indicator 1 G)
            (fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) he
  · rw [Set.indicator_of_notMem hs]
    exact add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) hnn

/-- Two faces of splits sharing a required pair share at least two vertices. -/
theorem two_le_card_inter_of_not_disjoint {V : Type} {x y : Finset V × Finset V}
    (h : ¬ Disjoint (samePairs x.1 x.2) (samePairs y.1 y.2)) :
    2 ≤ #((x.1 ∪ x.2) ∩ (y.1 ∪ y.2)) := by
  obtain ⟨e, hex, hey⟩ := Finset.not_disjoint_iff.mp h
  have hx := mem_pairsIn.mp (samePairs_subset hex)
  have hy := mem_pairsIn.mp (samePairs_subset hey)
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := fun h => hx.1 (Sym2.mk_isDiag_iff.mpr h)
    refine Finset.one_lt_card.mpr ⟨u, ?_, v, ?_, huv⟩
    · exact mem_inter.mpr ⟨hx.2 u (Sym2.mem_mk_left u v), hy.2 u (Sym2.mem_mk_left u v)⟩
    · exact mem_inter.mpr ⟨hx.2 v (Sym2.mem_mk_right u v), hy.2 v (Sym2.mem_mk_right u v)⟩

/-- **Janson's inequality for the pairs of disjoint cliques**, with the overlap sum of
`Theorem28.lean` in place of `Δ̄`. -/
theorem real_pairCount_le_half_le {V : Type} [Fintype V] (p : I) (k ℓ : ℕ) {D : ℝ} (hD : 0 < D)
    (hS : ∑ x ∈ splitIdx V k ℓ, ∑ y ∈ splitIdx V k ℓ,
      (if 2 ≤ #((x.1 ∪ x.2) ∩ (y.1 ∪ y.2)) then
        (p : ℝ) ^ #(samePairs x.1 x.2 ∪ samePairs y.1 y.2) else 0) ≤ D) :
    (G(V, p)).real {G | pairCount k ℓ G ≤
        evMean p (fun x : Finset V × Finset V => samePairs x.1 x.2) (splitIdx V k ℓ) / 2} ≤
      Real.exp (-(evMean p (fun x : Finset V × Finset V => samePairs x.1 x.2)
        (splitIdx V k ℓ) ^ 2 / (8 * D))) := by
  refine real_evCount_le_half_le p _ _
    (fun x _ e he => not_isDiag_of_mem_pairsIn (samePairs_subset he)) hD (le_trans ?_ hS)
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases hdis : Disjoint (samePairs x.1 x.2) (samePairs y.1 y.2)
  · rw [ite_eq_left hdis]
    split_ifs
    · exact pow_nonneg p.2.1 _
    · exact le_rfl
  · rw [ite_eq_right hdis, ite_eq_left (two_le_card_inter_of_not_disjoint hdis)]

/-- The expected number of pairs of disjoint cliques of sizes `k`, `ℓ`. -/
theorem evMean_samePairs {V : Type} [Fintype V] (p : I) (k ℓ : ℕ) :
    evMean p (fun x : Finset V × Finset V => samePairs x.1 x.2) (splitIdx V k ℓ) =
      #(splitIdx V k ℓ) * (p : ℝ) ^ (k.choose 2 + ℓ.choose 2) := by
  rw [evMean, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨h1, h2, hd⟩ := mem_splitIdx.1 hx
  rw [card_samePairs hd, h1, h2]

/-- **Lower tail of the number of pairs of disjoint cliques** with overwhelming probability, for
`k, ℓ ≤ K` and `α (K − 1) < 2`. -/
theorem wop_pairCount_lower (hα0 : 0 < α) {k ℓ K : ℕ} (hk : k ≤ K) (hl : ℓ ≤ K)
    (hm : 1 ≤ k + ℓ) (hK : α * ((K : ℝ) - 1) < 2) :
    WOP (pw α) fun n G => 1 / (2 * 4 ^ (k + ℓ) * (k.factorial * ℓ.factorial)) *
      (n : ℝ) ^ (k + ℓ) * (pw α n : ℝ) ^ (k.choose 2 + ℓ.choose 2) ≤ pairCount k ℓ G := by
  have hK1 : 1 ≤ K := by omega
  set m := k + ℓ with hmdef
  set A := k.choose 2 + ℓ.choose 2 with hAdef
  set β := 1 - α * ((K : ℝ) - 1) / 2 with hβdef
  have hβ : 0 < β := by simp only [β]; linarith
  set c1 : ℝ := 1 / (4 ^ m * (k.factorial * ℓ.factorial)) with hc1
  have hc1p : 0 < c1 := by positivity
  set C2 : ℝ := ((m + 1) * 8 ^ m : ℝ) with hC2
  have hC2p : 0 < C2 := by positivity
  have hsps := SuperPolySmall.exp_neg_rpow (c := c1 ^ 2 / (8 * C2)) (ε := 2 * β) (by positivity)
    (by positivity)
  refine hsps.mono ?_
  filter_upwards [eventually_ge_atTop (4 * m), eventually_ge_atTop 1] with n hn4 hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  set p := pw α n
  set Q : ℝ := (n : ℝ) ^ ((m : ℝ) - α * A) with hQdef
  have hQ : 0 < Q := Real.rpow_pos_of_pos hn0 _
  have hQeq : (n : ℝ) ^ m * (p : ℝ) ^ A = Q := by
    rw [pw_pow hα0.le hn1, ← Real.rpow_natCast, ← Real.rpow_add hn0]
    congr 1; ring
  -- the mean
  set μ1 := evMean p (fun x : Finset (Fin n) × Finset (Fin n) => samePairs x.1 x.2)
    (splitIdx (Fin n) k ℓ)
  have hμ1 : c1 * Q ≤ μ1 := by
    simp only [μ1]
    rw [evMean_samePairs, ← hQeq]
    have hc := card_splitIdx_ge (V := Fin n) k ℓ (by rw [Fintype.card_fin]; exact hn4)
    rw [Fintype.card_fin] at hc
    have hpa : (0 : ℝ) ≤ (p : ℝ) ^ A := pow_nonneg (pw_nonneg α n) _
    calc c1 * ((n : ℝ) ^ m * (p : ℝ) ^ A)
        = ((n : ℝ) / 4) ^ m / (k.factorial * ℓ.factorial) * (p : ℝ) ^ A := by
          simp only [c1]; rw [div_pow]; field_simp
      _ ≤ #(splitIdx (Fin n) k ℓ) * (p : ℝ) ^ A := by gcongr
  -- the overlap sum
  set D : ℝ := C2 * (Q ^ 2 * (n : ℝ) ^ (-(2 * β))) with hDdef
  have hD : 0 < D := by positivity
  have hV2 := sum_overlap_le (V := Fin n) (Fintype.card_fin n) hn1 hα0 hk hl hK1 hK.le
  have hV2' : (n : ℝ) ^ (2 * ((k + ℓ : ℕ) : ℝ) - 2 * α * (k.choose 2 + ℓ.choose 2 : ℕ) -
      2 * (1 - α * ((K : ℝ) - 1) / 2)) = Q ^ 2 * (n : ℝ) ^ (-(2 * β)) := by
    rw [hQdef, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
    congr 1
    simp only [m, A, β]
    push_cast
    ring
  rw [hV2'] at hV2
  have hEq : ((k + ℓ + 1) * 8 ^ (k + ℓ) : ℝ) * (Q ^ 2 * (n : ℝ) ^ (-(2 * β))) = D := by
    simp only [D, C2, m]
    push_cast
    ring
  have hS := hV2.trans (le_of_eq hEq)
  have hJ := real_pairCount_le_half_le p k ℓ hD hS
  -- the failure event
  have hsub : {G : SimpleGraph (Fin n) | ¬ (1 / (2 * 4 ^ (k + ℓ) * (k.factorial * ℓ.factorial)) *
      (n : ℝ) ^ (k + ℓ) * (p : ℝ) ^ (k.choose 2 + ℓ.choose 2) ≤ pairCount k ℓ G)} ⊆
      {G | pairCount k ℓ G ≤ μ1 / 2} := by
    intro G hG
    simp only [Set.mem_ofPred_eq, not_le] at hG ⊢
    have h1 : 1 / (2 * 4 ^ (k + ℓ) * (k.factorial * ℓ.factorial)) * (n : ℝ) ^ (k + ℓ) *
        (p : ℝ) ^ (k.choose 2 + ℓ.choose 2) = c1 * Q / 2 := by
      rw [← hQeq]; simp only [c1, m, A]; field_simp
    rw [h1] at hG
    linarith
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans (hJ.trans ?_)
  refine Real.exp_le_exp.mpr (neg_le_neg ?_)
  have hμ0 : 0 ≤ c1 * Q := by positivity
  have hsq : (c1 * Q) ^ 2 ≤ μ1 ^ 2 := pow_le_pow_left₀ hμ0 hμ1 2
  have hnn : (n : ℝ) ^ (-(2 * β)) * (n : ℝ) ^ (2 * β) = 1 := by
    rw [← Real.rpow_add hn0, neg_add_cancel, Real.rpow_zero]
  have hnpos : 0 < (n : ℝ) ^ (2 * β) := Real.rpow_pos_of_pos hn0 _
  rw [le_div_iff₀ (by positivity)]
  calc c1 ^ 2 / (8 * C2) * (n : ℝ) ^ (2 * β) * (8 * D)
      = (c1 * Q) ^ 2 * ((n : ℝ) ^ (-(2 * β)) * (n : ℝ) ^ (2 * β)) := by
        simp only [D]; field_simp
    _ = (c1 * Q) ^ 2 := by rw [hnn, mul_one]
    _ ≤ μ1 ^ 2 := hsq

/-! ### Pairs of cliques with a crossing edge -/

theorem one_le_of_mem_crossPairs {V : Type} {P U : Finset V} {e : Sym2 V}
    (he : e ∈ crossPairs P U) : 1 ≤ #P := by
  induction e using Sym2.ind with
  | _ a b =>
    rcases mk_mem_crossPairs.mp he with ⟨ha, -⟩ | ⟨hb, -⟩
    · exact Finset.card_pos.mpr ⟨a, ha⟩
    · exact Finset.card_pos.mpr ⟨b, hb⟩

/-- One term of the extension sum of the crossing pairs: a face of split `(k, ℓ)` meeting `W` in
`s` vertices requires at least `C(k, 2) + C(ℓ, 2) − s (K − 1)/2` pairs outside `W`, and one more
(the crossing pair) when `s ≤ 1`. -/
theorem pw_pow_crossReq_le {V : Type} [Fintype V] {n : ℕ} (hn : 1 ≤ n) (hα0 : 0 < α)
    {k ℓ K : ℕ} (hk : k ≤ K) (hl : ℓ ≤ K) (W : Finset V) {x : Finset V × Finset V}
    (hx : x ∈ splitIdx V k ℓ) {e : Sym2 V} (he : e ∈ crossPairs x.1 x.2) :
    (pw α n : ℝ) ^ #(crossReq ⟨x, e⟩ \ pairsIn W) ≤
      (n : ℝ) ^ (-(α * ((k.choose 2 + ℓ.choose 2 : ℕ) : ℝ)) +
        α * ((K : ℝ) - 1) / 2 * #(W ∩ (x.1 ∪ x.2)) -
          if #(W ∩ (x.1 ∪ x.2)) ≤ 1 then α else 0) := by
  obtain ⟨h1, h2, hd⟩ := mem_splitIdx.1 hx
  have hk1 : 1 ≤ k := h1 ▸ one_le_of_mem_crossPairs he
  have hK1 : 1 ≤ K := le_trans hk1 hk
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set S := samePairs x.1 x.2
  set T := pairsIn W
  set s := #(W ∩ (x.1 ∪ x.2))
  have hj : 2 * #(S ∩ T) ≤ s * (K - 1) := by
    have := card_samePairs_inter_pairsIn_le (S := W) hd (h1 ▸ hk) (h2 ▸ hl)
    rwa [inter_comm (x.1 ∪ x.2) W] at this
  have hjR : 2 * (#(S ∩ T) : ℝ) ≤ s * ((K : ℝ) - 1) := by
    have : ((2 * #(S ∩ T) : ℕ) : ℝ) ≤ ((s * (K - 1) : ℕ) : ℝ) := by exact_mod_cast hj
    push_cast [Nat.cast_sub hK1] at this
    exact this
  have hcS : #(S \ T) + #(S ∩ T) = k.choose 2 + ℓ.choose 2 := by
    rw [card_sdiff_add_card_inter, card_samePairs hd, h1, h2]
  have heS : e ∉ S := fun h => Finset.disjoint_left.mp (disjoint_samePairs_crossPairs hd) h he
  have hpow : ∀ N : ℕ, (pw α n : ℝ) ^ N = (n : ℝ) ^ (-(N * α)) := fun N => pw_pow hα0.le hn N
  by_cases heT : e ∈ T
  · -- `e` lies inside `W`, so `W` meets `P ∪ U` in at least two vertices
    have hs2 : 2 ≤ s := by
      have hx' := mem_pairsIn.mp (crossPairs_subset_pairsIn hd he)
      have hW' := mem_pairsIn.mp heT
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := fun h => hx'.1 (Sym2.mk_isDiag_iff.mpr h)
        refine Finset.one_lt_card.mpr ⟨u, ?_, v, ?_, huv⟩
        · exact mem_inter.mpr ⟨hW'.2 u (Sym2.mem_mk_left u v), hx'.2 u (Sym2.mem_mk_left u v)⟩
        · exact mem_inter.mpr ⟨hW'.2 v (Sym2.mem_mk_right u v), hx'.2 v (Sym2.mem_mk_right u v)⟩
    have hset : crossReq ⟨x, e⟩ \ T = S \ T := insert_sdiff_of_mem S heT
    rw [hset, hpow, ite_eq_right (show ¬ s ≤ 1 by omega)]
    refine Real.rpow_le_rpow_of_exponent_le hn1' ?_
    have hcR : (#(S \ T) : ℝ) = (k.choose 2 + ℓ.choose 2 : ℕ) - #(S ∩ T) := by
      rw [← hcS]; push_cast; ring
    rw [hcR]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hjR hα0.le]
  · have hset : crossReq ⟨x, e⟩ \ T = insert e (S \ T) := insert_sdiff_of_notMem S heT
    have hnot : e ∉ S \ T := fun h => heS (mem_sdiff.mp h).1
    rw [hset, card_insert_of_notMem hnot, hpow]
    refine Real.rpow_le_rpow_of_exponent_le hn1' ?_
    have hcR : (#(S \ T) : ℝ) = (k.choose 2 + ℓ.choose 2 : ℕ) - #(S ∩ T) := by
      rw [← hcS]; push_cast; ring
    have hite : (if s ≤ 1 then α else 0) ≤ α := by split_ifs <;> linarith
    push_cast
    rw [hcR]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hjR hα0.le]

/-- **Extension sums of the crossing pairs.** For `k, ℓ ≤ K` with `α (K − 1) ≤ 2` and every set
`W`, the extension sum is `O(n^{k + ℓ − α (C(k,2) + C(ℓ,2)) − min(α, 2 − α (K − 1))})`. -/
theorem crossCount_extension_le {V : Type} [Fintype V] {n : ℕ} (hnV : Fintype.card V = n)
    (hn : 1 ≤ n) (hα0 : 0 < α) {k ℓ K : ℕ} (hk : k ≤ K) (hl : ℓ ≤ K)
    (hθ : α * ((K : ℝ) - 1) ≤ 2) (W : Finset V) :
    ∑ z ∈ crossIdx V k ℓ, (pw α n : ℝ) ^ #(crossReq z \ pairsIn W) ≤
      ((k + ℓ + 1) * 4 ^ #W * 2 ^ (k + ℓ) * (k * ℓ) : ℝ) *
        (n : ℝ) ^ (((k + ℓ : ℕ) : ℝ) - α * ((k.choose 2 + ℓ.choose 2 : ℕ) : ℝ) -
          min α (2 * (1 - α * ((K : ℝ) - 1) / 2))) := by
  set β := 1 - α * ((K : ℝ) - 1) / 2 with hβ
  have hβ0 : 0 ≤ β := by simp only [β]; linarith
  set E := ((k + ℓ : ℕ) : ℝ) - α * ((k.choose 2 + ℓ.choose 2 : ℕ) : ℝ) with hE
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [crossIdx, sum_sigma]
  have hmaps : ∀ x ∈ splitIdx V k ℓ, #(W ∩ (x.1 ∪ x.2)) ∈ range (k + ℓ + 1) := by
    intro x hx
    obtain ⟨h1, h2, -⟩ := mem_splitIdx.1 hx
    exact mem_range.2 (Nat.lt_succ_of_le ((card_le_card inter_subset_right).trans
      ((card_union_le _ _).trans (by rw [h1, h2]))))
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ t ∈ range (k + ℓ + 1),
      ∑ x ∈ (splitIdx V k ℓ).filter (fun x => #(W ∩ (x.1 ∪ x.2)) = t),
        ∑ e ∈ crossPairs x.1 x.2, (pw α n : ℝ) ^ #(crossReq ⟨x, e⟩ \ pairsIn W) ≤
      (4 ^ #W * 2 ^ (k + ℓ) * (k * ℓ) : ℝ) * (n : ℝ) ^ (E - min α (2 * β)) := by
    intro t ht
    have htm : t ≤ k + ℓ := Nat.lt_succ_iff.1 (mem_range.1 ht)
    set B : ℝ := (n : ℝ) ^ (-(α * ((k.choose 2 + ℓ.choose 2 : ℕ) : ℝ)) +
      α * ((K : ℝ) - 1) / 2 * t - if t ≤ 1 then α else 0)
    have hterm : ∀ x ∈ (splitIdx V k ℓ).filter (fun x => #(W ∩ (x.1 ∪ x.2)) = t),
        ∑ e ∈ crossPairs x.1 x.2, (pw α n : ℝ) ^ #(crossReq ⟨x, e⟩ \ pairsIn W) ≤
          (k * ℓ : ℝ) * B := by
      intro x hx
      obtain ⟨hx, hxt⟩ := mem_filter.1 hx
      obtain ⟨h1, h2, hd⟩ := mem_splitIdx.1 hx
      calc ∑ e ∈ crossPairs x.1 x.2, (pw α n : ℝ) ^ #(crossReq ⟨x, e⟩ \ pairsIn W)
          ≤ ∑ _e ∈ crossPairs x.1 x.2, B := by
            refine sum_le_sum fun e he => ?_
            have := pw_pow_crossReq_le hn hα0 hk hl W hx he
            rw [hxt] at this
            exact this
        _ = (k * ℓ : ℝ) * B := by
            rw [sum_const, card_crossPairs hd, h1, h2, nsmul_eq_mul]; push_cast; ring
    refine (sum_le_sum hterm).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hc := card_splitIdx_inter_eq_le (V := V) k ℓ t W
    rw [hnV] at hc
    have hc' : (#((splitIdx V k ℓ).filter fun x => #(W ∩ (x.1 ∪ x.2)) = t) : ℝ) ≤
        4 ^ #W * 2 ^ (k + ℓ) * (n : ℝ) ^ (((k + ℓ : ℕ) : ℝ) - t) := by
      have h := (Nat.cast_le (α := ℝ)).2 hc
      push_cast at h
      refine h.trans ?_
      rw [show ((k + ℓ : ℕ) : ℝ) - t = ((k + ℓ - t : ℕ) : ℝ) by push_cast [Nat.cast_sub htm]; ring,
        Real.rpow_natCast, mul_pow, ← mul_assoc]
      gcongr
      · norm_num
      · exact Nat.sub_le _ _
    have hB0 : 0 ≤ B := Real.rpow_nonneg hn0.le _
    calc (#((splitIdx V k ℓ).filter fun x => #(W ∩ (x.1 ∪ x.2)) = t) : ℝ) * ((k * ℓ : ℝ) * B)
        ≤ 4 ^ #W * 2 ^ (k + ℓ) * (n : ℝ) ^ (((k + ℓ : ℕ) : ℝ) - t) * ((k * ℓ : ℝ) * B) :=
          mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = (4 ^ #W * 2 ^ (k + ℓ) * (k * ℓ) : ℝ) *
            (n : ℝ) ^ (E - (t * β + if t ≤ 1 then α else 0)) := by
          have hsplit : (n : ℝ) ^ (E - (t * β + if t ≤ 1 then α else 0)) =
              (n : ℝ) ^ (((k + ℓ : ℕ) : ℝ) - t) * B := by
            simp only [B]
            rw [← Real.rpow_add hn0]
            congr 1
            simp only [E, β]
            split_ifs <;> ring
          rw [hsplit]; ring
      _ ≤ (4 ^ #W * 2 ^ (k + ℓ) * (k * ℓ) : ℝ) * (n : ℝ) ^ (E - min α (2 * β)) := by
          gcongr
          have htR : (0 : ℝ) ≤ t := Nat.cast_nonneg t
          split_ifs with h
          · have := min_le_left α (2 * β)
            nlinarith
          · have h2t : (2 : ℝ) ≤ t := by exact_mod_cast (show 2 ≤ t by omega)
            have := min_le_right α (2 * β)
            nlinarith
  refine (sum_le_sum hfib).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

/-- **Upper tail of the crossing pairs** with overwhelming probability. -/
theorem wop_crossCount_le (hα0 : 0 < α) {k ℓ K : ℕ} (hk : k ≤ K) (hl : ℓ ≤ K)
    (hθ : α * ((K : ℝ) - 1) ≤ 2) {δ : ℝ} (hδ : 0 < δ) :
    WOP (pw α) fun n G => crossCount k ℓ G ≤
      (n : ℝ) ^ (((k + ℓ : ℕ) : ℝ) - α * ((k.choose 2 + ℓ.choose 2 : ℕ) : ℝ) -
        min α (2 * (1 - α * ((K : ℝ) - 1) / 2)) + δ) := by
  refine wop_evCount_le (fun n => crossIdx (Fin n) k ℓ) (fun _ => crossReq)
    (fun _ => crossVerts) (h := k + ℓ)
    (fun _ _ hz _ he => not_isDiag_of_mem_pairsIn (crossReq_subset hz he))
    (fun _ _ hz => crossReq_subset hz) (fun _ _ hz => card_crossVerts_le hz) ?_ hδ
  · intro K'
    refine ⟨((k + ℓ + 1) * 4 ^ K' * 2 ^ (k + ℓ) * (k * ℓ) : ℝ), ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn W hW
    have h := crossCount_extension_le (V := Fin n) (Fintype.card_fin n) hn hα0 hk hl hθ W
    have h4 : ((k + ℓ + 1) * 4 ^ #W * 2 ^ (k + ℓ) * (k * ℓ) : ℝ) ≤
        ((k + ℓ + 1) * 4 ^ K' * 2 ^ (k + ℓ) * (k * ℓ) : ℝ) := by
      gcongr
      · norm_num
    have h' := h.trans (mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    convert h' using 4
    ext y
    simp only [Finset.mem_sdiff]

/-- **Lower tail of the faces of a split** with overwhelming probability, for `k, ℓ ≤ K` and
`α (K − 1) < 2`: at least `c n^{k+ℓ} n^{-α (C(k,2) + C(ℓ,2))}` faces,
`c = 1/(4 · 4^{k+ℓ} k! ℓ!)`. -/
theorem wop_splitCount_lower (hα0 : 0 < α) {k ℓ K : ℕ} (hk : k ≤ K) (hl : ℓ ≤ K)
    (hm : 1 ≤ k + ℓ) (hK : α * ((K : ℝ) - 1) < 2) :
    WOP (pw α) fun n G => 1 / (4 * 4 ^ (k + ℓ) * (k.factorial * ℓ.factorial)) *
      (n : ℝ) ^ (k + ℓ) * (pw α n : ℝ) ^ (k.choose 2 + ℓ.choose 2) ≤ splitCount k ℓ G := by
  set μ' := min α (2 * (1 - α * ((K : ℝ) - 1) / 2)) with hμ'
  have hμ'0 : 0 < μ' := lt_min hα0 (by linarith)
  have h1 := wop_pairCount_lower hα0 hk hl hm hK
  have h2 := wop_crossCount_le hα0 hk hl hK.le (half_pos hμ'0)
  set c : ℝ := 1 / (4 * 4 ^ (k + ℓ) * (k.factorial * ℓ.factorial)) with hc
  have hcp : 0 < c := by positivity
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(μ' / 2))) atTop (nhds 0) :=
    tendsto_natCast_rpow_neg (half_pos hμ'0)
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ (n : ℝ) ^ (-(μ' / 2)) ≤ c :=
    (eventually_ge_atTop 1).and (ht.eventually (ge_mem_nhds hcp))
  refine ((h1.and h2).and (wop_of_eventually hev)).mono ?_
  rintro n G ⟨⟨hP, hC⟩, hn1, hnc⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hQ : (n : ℝ) ^ (k + ℓ) * (pw α n : ℝ) ^ (k.choose 2 + ℓ.choose 2) =
      (n : ℝ) ^ (((k + ℓ : ℕ) : ℝ) - α * ((k.choose 2 + ℓ.choose 2 : ℕ) : ℝ)) := by
    rw [pw_pow hα0.le hn1, ← Real.rpow_natCast, ← Real.rpow_add hn0]
    congr 1; ring
  have hsplit := pairCount_le_splitCount_add k ℓ G
  have hc2 : 1 / (2 * 4 ^ (k + ℓ) * (k.factorial * ℓ.factorial)) = 2 * c := by
    simp only [c]; field_simp; ring
  rw [hc2, mul_assoc, hQ] at hP
  rw [mul_assoc, hQ]
  set Q := (n : ℝ) ^ (((k + ℓ : ℕ) : ℝ) - α * ((k.choose 2 + ℓ.choose 2 : ℕ) : ℝ))
  have hcross : (n : ℝ) ^ (((k + ℓ : ℕ) : ℝ) - α * ((k.choose 2 + ℓ.choose 2 : ℕ) : ℝ) - μ' +
      μ' / 2) ≤ c * Q := by
    rw [show ((k + ℓ : ℕ) : ℝ) - α * ((k.choose 2 + ℓ.choose 2 : ℕ) : ℝ) - μ' + μ' / 2 =
      (((k + ℓ : ℕ) : ℝ) - α * ((k.choose 2 + ℓ.choose 2 : ℕ) : ℝ)) + -(μ' / 2) by ring,
      Real.rpow_add hn0, mul_comm c]
    exact mul_le_mul_of_nonneg_left hnc (Real.rpow_nonneg hn0.le _)
  linarith

/-- **Lower tail of the face numbers** with overwhelming probability: if `1 ≤ m`,
`⌈m/2⌉ ≤ K` and `α (K − 1) < 2`, then `G(n, n^{-α})` has at least `c n^m n^{-α bal m}` faces
with `m` vertices. -/
theorem wop_faceCount_lower (hα0 : 0 < α) {m K : ℕ} (hm : 1 ≤ m) (hmK : (m + 1) / 2 ≤ K)
    (hK : α * ((K : ℝ) - 1) < 2) :
    WOP (pw α) fun n G => 1 / (4 * 4 ^ m * (((m + 1) / 2).factorial * (m / 2).factorial)) *
      (n : ℝ) ^ m * (pw α n : ℝ) ^ bal m ≤ faceCount m G := by
  have hkl : (m + 1) / 2 + m / 2 = m := by omega
  have h := wop_splitCount_lower hα0 (k := (m + 1) / 2) (ℓ := m / 2) hmK (by omega) (by omega) hK
  rw [hkl] at h
  refine h.mono fun n G hG => hG.trans ?_
  have := splitCount_le_faceCount (k := (m + 1) / 2) (m := m) (by omega) G
  rwa [show m - (m + 1) / 2 = m / 2 by omega] at this

/-! ### Theorem 28 -/

/-- **Theorem 28, first part, as printed** (with overwhelming probability). If `α d < 1` and
`i ≤ 2d + 1`, then for every `γ < 1 − α ⌊i/2⌋`, with overwhelming probability
`n^γ f_{i−1}(Z̃) ≤ f_i(Z̃)` for `Z̃ = Z̃(G)`, `G ∼ G(n, n^{-α})`; here `f_{i−1} = faceCount i` and
`f_i = faceCount (i + 1)`. In particular `f_i ≫ f_{i−1}`. -/
theorem theorem_28_lower_wop {d : ℕ} (hα0 : 0 < α) (hα : α * d < 1) {i : ℕ}
    (hi : i ≤ 2 * d + 1) {γ : ℝ} (hγ : γ < 1 - α * (i / 2 : ℕ)) :
    WOP (pw α) fun n G => (n : ℝ) ^ γ * faceCount i G ≤ faceCount (i + 1) G := by
  have hlow := wop_faceCount_lower hα0 (m := i + 1) (K := d + 1) (by omega) (by omega)
    (by push_cast; linarith)
  have hmono : ∀ j < i, α * ((j / 2 : ℕ) : ℝ) ≤ 1 := by
    intro j hj
    have : ((j / 2 : ℕ) : ℝ) ≤ d := by exact_mod_cast (show j / 2 ≤ d by omega)
    nlinarith
  refine wop_rpow_mul_le hα0 (M := i + 1) (A := bal (i + 1)) (C := (i : ℝ) + 1)
    (Φ := (i : ℝ) - α * bal i) (by positivity) ?_ hlow fun δ hδ =>
      wop_faceCount_le hα0.le i (fun k hk => phiPos_add_le_of_mono hα0.le hmono hk) hδ
  rw [bal_succ]
  push_cast
  linarith

/-- **Theorem 28, second part** (with overwhelming probability). If `i ≥ 1`,
`α (⌈(i+1)/2⌉ − 1) ≤ 2` and `α (⌊(i+1)/2⌋ − 1) ≤ 1`, then for every `γ < α ⌊i/2⌋ − 1`, with
overwhelming probability `n^γ f_i(Z̃) ≤ f_{i−1}(Z̃)`. -/
theorem theorem_28_upper_wop (hα0 : 0 < α) {i : ℕ} (hi : 1 ≤ i)
    (h1 : α * ((((i + 2) / 2 : ℕ) : ℝ) - 1) ≤ 2) (h2 : α * ((((i + 1) / 2 : ℕ) : ℝ) - 1) ≤ 1)
    {γ : ℝ} (hγ : γ < α * (i / 2 : ℕ) - 1) :
    WOP (pw α) fun n G => (n : ℝ) ^ γ * faceCount (i + 1) G ≤ faceCount i G := by
  have hlow := wop_faceCount_lower hα0 (m := i) (K := (i + 1) / 2) hi le_rfl (by linarith)
  refine wop_rpow_mul_le hα0 (M := i) (A := bal i) (C := ((i + 1 : ℕ) : ℝ) + 1)
    (Φ := ((i + 1 : ℕ) : ℝ) - α * bal (i + 1)) (by positivity) ?_ hlow fun δ hδ =>
      wop_faceCount_le hα0.le (i + 1)
        (fun k hk => phiPos_add_le_of_balanced hα0.le h1 h2 hk) hδ
  rw [bal_succ]
  push_cast
  linarith

/-- **Theorem 28, second part, at `i = 2d + 2`** (with overwhelming probability): for `d ≥ 1`,
`α < 1/d` and `γ < α (d + 1) − 1`, with overwhelming probability
`n^γ f_{2d+2}(Z̃) ≤ f_{2d+1}(Z̃)`. -/
theorem theorem_28_upper_two_d_two_wop {d : ℕ} (hd : 1 ≤ d) (hα0 : 0 < α) (hα : α * d < 1)
    {γ : ℝ} (hγ : γ < α * (d + 1) - 1) :
    WOP (pw α) fun n G => (n : ℝ) ^ γ * faceCount (2 * d + 3) G ≤ faceCount (2 * d + 2) G := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hα1 : α ≤ α * d := by nlinarith
  have h := theorem_28_upper_wop hα0 (i := 2 * d + 2) (by omega)
    (by rw [show (2 * d + 2 + 2) / 2 = d + 2 by omega]; push_cast; linarith)
    (by rw [show (2 * d + 2 + 1) / 2 = d + 1 by omega]; push_cast; linarith)
    (γ := γ) (by rw [show (2 * d + 2) / 2 = d + 1 by omega]; push_cast; linarith)
  simpa using h

/-- **Theorem 28, first part, for `Z`** (with overwhelming probability), for `1 ≤ i ≤ 2d + 1`. -/
theorem theorem_28_lower_Z_wop {d : ℕ} (hα0 : 0 < α) (hα : α * d < 1) {i : ℕ} (hi1 : 1 ≤ i)
    (hi : i ≤ 2 * d + 1) {γ : ℝ} (hγ : γ < 1 - α * (i / 2 : ℕ)) :
    WOP (pw α) fun n G => (n : ℝ) ^ γ * zFaceCount i G ≤ zFaceCount (i + 1) G :=
  (theorem_28_lower_wop hα0 hα hi hγ).mono fun n G h => by
    rw [faceCount_eq_two_mul G hi1, faceCount_eq_two_mul G (by omega)] at h
    unfold zFaceCount
    linarith

/-- **Theorem 28, second part, for `Z`** (with overwhelming probability). -/
theorem theorem_28_upper_Z_wop (hα0 : 0 < α) {i : ℕ} (hi : 1 ≤ i)
    (h1 : α * ((((i + 2) / 2 : ℕ) : ℝ) - 1) ≤ 2) (h2 : α * ((((i + 1) / 2 : ℕ) : ℝ) - 1) ≤ 1)
    {γ : ℝ} (hγ : γ < α * (i / 2 : ℕ) - 1) :
    WOP (pw α) fun n G => (n : ℝ) ^ γ * zFaceCount (i + 1) G ≤ zFaceCount i G :=
  (theorem_28_upper_wop hα0 hi h1 h2 hγ).mono fun n G h => by
    rw [faceCount_eq_two_mul G hi, faceCount_eq_two_mul G (by omega)] at h
    unfold zFaceCount
    linarith

/-- **Theorem 28, second part, for `Z` at `i = 2d + 2`** (with overwhelming probability). -/
theorem theorem_28_upper_two_d_two_Z_wop {d : ℕ} (hd : 1 ≤ d) (hα0 : 0 < α) (hα : α * d < 1)
    {γ : ℝ} (hγ : γ < α * (d + 1) - 1) :
    WOP (pw α) fun n G => (n : ℝ) ^ γ * zFaceCount (2 * d + 3) G ≤ zFaceCount (2 * d + 2) G :=
  (theorem_28_upper_two_d_two_wop hd hα0 hα hγ).mono fun n G h => by
    rw [faceCount_eq_two_mul G (by omega), faceCount_eq_two_mul G (by omega)] at h
    unfold zFaceCount
    linarith

end RandomInvolution
