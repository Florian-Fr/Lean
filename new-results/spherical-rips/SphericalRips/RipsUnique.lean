import SphericalRips.RipsUniqueCycle
import SphericalRips.RipsPentagon

/-!
# Uniqueness of the critical pentagon configuration

Manuscript, Proposition `prop:pentstress`, paragraphs "The cycle block" and "The value of
α", and its closing sentence: once the graph of non-tight pairs of `d + 3` unit vectors in `ℝ^d`
is a single five-cycle (all other pairs tight at `-α`) and the points carry a dependence
`∑ pᵢ xᵢ = 0`, `∑ pᵢ = 1`, then
* every cycle entry equals `g (1 + α) - α`, `g = (√5 - 1)/2` (`cycle_entries_golden`);
* `α = α*_n = 1/(d - 3 + √5)` (`alpha_eq_critA`);
* the Gram matrix is determined, and the configuration is congruent to `X^*_d` by a linear
  isometry of `ℝ^d` and a relabelling (`eq_crit_of_fiveCycleTight`).

The critical configuration `X^*_d` itself satisfies these hypotheses
(`crit_fiveCycleTight`), so the statement is not vacuous.

Here `d = k + 2` (`n = k + 1`), matching `crit k : Idx k → ℝ^{k+2}` of `RipsCritical`.

Departure from the manuscript: the manuscript reaches the five-cycle structure inside the proof
of Proposition `prop:pentstress` (single odd cycle, positive semidefinite stress, cycle length
five, points off the cycle tight to all others). Here the five-cycle structure is the hypothesis
`FiveCycleTight`; `RipsUniqueStress` derives it from the stress ("the points off the cycle"),
and `RipsUniqueBridge` combines this with the pentagon-threshold modules into the full
Proposition `prop:pentstress`.
-/

noncomputable section

open Finset Module Real
open scoped RealInnerProductSpace

namespace SphericalRips

section Defs

variable {ι : Type*}

/-- `{i, j}` is an edge of the five-cycle `c 0, c 1, …, c 4`. -/
def IsCycEdge (c : Fin 5 → ι) (i j : ι) : Prop :=
  ∃ t : Fin 5, (i = c t ∧ j = c (t + 1)) ∨ (i = c (t + 1) ∧ j = c t)

/-- The graph of non-tight pairs of `x` (pairs with inner product `> -α`) is exactly the
five-cycle `c`; every other pair of distinct labels is tight (`⟪xᵢ, xⱼ⟫ = -α`). -/
def FiveCycleTight {m : ℕ} (x : ι → Eu m) (α : ℝ) (c : Fin 5 → ι) : Prop :=
  (∀ i j, i ≠ j → ¬ IsCycEdge c i j → ⟪x i, x j⟫ = -α) ∧
    ∀ t, -α < ⟪x (c t), x (c (t + 1))⟫

theorem isCycEdge_symm {c : Fin 5 → ι} {i j : ι} (h : IsCycEdge c i j) : IsCycEdge c j i := by
  obtain ⟨t, h | h⟩ := h
  · exact ⟨t, Or.inr ⟨h.2, h.1⟩⟩
  · exact ⟨t, Or.inl ⟨h.2, h.1⟩⟩

theorem isCycEdge_mem_range {c : Fin 5 → ι} {i j : ι} (h : IsCycEdge c i j) :
    i ∈ Set.range c := by
  obtain ⟨t, h | h⟩ := h
  · exact ⟨t, h.1.symm⟩
  · exact ⟨t + 1, h.1.symm⟩

theorem isCycEdge_apply_iff {c : Fin 5 → ι} (hc : Function.Injective c) (t u : Fin 5) :
    IsCycEdge c (c t) (c u) ↔ (u = t + 1 ∨ t = u + 1) := by
  constructor
  · rintro ⟨v, h | h⟩
    · left; rw [hc h.1, hc h.2]
    · right; rw [hc h.1, hc h.2]
  · rintro (h | h)
    · exact ⟨t, Or.inl ⟨rfl, by rw [h]⟩⟩
    · exact ⟨u, Or.inr ⟨by rw [h], rfl⟩⟩

end Defs

/-! ## The augmented vectors `(xᵢ, √α)` -/

section Aug

variable {m : ℕ} {ι : Type*}

/-- The augmented vector `(x, √α) ∈ ℝ^{m+1}`; its inner products are `⟪x, y⟫ + α`. -/
def aug (α : ℝ) (x : Eu m) : Eu (m + 1) := app x (√α)

theorem inner_aug {α : ℝ} (hα : 0 ≤ α) (x y : Eu m) :
    ⟪aug α x, aug α y⟫ = ⟪x, y⟫ + α := by
  rw [aug, aug, inner_app, Real.mul_self_sqrt hα]

end Aug

/-! ## The cycle entries -/

section Main

variable {k : ℕ} {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- Two points two steps apart on the cycle are tight. -/
theorem FiveCycleTight.two {m : ℕ} {x : ι → Eu m} {α : ℝ} {c : Fin 5 → ι}
    (h : FiveCycleTight x α c) (hc : Function.Injective c) (t : Fin 5) :
    ⟪x (c t), x (c (t + 2))⟫ = -α := by
  apply h.1
  · intro e; have := hc e
    have : ∀ t : Fin 5, t ≠ t + 2 := by decide
    exact this t (hc e)
  · rw [isCycEdge_apply_iff hc]
    have : ∀ t : Fin 5, ¬ (t + 2 = t + 1 ∨ t = t + 2 + 1) := by decide
    exact this t

/-- **The cycle block** (Proposition `prop:pentstress`): if `d + 3 = k + 5` unit vectors of
`ℝ^{k+2}` have the five-cycle `c` as their graph of non-tight pairs, every cycle entry equals
`g (1 + α) - α`, `g = (√5 - 1)/2`. -/
theorem cycle_entries_golden (hcard : Fintype.card ι = k + 5) (x : ι → Eu (k + 2))
    (hx : IsUnit x) {α : ℝ} (hα : 0 < α) {c : Fin 5 → ι} (hc : Function.Injective c)
    (h : FiveCycleTight x α c) :
    ∀ t, ⟪x (c t), x (c (t + 1))⟫ = goldG * (1 + α) - α := by
  classical
  have hxx : ∀ i, ⟪x i, x i⟫ = 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, hx i, one_pow]
  set X : ι → Eu (k + 3) := fun i => aug α (x i) with hX
  have hXX : ∀ i j, ⟪X i, X j⟫ = ⟪x i, x j⟫ + α := fun i j => inner_aug hα.le _ _
  -- the singletons
  let Sg := {i // i ∉ Set.range c}
  let Z : Sg → Eu (k + 3) := fun i => X i.1
  have hZtight : ∀ (i : Sg) (j : ι), i.1 ≠ j → ⟪X i.1, X j⟫ = 0 := by
    intro i j hij
    rw [hXX, h.1 _ _ hij (fun e => i.2 (isCycEdge_mem_range e))]; ring
  have hZli : LinearIndependent ℝ Z := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro i e
      have := hXX i.1 i.1
      rw [show X i.1 = Z i from rfl, e, inner_zero_left, hxx] at this; linarith
    · intro i j hij
      exact hZtight i j.1 (fun e => hij (Subtype.ext e))
  have hcardSg : Fintype.card Sg = k := by
    have h1 : Fintype.card Sg = Fintype.card ι - Fintype.card (Set.range c) :=
      Fintype.card_subtype_compl _
    rw [h1, Set.card_range_of_injective hc, hcard]; simp
  set K := (Submodule.span ℝ (Set.range Z))ᗮ with hK
  have hKrank : finrank ℝ K ≤ 3 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (Set.range Z))
    rw [finrank_span_eq_card hZli, hcardSg, finrank_euclideanSpace_fin] at h1
    rw [hK]; omega
  -- the cycle vectors
  set V : Fin 5 → Eu (k + 3) := fun t => X (c t) with hV
  have hVK : ∀ t, V t ∈ K := by
    intro t
    rw [hK, Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i, rfl⟩ := hu
      exact hZtight i _ (fun e => i.2 ⟨t, e.symm⟩)
    | zero => exact inner_zero_left _
    | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
    | smul r u _ hu => rw [real_inner_smul_left, hu, mul_zero]
  have hblock : CycleBlock V (1 + α) :=
    ⟨fun t => by simp only [hV, hXX, hxx],
      fun t => by simp only [hV, hXX, h.two hc]; ring,
      fun t => by simp only [hV, hXX]; linarith [h.2 t]⟩
  have hH : ∀ t, ⟪(app 0 (√α) : Eu (k + 3)), V t⟫ = α := by
    intro t
    simp only [hV, hX, aug, inner_app, inner_zero_left, zero_add, Real.mul_self_sqrt hα.le]
  have := cycle_block_golden hblock (by linarith) K hKrank hVK _ hα.ne' hH
  intro t
  have e := this t
  simp only [hV, hXX] at e
  linarith

/-- Reading off the Gram matrix from `FiveCycleTight` and the cycle entries. -/
theorem inner_eq_of_fiveCycleTight (hcard : Fintype.card ι = k + 5) (x : ι → Eu (k + 2))
    (hx : IsUnit x) {α : ℝ} (hα : 0 < α) {c : Fin 5 → ι} (hc : Function.Injective c)
    (h : FiveCycleTight x α c) (i j : ι) :
    ⟪x i, x j⟫ = (open Classical in
      if i = j then 1 else if IsCycEdge c i j then goldG * (1 + α) - α else -α) := by
  classical
  have hg := cycle_entries_golden hcard x hx hα hc h
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; rw [real_inner_self_eq_norm_sq, hx i, one_pow]
  · simp only [hij, ↓reduceIte]
    by_cases he : IsCycEdge c i j
    · simp only [he, ↓reduceIte]
      obtain ⟨t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := he
      · exact hg t
      · rw [real_inner_comm]; exact hg t
    · simp only [he, ↓reduceIte]; exact h.1 i j hij he

/-- **The value of `α`** (Proposition `prop:pentstress`): with a dependence `∑ pᵢ xᵢ = 0`,
`∑ pᵢ = 1`, the pair bound is `α = 1/(k - 1 + √5) = α*_{k+1}`. -/
theorem alpha_eq_critA (hcard : Fintype.card ι = k + 5) (x : ι → Eu (k + 2))
    (hx : IsUnit x) {α : ℝ} (hα : 0 < α) {c : Fin 5 → ι} (hc : Function.Injective c)
    (h : FiveCycleTight x α c) (p : ι → ℝ) (hp1 : ∑ i, p i = 1)
    (hp0 : ∑ i, p i • x i = 0) : α = critA k := by
  classical
  have hG := inner_eq_of_fiveCycleTight hcard x hx hα hc h
  -- the rows `∑ᵢ pᵢ (⟪xⱼ, xᵢ⟫ + α) = α`
  have row : ∀ j, ∑ i, p i * (⟪x j, x i⟫ + α) = α := by
    intro j
    have e1 : ∑ i, p i * ⟪x j, x i⟫ = 0 := by
      have := congrArg (fun v => ⟪x j, v⟫) hp0
      simpa [inner_sum, real_inner_smul_right, mul_comm] using this
    simp only [mul_add, sum_add_distrib, e1, ← sum_mul, hp1]; ring
  set R : Finset ι := univ.image c with hR
  have hsplit : ∀ f : ι → ℝ, ∑ i, f i = ∑ t, f (c t) + ∑ i ∈ Rᶜ, f i := by
    intro f
    rw [← sum_add_sum_compl R f, hR, sum_image (fun a _ b _ e => hc e)]
  have hnotR : ∀ i, i ∈ Rᶜ ↔ i ∉ Set.range c := by
    intro i; simp [hR]
  -- singleton rows
  have hsing : ∀ j ∈ Rᶜ, p j * (1 + α) = α := by
    intro j hj
    have hj' := (hnotR j).mp hj
    have hr := row j
    rw [sum_eq_single j] at hr
    · rw [hG j j] at hr; simpa using hr
    · intro i _ hij
      rw [hG j i, ite_eq_right (Ne.symm hij),
        ite_eq_right (fun e => hj' (isCycEdge_mem_range e))]; ring
    · simp
  -- cycle rows
  have hcyc : ∀ t, ∑ u, p (c u) * (⟪x (c t), x (c u)⟫ + α) = α := by
    intro t
    have hr := row (c t)
    rw [hsplit (fun i => p i * (⟪x (c t), x i⟫ + α))] at hr
    have : ∑ i ∈ Rᶜ, p i * (⟪x (c t), x i⟫ + α) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have hi' := (hnotR i).mp hi
      have hne : c t ≠ i := fun e => hi' ⟨t, e⟩
      rw [hG, ite_eq_right hne,
        ite_eq_right (fun e => hi' (isCycEdge_mem_range (isCycEdge_symm e)))]
      ring
    rw [this, add_zero] at hr
    exact hr
  have hval : ∀ t u, ⟪x (c t), x (c u)⟫ + α =
      if u = t then 1 + α else if (u = t + 1 ∨ t = u + 1) then goldG * (1 + α) else 0 := by
    intro t u
    rw [hG]
    by_cases htu : u = t
    · subst htu; simp
    · rw [ite_eq_right (fun e => htu (hc e).symm), ite_eq_right htu, isCycEdge_apply_iff hc]
      split_ifs <;> ring
  simp only [hval] at hcyc
  set S := ∑ t, p (c t) with hS
  have hsum5 : (1 + α) * √5 * S = 5 * α := by
    have h0 := hcyc 0; have h1 := hcyc 1; have h2 := hcyc 2; have h3 := hcyc 3
    have h4 := hcyc 4
    simp only [Fin.sum_univ_five] at h0 h1 h2 h3 h4 hS
    norm_num at h0 h1 h2 h3 h4
    rw [hS, ← one_add_two_goldG]
    linear_combination h0 + h1 + h2 + h3 + h4
  have hRc : ∑ i ∈ Rᶜ, p i * (1 + α) = k * α := by
    rw [sum_congr rfl hsing, sum_const, nsmul_eq_mul]
    congr 1
    have : Rᶜ.card = k := by
      rw [card_compl, hR, card_image_of_injective _ hc, hcard]; simp
    rw [this]
  have htot := hsplit p
  rw [hp1] at htot
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hkey : 1 + α = α * (k + √5) := by
    have e2 : (∑ i ∈ Rᶜ, p i) * (1 + α) = k * α := by rw [sum_mul]; exact hRc
    have : (1 + α) * √5 = (1 + α) * √5 * (S + ∑ i ∈ Rᶜ, p i) := by rw [← htot]; ring
    have h6 : √5 * ((1 + α) - α * (k + √5)) = 0 := by
      linear_combination this + hsum5 + √5 * e2 - α * h5
    rcases mul_eq_zero.mp h6 with h' | h'
    · have := two_lt_sqrt5; linarith
    · linarith
  rw [critA_eq]
  have hpos : 0 < (k : ℝ) - 1 + √5 := by
    have := two_lt_sqrt5; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  field_simp
  linarith

end Main

/-! ## The critical configuration satisfies the hypotheses -/

section Crit

/-- The five ring labels of `X^*` (the pentagon, lifted `k` times). -/
def ringIdx : (k : ℕ) → Fin 5 → Idx k
  | 0 => id
  | k + 1 => fun t => some (ringIdx k t)

theorem ringIdx_injective : ∀ k, Function.Injective (ringIdx k)
  | 0 => Function.injective_id
  | k + 1 => fun _ _ e => ringIdx_injective k (Option.some_injective _ e)

theorem inner_poly5 (i j : Fin 5) :
    ⟪poly 5 i, poly 5 j⟫ =
      if i = j then 1 else if (j = i + 1 ∨ i = j + 1) then c1 else c2 := by
  rw [poly, poly, inner_polyZ]
  have e : ∀ r : ℤ, cos (2 * π * (r : ℝ) / ((5 : ℕ) : ℝ)) = cos (2 * π * r / 5) := by
    intro r; norm_num
  rw [show ((i.val : ℤ) : ℝ) - ((j.val : ℤ) : ℝ) = (((i.val : ℤ) - j.val : ℤ) : ℝ) by
    push_cast; ring, e, cos_fifth']
  fin_cases i <;> fin_cases j <;> simp

theorem c2_eq_neg_cos : c2 = -cos (π / 5) := by rw [c2_eq, Real.cos_pi_div_five]; ring

theorem pentagon_fiveCycleTight : FiveCycleTight (poly 5) (critA 0) id := by
  have hc : c2 = -critA 0 := by rw [c2_eq_neg_cos]; rfl
  refine ⟨fun i j hij he => ?_, fun t => ?_⟩
  · rw [inner_poly5, ite_eq_right hij, ite_eq_right, hc]
    rwa [← isCycEdge_apply_iff Function.injective_id i j]
  · rw [inner_poly5, ite_eq_right (by revert t; decide)]
    simp only [id, true_or, ↓reduceIte]
    rw [← hc, c1_eq, c2_eq]
    have := two_lt_sqrt5; linarith

/-- The lift preserves the five-cycle structure. -/
theorem lift_fiveCycleTight {m : ℕ} {ι : Type*} {x : ι → Eu m} {a h : ℝ} {c : Fin 5 → ι}
    (hx : FiveCycleTight x a c) (hrel : h * (1 + a) = a) (hh : h ^ 2 < 1) :
    FiveCycleTight (lift h x) h (fun t => some (c t)) := by
  refine ⟨fun i j hij he => ?_, fun t => ?_⟩
  · rcases i with _ | i <;> rcases j with _ | j
    · exact absurd rfl hij
    · exact inner_lift_none_some x j
    · exact inner_lift_some_none x i
    · have hne : i ≠ j := fun e => hij (by rw [e])
      have hne' : ¬ IsCycEdge c i j := by
        rintro ⟨t, h' | h'⟩
        · exact he ⟨t, Or.inl ⟨by rw [h'.1], by rw [h'.2]⟩⟩
        · exact he ⟨t, Or.inr ⟨by rw [h'.1], by rw [h'.2]⟩⟩
      exact inner_lift_tight x hrel hh.le (hx.1 i j hne hne')
  · rw [inner_lift_some_some x hh.le]
    have := hx.2 t
    have hpos : 0 < 1 - h ^ 2 := by linarith
    have key : (1 - h ^ 2) * ⟪x (c t), x (c (t + 1))⟫ + h ^ 2 + h =
        (1 - h ^ 2) * (⟪x (c t), x (c (t + 1))⟫ + a) := by linear_combination (1 + h) * hrel
    have : 0 < (1 - h ^ 2) * (⟪x (c t), x (c (t + 1))⟫ + a) := mul_pos hpos (by linarith)
    linarith

theorem crit_fiveCycleTight : ∀ k, FiveCycleTight (crit k) (critA k) (ringIdx k)
  | 0 => pentagon_fiveCycleTight
  | k + 1 => by
    have h1 := critA_lt_one k
    have h0 := critA_pos (k + 1)
    exact lift_fiveCycleTight (crit_fiveCycleTight k) (critA_rel k) (by nlinarith)

/-- A positively stressed configuration carries a dependence with total weight one. -/
theorem exists_dep_of_posStressed {m : ℕ} {ι : Type*} [Fintype ι] {x : ι → Eu m} {a : ℝ}
    (ha : 0 < a) (hs : PosStressed x a) [Nonempty ι] :
    ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧ ∑ i, p i • x i = 0 := by
  obtain ⟨w, hw, hdeg⟩ := hs
  have h0 := sum_degree_smul_eq_zero x (by linarith) hw
  set T := ∑ i, ∑ j, w i j with hT
  have hTpos : 0 < T := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact lt_of_lt_of_le (hdeg i)
      (single_le_sum (fun j _ => (hdeg j).le) (mem_univ i))
  refine ⟨fun i => (∑ j, w i j) / T, fun i => div_pos (hdeg i) hTpos, ?_, ?_⟩
  · rw [← sum_div, div_self hTpos.ne']
  · simp_rw [div_eq_inv_mul, ← smul_smul]; rw [← smul_sum, h0, smul_zero]

theorem crit_dep (k : ℕ) :
    ∃ p : Idx k → ℝ, (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧ ∑ i, p i • crit k i = 0 :=
  exists_dep_of_posStressed (critA_pos k) (crit_props k).2.2.2.2.2

end Crit

/-! ## Relabelling and congruence -/

section Congruence

/-- Extending a matching of two injections of `Fin 5` to a bijection of finite types of equal
size. -/
theorem exists_equiv_extend_fin5 {α β : Type*} [Fintype α] [Fintype β]
    (hcard : Fintype.card α = Fintype.card β) (f : Fin 5 → α) (g : Fin 5 → β)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ σ : α ≃ β, ∀ t, σ (f t) = g t := by
  classical
  have hαt : Fintype.card α = (univ : Finset β).card := by rw [card_univ, hcard]
  let F : α → β := g ∘ Function.invFun f
  obtain ⟨e, he⟩ := Set.MapsTo.exists_equiv_extend_of_card_eq (s := Set.range f) (f := F) hαt
    (fun _ _ => Finset.mem_coe.mpr (mem_univ _))
    (by
      rintro _ ⟨t, rfl⟩ _ ⟨u, rfl⟩ h
      simp only [F, Function.comp_apply, Function.leftInverse_invFun hf _] at h
      rw [hg h])
  refine ⟨e.trans (Equiv.subtypeUnivEquiv (fun _ => mem_univ _)), fun t => ?_⟩
  have := he (f t) ⟨t, rfl⟩
  simp only [F, Function.comp_apply, Function.leftInverse_invFun hf _] at this
  simpa using this

theorem isCycEdge_equiv {α β : Type*} (σ : α ≃ β) {f : Fin 5 → α} {g : Fin 5 → β}
    (hσ : ∀ t, σ (f t) = g t) (a b : α) : IsCycEdge g (σ a) (σ b) ↔ IsCycEdge f a b := by
  simp only [IsCycEdge, ← hσ, σ.apply_eq_iff_eq]

/-- **Uniqueness of the critical configuration** (Proposition `prop:pentstress`, final steps;
equality case of Theorem `thm:pent`). Let `k + 5 = d + 3` unit vectors `x` of `ℝ^{k+2}`, with
`α > 0`, have the five-cycle `c` as their graph of non-tight pairs (every other pair at inner
product `-α`), and let `∑ pᵢ xᵢ = 0` with `∑ pᵢ = 1`. Then `α = α*_{k+1}` (diameter `r*_{k+1}`),
and `x` is the critical pentagon configuration `X^*_{k+2}` up to a linear isometry of `ℝ^{k+2}`
and a relabelling. -/
theorem eq_crit_of_fiveCycleTight {k : ℕ} {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι = k + 5) (x : ι → Eu (k + 2)) (hx : IsUnit x) {α : ℝ}
    (hα : 0 < α) {c : Fin 5 → ι} (hc : Function.Injective c) (h : FiveCycleTight x α c)
    (hdep : ∃ p : ι → ℝ, ∑ i, p i = 1 ∧ ∑ i, p i • x i = 0) :
    α = alphaStar (k + 1) ∧
      ∃ σ : Idx k ≃ ι, ∃ T : Eu (k + 2) ≃ₗᵢ[ℝ] Eu (k + 2), ∀ i, T (crit k i) = x (σ i) := by
  classical
  obtain ⟨p, hp1, hp0⟩ := hdep
  have hαeq := alpha_eq_critA hcard x hx hα hc h p hp1 hp0
  refine ⟨hαeq.trans (critA_eq_alphaStar k), ?_⟩
  obtain ⟨σ, hσ⟩ := exists_equiv_extend_fin5 (by rw [card_idx, hcard]) (ringIdx k) c
    (ringIdx_injective k) hc
  refine ⟨σ, ?_⟩
  apply exists_linearIsometryEquiv_of_inner_eq
  intro a b
  obtain ⟨q, -, hq1, hq0⟩ := crit_dep k
  have hX := inner_eq_of_fiveCycleTight (card_idx k) (crit k) (crit_props k).1
    (critA_pos k) (ringIdx_injective k) (crit_fiveCycleTight k) a b
  have hY := inner_eq_of_fiveCycleTight hcard x hx hα hc h (σ a) (σ b)
  rw [hX, hY, isCycEdge_equiv σ hσ, σ.apply_eq_iff_eq, hαeq]

/-- The hypotheses of `eq_crit_of_fiveCycleTight` are satisfied by `X^*` itself. -/
theorem crit_satisfies_fiveCycle (k : ℕ) :
    Fintype.card (Idx k) = k + 5 ∧ IsUnit (crit k) ∧ 0 < critA k ∧
      Function.Injective (ringIdx k) ∧ FiveCycleTight (crit k) (critA k) (ringIdx k) ∧
      ∃ p : Idx k → ℝ, ∑ i, p i = 1 ∧ ∑ i, p i • crit k i = 0 := by
  obtain ⟨p, -, hp1, hp0⟩ := crit_dep k
  exact ⟨card_idx k, (crit_props k).1, critA_pos k, ringIdx_injective k,
    crit_fiveCycleTight k, p, hp1, hp0⟩

/-- The cycle entries of `X^*`: consecutive ring points have inner product
`g (1 + α*) - α*`. -/
theorem crit_cycle_entries (k : ℕ) (t : Fin 5) :
    ⟪crit k (ringIdx k t), crit k (ringIdx k (t + 1))⟫ = goldG * (1 + critA k) - critA k :=
  cycle_entries_golden (card_idx k) (crit k) (crit_props k).1 (critA_pos k)
    (ringIdx_injective k) (crit_fiveCycleTight k) t

end Congruence

end SphericalRips
