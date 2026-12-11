module

public import AdmissiblePrescribable.Spaces.BKModel
public import TopComb.Spaces.Join
public import AdmissiblePrescribable.Spaces.Model

@[expose] public section

/-!
# Proposition A.1: the Bousfield–Kan model of `hocolim(G)` is the join `𝓗`

Blueprint App. A. The map `ε` on the disjoint union `⊔_φ G(φ) × |Δ(Q_{⪯φ})|`,
`(φ, x, p) ↦ (p(1̂) x, p|_{Q_{≺1̂}})`, induces an `𝔖_r`-homeomorphism
`hocolim G ≃ₜ X_{N,k₁} * Y = 𝓗` (`HocolimG.homeomorph`, `HocolimG.homeomorph_equivariant`).
On the `φ`-summand with `φ ≺ 1̂` the point `x` is `0` and `p(1̂) = 0`, so this is the
blueprint's `(pt, p) ↦ (0, p)`.

* `epsTotal`, `epsTotal_mem`, `epsTotal_rel`: `ε` lands in `𝓗` and respects `∼`;
* `HocolimG.eps`: the induced map; `HocolimG.eps_injective` (normal forms: every class has a
  representative on the `1̂`-summand, unique up to the choice of `x` when `p(1̂) = 0`),
  `HocolimG.eps_surjective` (join coordinates, Lemma 3.4), `HocolimG.continuous_eps`;
* `HocolimG.homeomorph`: compact to Hausdorff;
* `exists_srMap_HocolimG_iff`: `𝔖_r`-maps `hocolim G → S(W_r^{⊕d})` correspond to `𝔖_r`-maps
  `𝓗 → S(W_r^{⊕d})` in the sense of `IsSrMap`.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable
open TopComb

/-! ### Order complexes `|Δ(S_{⪯φ})|` -/

section General

variable {R : Type*} [Fintype R]

theorem OrderCxLe_le_one {S : Set R} {le : R → R → Prop} {φ : R} {y : R → ℝ}
    (hy : y ∈ OrderCxLe S le φ) (ψ : R) : y ψ ≤ 1 := by
  rw [← hy.2.2.1]
  exact Finset.single_le_sum (fun χ _ => hy.1 χ) (mem_univ ψ)

theorem isClosed_OrderCxLe (S : Set R) (le : R → R → Prop) (φ : R) :
    IsClosed (OrderCxLe S le φ) := by
  classical
  have h1 : IsClosed {y : R → ℝ | ∀ ψ, 0 ≤ y ψ} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun ψ => isClosed_le continuous_const (continuous_apply ψ)
  have h2 : IsClosed {y : R → ℝ | ∀ ψ, ¬ (ψ ∈ S ∧ le ψ φ) → y ψ = 0} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun ψ => ?_
    by_cases h : ψ ∈ S ∧ le ψ φ
    · simp [h]
    · simpa [h] using isClosed_eq (continuous_apply ψ) continuous_const
  have h3 : IsClosed {y : R → ℝ | ∑ ψ, y ψ = 1} :=
    isClosed_eq (continuous_finsetSum _ fun ψ _ => continuous_apply ψ) continuous_const
  have h4 : IsClosed {y : R → ℝ | ∀ ψ χ, ¬ (le ψ χ ∨ le χ ψ) → y ψ * y χ = 0} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun ψ => isClosed_iInter fun χ => ?_
    by_cases h : le ψ χ ∨ le χ ψ
    · simp [h]
    · exact isClosed_iInter fun _ => isClosed_eq
        (by fun_prop : Continuous fun y : R → ℝ => y ψ * y χ) continuous_const
  have : OrderCxLe S le φ = {y | ∀ ψ, 0 ≤ y ψ} ∩ {y | ∀ ψ, ¬ (ψ ∈ S ∧ le ψ φ) → y ψ = 0} ∩
      {y | ∑ ψ, y ψ = 1} ∩ {y | ∀ ψ χ, ¬ (le ψ χ ∨ le χ ψ) → y ψ * y χ = 0} := by
    ext y
    simp only [OrderCxLe, Set.mem_inter_iff, Set.mem_ofPred_eq, mul_eq_zero]
    constructor
    · rintro ⟨h0, hS, hs, hc⟩
      refine ⟨⟨⟨h0, fun ψ hψ => ?_⟩, hs⟩, fun ψ χ hψχ => ?_⟩
      · by_contra h
        exact hψ (hS ψ h)
      · by_contra h
        push Not at h
        exact hψχ (hc ψ χ h.1 h.2)
    · rintro ⟨⟨⟨h0, hS⟩, hs⟩, hc⟩
      refine ⟨h0, fun ψ hψ => ?_, hs, fun ψ χ hψ hχ => ?_⟩
      · by_contra h
        exact hψ (hS ψ h)
      · by_contra h
        rcases hc ψ χ h with h' | h'
        · exact hψ h'
        · exact hχ h'
  rw [this]
  exact ((h1.inter h2).inter h3).inter h4

theorem isCompact_OrderCxLe (S : Set R) (le : R → R → Prop) (φ : R) :
    IsCompact (OrderCxLe S le φ) :=
  (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset (isClosed_OrderCxLe S le φ)
    fun _y hy ψ _ => ⟨hy.1 ψ, OrderCxLe_le_one hy ψ⟩

end General

variable {r N : ℕ} {dd : Fin r → ℕ}

/-! ### The order on `Q` near `1̂` -/

theorem pre_top (φ : Fin r → Fin (r + 1)) : Pre φ top := fun _ => Fin.zero_le _

theorem eq_top_of_pre_top {φ : Fin r → Fin (r + 1)} (h : Pre top φ) : φ = top :=
  funext fun i => le_antisymm (h i) (Fin.zero_le _)

/-- A point of `|Δ(Q_{⪯φ})|` with `φ ≠ 1̂` vanishes at `1̂`. -/
theorem OrderCxLe_top_eq_zero {φ : Fin r → Fin (r + 1)} (hφ : φ ≠ top)
    {y : (Fin r → Fin (r + 1)) → ℝ} (hy : y ∈ OrderCxLe (Q dd) Pre φ) : y top = 0 := by
  by_contra h
  exact hφ (eq_top_of_pre_top (hy.2.1 _ h).2)

theorem OrderCxLe_mono_top {φ : Fin r → Fin (r + 1)} {y : (Fin r → Fin (r + 1)) → ℝ}
    (hy : y ∈ OrderCxLe (Q dd) Pre φ) : y ∈ OrderCxLe (Q dd) Pre top :=
  ⟨hy.1, fun ψ h => ⟨(hy.2.1 ψ h).1, pre_top ψ⟩, hy.2.2⟩

/-- **Maximum of a chain.** A point of `|Δ(Q)|` that vanishes at `1̂` lies in `|Δ(Q_{⪯φ})|` for
some `φ ∈ Q_{≺1̂}` (the largest element of its support). -/
theorem exists_OrderCxLe_of_top_eq_zero {y : (Fin r → Fin (r + 1)) → ℝ}
    (hy : y ∈ OrderCxLe (Q dd) Pre top) (h0 : y top = 0) :
    ∃ φ ∈ Q dd, φ ≠ top ∧ y ∈ OrderCxLe (Q dd) Pre φ := by
  classical
  have hne : (supp y).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : ∑ ψ, y ψ = 0 := Finset.sum_eq_zero fun ψ _ => by
      by_contra hψ
      have := mem_supp.2 hψ
      simp [h] at this
    rw [hy.2.2.1] at this
    exact one_ne_zero this
  obtain ⟨φ, hφs, hmin⟩ := Finset.exists_min_image (supp y)
    (fun ψ : Fin r → Fin (r + 1) => ∑ i, (ψ i : ℕ)) hne
  have hφ := mem_supp.1 hφs
  refine ⟨φ, (hy.2.1 φ hφ).1, fun h => hφ (h ▸ h0), hy.1,
    fun ψ hψ => ⟨(hy.2.1 ψ hψ).1, ?_⟩, hy.2.2.1, hy.2.2.2⟩
  rcases hy.2.2.2 ψ φ hψ hφ with h | h
  · exact h
  · have hle : ∀ i ∈ (univ : Finset (Fin r)), (ψ i : ℕ) ≤ (φ i : ℕ) := fun i _ => h i
    have hsum := hmin ψ (mem_supp.2 hψ)
    have heq := (Finset.sum_eq_sum_iff_of_le hle).1 (le_antisymm (Finset.sum_le_sum hle) hsum)
    have : ψ = φ := funext fun i => Fin.ext (heq i (mem_univ i))
    rw [this]
    exact fun i => le_rfl

/-! ### The map `ε` -/

/-- `p|_{Q_{≺1̂}}`: the vector `p` with its `1̂`-coordinate set to `0`. -/
def restrictLt (p : (Fin r → Fin (r + 1)) → ℝ) : (Fin r → Fin (r + 1)) → ℝ :=
  fun ψ => if ψ = top then 0 else p ψ

theorem continuous_restrictLt :
    Continuous (restrictLt : ((Fin r → Fin (r + 1)) → ℝ) → (Fin r → Fin (r + 1)) → ℝ) := by
  refine continuous_pi fun ψ => ?_
  unfold restrictLt
  split_ifs
  · exact continuous_const
  · exact continuous_apply ψ

theorem omega2_restrictLt (p : (Fin r → Fin (r + 1)) → ℝ) :
    omega2 (restrictLt p) = omega2 p - p top := by
  classical
  unfold omega2 restrictLt
  rw [← Finset.add_sum_erase _ _ (mem_univ top), ← Finset.add_sum_erase _ _ (mem_univ top),
    ite_eq_left rfl, Finset.sum_congr rfl fun ψ hψ => ite_eq_right (Finset.ne_of_mem_erase hψ)]
  ring

/-- `ε` on the disjoint union: `(φ, x, p) ↦ (p(1̂) x, p|_{Q_{≺1̂}})`. -/
def epsTotal (a : BKTotal (Q dd) Pre (fun φ => GSet r N dd φ)) :
    (Fin r → Fin (N + 1) → ℝ) × ((Fin r → Fin (r + 1)) → ℝ) :=
  ((a.2.2 : (Fin r → Fin (r + 1)) → ℝ) top • (a.2.1 : Fin r → Fin (N + 1) → ℝ),
    restrictLt (a.2.2 : (Fin r → Fin (r + 1)) → ℝ))

theorem GSet_top : GSet r N dd top = X r N (k1 dd) := ite_eq_left rfl

theorem GSet_of_ne {φ : Fin r → Fin (r + 1)} (h : φ ≠ top) : GSet r N dd φ = {0} := ite_eq_right h

/-- On every summand, `p(1̂) x` has `ω₁ = p(1̂)`. -/
theorem omega1_epsTotal (hr : 1 ≤ r) (a : BKTotal (Q dd) Pre (fun φ => GSet r N dd φ)) :
    omega1 (epsTotal a).1 = (a.2.2 : (Fin r → Fin (r + 1)) → ℝ) top := by
  obtain ⟨⟨φ, hφ⟩, ⟨x, hx⟩, ⟨p, hp⟩⟩ := a
  simp only [epsTotal]
  rw [omega1_smul]
  by_cases h : φ = top
  · subst h
    rw [GSet_top] at hx
    rw [omega1_of_mem_X hr hx, mul_one]
  · rw [OrderCxLe_top_eq_zero h hp, zero_mul]

theorem epsTotal_mem (hr : 1 ≤ r) (a : BKTotal (Q dd) Pre (fun φ => GSet r N dd φ)) :
    epsTotal a ∈ Hocolim r N dd := by
  have h1 := omega1_epsTotal hr a
  obtain ⟨⟨φ, hφ⟩, ⟨x, hx⟩, ⟨p, hp⟩⟩ := a
  simp only [epsTotal] at h1 ⊢
  refine ⟨?_, ?_, ?_⟩
  · by_cases h : φ = top
    · subst h
      rw [GSet_top] at hx
      exact smul_mem_Cone hx (hp.1 _)
    · rw [GSet_of_ne h, Set.mem_singleton_iff] at hx
      rw [hx, smul_zero]
      exact zero_mem_Cone _
  · set B := restrictLt p
    have hs : omega2 B = 1 - p top := by rw [omega2_restrictLt, omega2, hp.2.2.1]
    have hB0 : ∀ ψ, 0 ≤ B ψ := fun ψ => by
      simp only [B, restrictLt]
      split_ifs
      · exact le_rfl
      · exact hp.1 ψ
    have hBs : ∀ ψ, B ψ ≠ 0 → ψ ≠ top ∧ p ψ ≠ 0 := fun ψ h => by
      simp only [B, restrictLt] at h
      split_ifs at h with hψ
      · exact absurd rfl h
      · exact ⟨hψ, h⟩
    rcases (show 0 ≤ omega2 B from Finset.sum_nonneg fun ψ _ => hB0 ψ).eq_or_lt with h0 | hpos
    · have : B = 0 := funext fun ψ =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun χ _ => hB0 χ)).1 h0.symm ψ (mem_univ ψ)
      rw [this]
      exact zero_mem_Cone _
    · refine Or.inr ⟨omega2 B, hpos, (omega2 B)⁻¹ • B, ⟨fun ψ => ?_, fun ψ hψ => ?_, ?_,
        fun ψ χ hψ hχ => ?_⟩, ?_⟩
      · exact mul_nonneg (inv_nonneg.2 hpos.le) (hB0 ψ)
      · have := hBs ψ (right_ne_zero_of_mul hψ)
        exact ⟨(hp.2.1 ψ this.2).1, this.1⟩
      · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        exact inv_mul_cancel₀ hpos.ne'
      · exact hp.2.2.2 ψ χ (hBs ψ (right_ne_zero_of_mul hψ)).2
          (hBs χ (right_ne_zero_of_mul hχ)).2
      · rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  · rw [h1, omega2_restrictLt, omega2, hp.2.2.1]
    ring

theorem epsTotal_rel {a b : BKTotal (Q dd) Pre (fun φ => GSet r N dd φ)}
    (h : BKRel (Q dd) Pre (fun φ => GSet r N dd φ) (GMap r N dd) a b) :
    epsTotal a = epsTotal b := by
  obtain ⟨hle, hx, hy⟩ := h
  simp only [epsTotal, hx, hy, GMap_val]
  split_ifs with he
  · rfl
  · have hb : (b.1 : Fin r → Fin (r + 1)) ≠ top := fun h =>
      he (h.trans (eq_top_of_pre_top (h ▸ hle)).symm)
    have := OrderCxLe_top_eq_zero hb b.2.2.2
    rw [hy] at this
    simp [this]

namespace HocolimG

/-- The map `ε : hocolim G → 𝓗` of Blueprint Prop. A.1. -/
def eps (hr : 1 ≤ r) (z : HocolimG r N dd) : Hocolim r N dd :=
  Quot.lift (fun a => ⟨epsTotal a, epsTotal_mem hr a⟩)
    (fun _ _ h => Subtype.ext (epsTotal_rel h)) z

theorem continuous_eps (hr : 1 ≤ r) : Continuous (eps (r := r) (N := N) (dd := dd) hr) := by
  refine continuous_quot_lift _ (Continuous.subtype_mk (continuous_sigma fun φ => ?_) _)
  simp only [epsTotal]
  refine Continuous.prodMk ?_ ?_
  · exact ((continuous_apply top).comp (continuous_subtype_val.comp continuous_snd)).smul
      (continuous_subtype_val.comp continuous_fst)
  · exact continuous_restrictLt.comp (continuous_subtype_val.comp continuous_snd)

/-- The class of a point `(1̂, x, p)` of the `1̂`-summand. -/
def mkTop (x : Fin r → Fin (N + 1) → ℝ) (hx : x ∈ X r N (k1 dd))
    (p : (Fin r → Fin (r + 1)) → ℝ) (hp : p ∈ OrderCxLe (Q dd) Pre top) : HocolimG r N dd :=
  Quot.mk _ ⟨⟨top, top_mem_Q dd⟩, ⟨x, GSet_top ▸ hx⟩, ⟨p, hp⟩⟩

theorem eps_mkTop (hr : 1 ≤ r) {x : Fin r → Fin (N + 1) → ℝ} (hx : x ∈ X r N (k1 dd))
    {p : (Fin r → Fin (r + 1)) → ℝ} (hp : p ∈ OrderCxLe (Q dd) Pre top) :
    (eps hr (mkTop x hx p hp) : (Fin r → Fin (N + 1) → ℝ) × ((Fin r → Fin (r + 1)) → ℝ)) =
      (p top • x, restrictLt p) := rfl

/-- **Normal form (N1).** Every class has a representative on the `1̂`-summand. -/
theorem exists_mkTop (hX : (X r N (k1 dd)).Nonempty) (z : HocolimG r N dd) :
    ∃ x hx p hp, z = mkTop (dd := dd) x hx p hp := by
  induction z using Quot.ind with | mk a => ?_
  obtain ⟨⟨φ, hφ⟩, ⟨x, hx⟩, ⟨p, hp⟩⟩ := a
  by_cases h : φ = top
  · subst h
    exact ⟨x, GSet_top ▸ hx, p, hp, rfl⟩
  · obtain ⟨x₀, hx₀⟩ := hX
    refine ⟨x₀, hx₀, p, OrderCxLe_mono_top hp, (Quot.sound ⟨pre_top φ, ?_, rfl⟩).symm⟩
    apply Subtype.ext
    rw [GMap_val, ite_eq_right h]
    rw [GSet_of_ne h, Set.mem_singleton_iff] at hx
    exact hx

/-- **Normal form (N2).** Points of the `1̂`-summand with `p(1̂) = 0` and the same `p` are
equivalent, whatever their `x`. -/
theorem mkTop_eq_of_top_eq_zero {x x' : Fin r → Fin (N + 1) → ℝ} (hx : x ∈ X r N (k1 dd))
    (hx' : x' ∈ X r N (k1 dd)) {p : (Fin r → Fin (r + 1)) → ℝ}
    (hp : p ∈ OrderCxLe (Q dd) Pre top) (h0 : p top = 0) :
    mkTop x hx p hp = mkTop x' hx' p hp := by
  obtain ⟨φ, hφQ, hφ, hpφ⟩ := exists_OrderCxLe_of_top_eq_zero hp h0
  let b : BKTotal (Q dd) Pre (fun φ => GSet r N dd φ) :=
    ⟨⟨φ, hφQ⟩, ⟨0, by rw [GSet_of_ne hφ]; rfl⟩, ⟨p, hpφ⟩⟩
  have key : ∀ (y : Fin r → Fin (N + 1) → ℝ) (hy : y ∈ X r N (k1 dd)),
      mkTop y hy p hp = Quot.mk _ b := fun y hy => by
    refine Quot.sound ⟨pre_top φ, ?_, rfl⟩
    apply Subtype.ext
    rw [GMap_val, ite_eq_right hφ]
  rw [key x hx, key x' hx']

theorem eps_injective (hr : 1 ≤ r) (hX : (X r N (k1 dd)).Nonempty) :
    Function.Injective (eps (r := r) (N := N) (dd := dd) hr) := by
  intro z z' h
  obtain ⟨x, hx, p, hp, rfl⟩ := exists_mkTop hX z
  obtain ⟨x', hx', p', hp', rfl⟩ := exists_mkTop hX z'
  have h' := congrArg Subtype.val h
  rw [eps_mkTop, eps_mkTop, Prod.mk.injEq] at h'
  obtain ⟨h1, h2⟩ := h'
  have ht : p top = p' top := by
    have := congrArg omega1 h1
    rwa [omega1_smul, omega1_smul, omega1_of_mem_X hr hx, omega1_of_mem_X hr hx', mul_one,
      mul_one] at this
  have hpp : p = p' := funext fun ψ => by
    by_cases hψ : ψ = top
    · rw [hψ, ht]
    · have := congrFun h2 ψ
      simpa [restrictLt, hψ] using this
  subst hpp
  rcases eq_or_ne (p top) 0 with h0 | h0
  · exact mkTop_eq_of_top_eq_zero hx hx' hp h0
  · have := smul_right_injective _ h0 h1
    subst this
    rfl

/-- `B` in `(A, B) ∈ 𝓗` is nonnegative, supported in `Q_{≺1̂}`, on a chain. -/
theorem snd_props {p : (Fin r → Fin (N + 1) → ℝ) × ((Fin r → Fin (r + 1)) → ℝ)}
    (hp : p ∈ Hocolim r N dd) :
    (∀ ψ, 0 ≤ p.2 ψ) ∧ (∀ ψ, p.2 ψ ≠ 0 → ψ ∈ Qlt dd) ∧
      ∀ ψ χ, p.2 ψ ≠ 0 → p.2 χ ≠ 0 → Pre ψ χ ∨ Pre χ ψ := by
  rcases hp.2.1 with h | ⟨c, hc, y, hy, hB⟩
  · rw [Set.mem_singleton_iff] at h
    simp [h]
  · rw [hB]
    refine ⟨fun ψ => mul_nonneg hc.le (hy.1 ψ), fun ψ h => hy.2.1 ψ (right_ne_zero_of_mul h),
      fun ψ χ hψ hχ => hy.2.2.2 ψ χ (right_ne_zero_of_mul hψ) (right_ne_zero_of_mul hχ)⟩

theorem eps_surjective (hr : 1 ≤ r) (hX : (X r N (k1 dd)).Nonempty) :
    Function.Surjective (eps (r := r) (N := N) (dd := dd) hr) := by
  rintro ⟨⟨A, B⟩, hAB⟩
  obtain ⟨t0, t1, hA, hA1, -, -⟩ := Hocolim.coords hr hAB
  obtain ⟨hB0, hBQ, hBc⟩ := snd_props hAB
  simp only at t0 t1 hA hA1 hB0 hBQ hBc
  set t := omega2 B with ht
  -- `A = (1 - t) x` with `x ∈ X`
  obtain ⟨x, hx, hAx⟩ : ∃ x ∈ X r N (k1 dd), A = (1 - t) • x := by
    rcases t1.lt_or_eq with h | h
    · exact hA h
    · obtain ⟨x₀, hx₀⟩ := hX
      exact ⟨x₀, hx₀, by rw [hA1 h, h, sub_self, zero_smul]⟩
  have hBtop : B top = 0 := by
    by_contra h
    exact (hBQ top h).2 rfl
  let p : (Fin r → Fin (r + 1)) → ℝ := fun ψ => if ψ = top then 1 - t else B ψ
  have hpt : p top = 1 - t := ite_eq_left rfl
  have hp : p ∈ OrderCxLe (Q dd) Pre top := by
    refine ⟨fun ψ => ?_, fun ψ hψ => ⟨?_, pre_top ψ⟩, ?_, fun ψ χ hψ hχ => ?_⟩
    · simp only [p]
      split_ifs
      · linarith
      · exact hB0 ψ
    · simp only [p] at hψ
      split_ifs at hψ with h
      · rw [h]
        exact top_mem_Q dd
      · exact (hBQ ψ hψ).1
    · classical
      have : ∀ ψ, p ψ = (if ψ = top then 1 - t else 0) + B ψ := fun ψ => by
        simp only [p]
        split_ifs with h
        · rw [h, hBtop, add_zero]
        · rw [zero_add]
      simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true]
      rw [← omega2, ← ht]
      ring
    · by_cases hψt : ψ = top
      · right
        rw [hψt]
        exact pre_top χ
      by_cases hχt : χ = top
      · left
        rw [hχt]
        exact pre_top ψ
      simp only [p, hψt, hχt, ite_false] at hψ hχ
      exact hBc ψ χ hψ hχ
  refine ⟨mkTop x hx p hp, Subtype.ext ?_⟩
  show _ = (A, B)
  rw [eps_mkTop, hpt, hAx]
  congr 1
  funext ψ
  simp only [restrictLt, p]
  split_ifs with h
  · rw [h, hBtop]
  · rfl

instance : CompactSpace (HocolimG r N dd) := by
  have : ∀ φ : Q dd, CompactSpace (GSet r N dd φ) := fun φ => by
    rw [← isCompact_iff_compactSpace]
    by_cases h : (φ : Fin r → Fin (r + 1)) = top
    · rw [h, GSet_top]
      exact isCompact_X N _
    · rw [GSet_of_ne h]
      exact isCompact_singleton
  have : ∀ φ : Q dd, CompactSpace (OrderCxLe (Q dd) Pre (φ : Fin r → Fin (r + 1))) :=
    fun φ => isCompact_iff_compactSpace.1 (isCompact_OrderCxLe _ _ _)
  infer_instance

/-- **Proposition A.1** (Blueprint App. A). `ε` is a homeomorphism `hocolim G ≃ₜ 𝓗`. -/
def homeomorph (hr : 1 ≤ r) (hX : (X r N (k1 dd)).Nonempty) :
    HocolimG r N dd ≃ₜ Hocolim r N dd :=
  (continuous_eps hr).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨eps_injective hr hX, eps_surjective hr hX⟩)

@[simp] theorem homeomorph_apply (hr : 1 ≤ r) (hX : (X r N (k1 dd)).Nonempty)
    (z : HocolimG r N dd) : homeomorph hr hX z = eps hr z := rfl

theorem eps_equivariant (hr : 1 ≤ r) (π : Equiv.Perm (Fin r)) (z : HocolimG r N dd) :
    (eps hr (bkAct r N dd π z) : (Fin r → Fin (N + 1) → ℝ) × ((Fin r → Fin (r + 1)) → ℝ)) =
      hAct π (eps hr z) := by
  induction z using Quot.ind with | mk a => ?_
  show epsTotal (bkActTotal r N dd π a) = hAct π (epsTotal a)
  simp only [epsTotal, bkActTotal, hAct, qAct_apply, tupAct_smul]
  refine Prod.ext rfl (funext fun ψ => ?_)
  simp only [restrictLt, qAct_apply, tupAct_eq_top_iff]

/-- **Proposition A.1, equivariance.** The homeomorphism commutes with the actions. -/
theorem homeomorph_equivariant (hr : 1 ≤ r) (hX : (X r N (k1 dd)).Nonempty)
    (π : Equiv.Perm (Fin r)) (z : HocolimG r N dd) :
    (homeomorph hr hX (bkAct r N dd π z) :
        (Fin r → Fin (N + 1) → ℝ) × ((Fin r → Fin (r + 1)) → ℝ)) =
      hAct π (homeomorph hr hX z) :=
  eps_equivariant hr π z

end HocolimG

/-- `𝔖_r`-maps `hocolim G → S(W_r^{⊕d})` correspond to `𝔖_r`-maps `𝓗 → S(W_r^{⊕d})`. -/
theorem exists_srMap_HocolimG_iff (hr : 1 ≤ r) (hX : (X r N (k1 dd)).Nonempty) (d : ℕ) :
    (∃ f : HocolimG r N dd → (Fin r → Fin d → ℝ), Continuous f ∧ (∀ z, f z ∈ SW r d) ∧
        ∀ π z, f (bkAct r N dd π z) = tupAct π (f z)) ↔
      ∃ f, IsSrMap hAct tupAct (Hocolim r N dd) (SW r d) f := by
  classical
  let e := HocolimG.homeomorph (dd := dd) hr hX
  constructor
  · rintro ⟨f, hfc, hfm, hfe⟩
    let g : (Fin r → Fin (N + 1) → ℝ) × ((Fin r → Fin (r + 1)) → ℝ) → (Fin r → Fin d → ℝ) :=
      fun p => if hp : p ∈ Hocolim r N dd then f (e.symm ⟨p, hp⟩) else 0
    have hg : ∀ (p) (hp : p ∈ Hocolim r N dd), g p = f (e.symm ⟨p, hp⟩) := fun p hp => dite_eq_left hp
    refine ⟨g, ?_, fun p hp => by rw [hg p hp]; exact hfm _, fun π p hp => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have : (Hocolim r N dd).domRestrict g = f ∘ e.symm := funext fun p => hg p.1 p.2
      rw [this]
      exact hfc.comp e.symm.continuous
    · rw [hg p hp, hg _ (hAct_mem_Hocolim π hp), ← hfe]
      congr 1
      apply e.injective
      apply Subtype.ext
      rw [Homeomorph.apply_symm_apply, HocolimG.homeomorph_equivariant, Homeomorph.apply_symm_apply]
  · rintro ⟨g, hgc, hgm, hge⟩
    refine ⟨fun z => g (e z), ?_, fun z => hgm (e z).2, fun π z => ?_⟩
    · have := (continuousOn_iff_continuous_domRestrict.1 hgc).comp e.continuous
      exact this
    · show g (e (bkAct r N dd π z)) = _
      rw [HocolimG.homeomorph_equivariant, hge π _ (e z).2]

end AdmissiblePrescribable

end
