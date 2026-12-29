module

public import TopComb.TolerantTverberg.Marked.Tolerance
public import TopComb.TolerantTverberg.TopNumber

@[expose] public section

/-!
# Theorem 1.1: partitions with small tolerance, for prime powers

* `guarantees_of_isPrimePow`, `topNumber_le_of_isPrimePow` (**Theorem 1.1(i)**): if `r` is a prime
  power and `r t ≤ (r - 1) (d + 1)`, then `N_top(r, d, t) ≤ (t + 1) (r - 1) (d + 1) + 1`;
  `topNumber_one_le` is the case `t = 1`.
* `exists_perm_colorPoint_eq_of_isPrimePow` (**Theorem 1.1(ii)**): if `r t ≤ (r - 1) d`, then at
  least `(t + 1) (r - 1) d + 1` color classes with `r` vertices each have a rainbow partition that
  survives the deletion of any `t` color classes with equal barycentric coefficients. Here the
  vertex set is `κ × Fin r` and a rainbow partition is a family of permutations;
  `exists_rainbow_equal_coefficients_of_isPrimePow` is the same statement for a vertex set `V` with
  a map `V → κ` whose fibers have `r` elements.

Both follow from `exists_facet_meets_diagonal`, for the group `G = (ℤ/p)^k` with `r = p^k` elements:
(i) with `b = d + 1` and the map `joinTest f`, (ii) with `b = d`.

Source: M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with tolerance*,
arXiv:2612.30206.
-/

noncomputable section

open Finset

namespace TopComb.TolerantTverberg

/-- A prime power `r` is the order of a commutative group in which `g ^ p = 1` for a prime `p`. -/
theorem exists_commGroup_card_eq {r : ℕ} (hr : IsPrimePow r) :
    ∃ p, p.Prime ∧ ∃ (G : Type) (_ : CommGroup G) (_ : Fintype G), Nontrivial G ∧
      (∀ g : G, g ^ p = 1) ∧ Fintype.card G = r := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 hr
  have : Fact p.Prime := ⟨hp⟩
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine ⟨p, hp, Multiplicative (Fin k → ZMod p), inferInstance, inferInstance, inferInstance,
    fun g => ?_, by simp [ZMod.card]⟩
  apply Multiplicative.toAdd.injective
  funext i
  simp

/-! ### The test map on the join -/

section JoinTest

variable {V G : Type*} [Fintype V] [Fintype G] {d : ℕ}

/-- The coordinates of a point of the join in the copy of `ℝ^V` with label `h`. -/
def joinPart (x : V × G → ℝ) (h : G) : V → ℝ := fun v => x (v, h)

/-- The sum `s_h` of the coordinates with label `h`. -/
def joinMass (x : V × G → ℝ) (h : G) : ℝ := ∑ v, x (v, h)

/-- The map `Φ` in the proof of Theorem 1.1(i): its component with label `h` consists of `s_h` and
of `s_h f(s_h⁻¹ ∑ λ_v v)`, where the sum is over the vertices `v` with label `h`. -/
def joinTest (f : (V → ℝ) → Fin d → ℝ) (x : V × G → ℝ) (h : G) : Fin (d + 1) → ℝ :=
  Fin.cons (joinMass x h) (joinMass x h • f ((joinMass x h)⁻¹ • joinPart x h))

omit [Fintype G] in
theorem continuous_joinMass (h : G) : Continuous fun x : V × G → ℝ => joinMass x h := by
  unfold joinMass
  fun_prop

theorem joinMass_nonneg {x : V × G → ℝ} (hx : x ∈ simplex (V × G)) (h : G) : 0 ≤ joinMass x h :=
  sum_nonneg fun v _ => hx.1 (v, h)

theorem sum_joinMass {x : V × G → ℝ} (hx : x ∈ simplex (V × G)) : ∑ h, joinMass x h = 1 := by
  rw [← hx.2, Fintype.sum_prod_type, sum_comm]
  rfl

theorem inv_smul_joinPart_mem_simplex {x : V × G → ℝ} (hx : x ∈ simplex (V × G)) {h : G}
    (hs : joinMass x h ≠ 0) : (joinMass x h)⁻¹ • joinPart x h ∈ simplex V := by
  refine ⟨fun v => mul_nonneg (inv_nonneg.2 (joinMass_nonneg hx h)) (hx.1 _), ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
  exact inv_mul_cancel₀ hs

theorem continuousOn_joinTest {f : (V → ℝ) → Fin d → ℝ} (hf : ContinuousOn f (simplex V)) :
    ContinuousOn (joinTest (G := G) f) (simplex (V × G)) := by
  refine continuousOn_pi.2 fun h => ?_
  obtain ⟨M, hM⟩ := isCompact_simplex.exists_bound_of_continuousOn hf
  have key : ContinuousOn
      (fun x : V × G → ℝ => joinMass x h • f ((joinMass x h)⁻¹ • joinPart x h))
      (simplex (V × G)) := by
    intro x₀ hx₀
    have hm := (continuous_joinMass (V := V) h).continuousWithinAt (s := simplex (V × G)) (x := x₀)
    by_cases h0 : joinMass x₀ h = 0
    · have hlim : Filter.Tendsto (fun x : V × G → ℝ => joinMass x h * M)
          (nhdsWithin x₀ (simplex (V × G))) (nhds 0) := by
        have := hm.tendsto.mul_const M
        rwa [h0, zero_mul] at this
      change Filter.Tendsto _ _ (nhds (joinMass x₀ h • _))
      rw [h0, zero_smul]
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with x hx
      by_cases hs : joinMass x h = 0
      · simp [hs]
      · rw [norm_smul, Real.norm_of_nonneg (joinMass_nonneg hx h)]
        exact mul_le_mul_of_nonneg_left (hM _ (inv_smul_joinPart_mem_simplex hx hs))
          (joinMass_nonneg hx h)
    · have hne : ∀ᶠ x in nhdsWithin x₀ (simplex (V × G)), joinMass x h ≠ 0 :=
        hm.eventually_ne h0
      refine hm.smul ?_
      refine (hf _ (inv_smul_joinPart_mem_simplex hx₀ h0)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · refine (hm.inv₀ h0).smul (Continuous.continuousWithinAt ?_)
        exact continuous_pi fun v => continuous_apply _
      · filter_upwards [self_mem_nhdsWithin, hne] with x hx hs
        exact inv_smul_joinPart_mem_simplex hx hs
  refine continuousOn_pi.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (continuous_joinMass h).continuousOn
  · exact continuousOn_pi.1 key j

end JoinTest

/-! ### Theorem 1.1(i) -/

/-- **Theorem 1.1(i) of arXiv:2612.30206**, for an arbitrary vertex set: if `r` is a prime power,
`r t ≤ (r - 1) (d + 1)` and `|V| = (t + 1) (r - 1) (d + 1) + 1`, then every continuous map from the
simplex on `V` to `ℝ^d` has a Tverberg `r`-partition with tolerance `t`. -/
theorem exists_isTolerant_of_isPrimePow {r d t : ℕ} (hr : IsPrimePow r)
    (h : r * t ≤ (r - 1) * (d + 1)) {V : Type*} [Fintype V]
    (hV : Fintype.card V = (t + 1) * (r - 1) * (d + 1) + 1) {f : (V → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f (simplex V)) : ∃ c : V → Fin r, IsTolerant f c t := by
  obtain ⟨p, hp, G, _, _, _, hG, rfl⟩ := exists_commGroup_card_eq hr
  let e : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
  obtain ⟨s, hs⟩ := exists_facet_meets_diagonal hp hG h hV (joinTest f)
    ((continuousOn_joinTest hf).mono fun x hx => hx.1) fun g x _ a => rfl
  refine ⟨fun v => e (s v), fun Y hY => ?_⟩
  obtain ⟨x, hx, hxs, hxL⟩ := hs Y hY
  have hmass : ∀ a a', joinMass x a = joinMass x a' := fun a a' => congrFun (hxL a a') 0
  have hval : ∀ a a', joinMass x a • f ((joinMass x a)⁻¹ • joinPart x a) =
      joinMass x a' • f ((joinMass x a')⁻¹ • joinPart x a') := fun a a' =>
    funext fun j => congrFun (hxL a a') j.succ
  have hne : ∀ a, joinMass x a ≠ 0 := fun a h0 => by
    have h1 := sum_joinMass hx.1
    simp [fun a' => (hmass a' a).trans h0] at h1
  refine ⟨f ((joinMass x 1)⁻¹ • joinPart x 1), Set.mem_iInter.2 fun i => ?_⟩
  refine ⟨(joinMass x (e.symm i))⁻¹ • joinPart x (e.symm i),
    ⟨inv_smul_joinPart_mem_simplex hx.1 (hne _), fun v hv => ?_⟩, ?_⟩
  · have h0 : x (v, e.symm i) = 0 := by
      by_contra hne
      obtain ⟨h1, h2⟩ := hxs v _ hne
      exact hv ⟨(congrArg e h2.symm).trans (e.apply_symm_apply i), h1⟩
    simp [joinPart, h0]
  · have h1 := hval (e.symm i) 1
    rw [hmass (e.symm i) 1] at h1 ⊢
    exact smul_right_injective _ (hne 1) h1

/-- **Theorem 1.1(i) of arXiv:2612.30206**, in the form that `(t + 1) (r - 1) (d + 1) + 1` vertices
suffice. -/
theorem guarantees_of_isPrimePow {r d t : ℕ} (hr : IsPrimePow r)
    (h : r * t ≤ (r - 1) * (d + 1)) : Guarantees r d t ((t + 1) * (r - 1) * (d + 1) + 1) :=
  fun _ hf => exists_isTolerant_of_isPrimePow hr h (by simp) hf

/-- **Theorem 1.1(i) of arXiv:2612.30206.** If `r` is a prime power, `d ≥ 1` and
`r t ≤ (r - 1) (d + 1)`, then `N_top(r, d, t) ≤ (t + 1) (r - 1) (d + 1) + 1`. The hypothesis `d ≥ 1`
is not used. -/
theorem topNumber_le_of_isPrimePow {r d t : ℕ} (hr : IsPrimePow r) (_hd : 1 ≤ d)
    (h : r * t ≤ (r - 1) * (d + 1)) :
    topNumber r d t ≤ (t + 1) * (r - 1) * (d + 1) + 1 :=
  (guarantees_of_isPrimePow hr h).topNumber_le

/-- The case `t = 1` of Theorem 1.1(i): `N_top(r, d, 1) ≤ 2 (r - 1) (d + 1) + 1` for every prime
power `r` and every `d ≥ 1`. -/
theorem topNumber_one_le {r d : ℕ} (hr : IsPrimePow r) (hd : 1 ≤ d) :
    topNumber r d 1 ≤ 2 * (r - 1) * (d + 1) + 1 := by
  refine topNumber_le_of_isPrimePow hr hd ?_
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 2 := ⟨r - 2, by have := hr.two_le; omega⟩
  rw [show q + 2 - 1 = q + 1 by omega]
  nlinarith

/-! ### Theorem 1.1(ii) -/

/-- The point `∑ₐ wₐ v_{a,i}`, where `v_{a,i}` is the vertex of color `a` in the part with label `i`
of the rainbow partition of `κ × Fin r` given by the permutations `σ a`: the vertex `(a, j)` lies
in the part with label `σ a j`. -/
def colorPoint {κ : Type*} {r : ℕ} (σ : κ → Equiv.Perm (Fin r)) (w : κ → ℝ) (i : Fin r) :
    κ × Fin r → ℝ := fun x => if σ x.1 x.2 = i then w x.1 else 0

/-- **Theorem 1.1(ii) of arXiv:2612.30206.** Let `r` be a prime power, `d ≥ 1`, `r t ≤ (r - 1) d`,
and let `f` be a continuous map to `ℝ^d` from the simplex on the vertex set `κ × Fin r`, with the
color classes `{a} × Fin r`. If there are at least `(t + 1) (r - 1) d + 1` colors, there is a
rainbow partition, given by a permutation `σ a` for every color `a`, such that for every set `I` of
at most `t` colors there are coefficients `w` that vanish on `I` and give points of the `r` parts
with the same image under `f`. The hypothesis `d ≥ 1` is not used. -/
theorem exists_perm_colorPoint_eq_of_isPrimePow {r d t : ℕ} (hr : IsPrimePow r) (_hd : 1 ≤ d)
    (h : r * t ≤ (r - 1) * d)
    {κ : Type*} [Fintype κ] (hκ : (t + 1) * (r - 1) * d + 1 ≤ Fintype.card κ)
    (f : (κ × Fin r → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (simplex (κ × Fin r))) :
    ∃ σ : κ → Equiv.Perm (Fin r), ∀ I : Finset κ, #I ≤ t →
      ∃ w ∈ simplex κ, (∀ a ∈ I, w a = 0) ∧
        ∀ i j, f (colorPoint σ w i) = f (colorPoint σ w j) := by
  classical
  obtain ⟨p, hp, G, _, _, _, hG, rfl⟩ := exists_commGroup_card_eq hr
  let e : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
  obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset κ))
    (n := (t + 1) * (Fintype.card G - 1) * d + 1) (by rwa [card_univ])
  -- the point with label `h` of a point of the join over the chosen colors `T`
  let P : (T × G → ℝ) → G → κ × Fin (Fintype.card G) → ℝ := fun x h y =>
    if ha : y.1 ∈ T then x (⟨y.1, ha⟩, h * (e.symm y.2)⁻¹) else 0
  have hPc : ∀ h, Continuous fun x => P x h := fun h => continuous_pi fun y => by
    by_cases ha : y.1 ∈ T
    · simp only [P, ha, ↓reduceDIte]
      exact continuous_apply _
    · simp only [P, ha, ↓reduceDIte]
      exact continuous_const
  have hPs : ∀ h, ∀ x ∈ simplex (T × G), P x h ∈ simplex (κ × Fin (Fintype.card G)) := by
    refine fun h x hx => ⟨fun y => ?_, ?_⟩
    · by_cases ha : y.1 ∈ T
      · simpa only [P, ha, ↓reduceDIte] using hx.1 _
      · simp only [P, ha, ↓reduceDIte, le_refl]
    · rw [← hx.2, Fintype.sum_prod_type, Fintype.sum_prod_type,
        ← sum_subset (subset_univ T) fun a _ ha => sum_eq_zero fun j _ => dite_eq_right ha,
        ← sum_coe_sort T]
      refine sum_congr rfl fun a _ => ?_
      rw [← (((Equiv.inv G).trans (Equiv.mulLeft h)).sum_comp fun g => x (a, g)), ← e.sum_comp]
      refine sum_congr rfl fun g _ => ?_
      refine (dite_eq_left a.2).trans ?_
      simp
  obtain ⟨s, hs⟩ := exists_facet_meets_diagonal hp hG h (U := T) (by rw [Fintype.card_coe, hT])
    (fun x h => f (P x h))
    (continuousOn_pi.2 fun h => hf.comp (hPc h).continuousOn fun x hx => hPs h x hx.1)
    fun g x _ a => by
      refine congrArg f (funext fun y => ?_)
      by_cases ha : y.1 ∈ T
      · simp only [P, ha, ↓reduceDIte, mul_assoc]
      · simp only [P, ha, ↓reduceDIte]
  refine ⟨fun a => if ha : a ∈ T then (e.symm.trans (Equiv.mulLeft (s ⟨a, ha⟩))).trans e else 1,
    fun I hI => ?_⟩
  obtain ⟨x, hx, hxs, hxL⟩ := hs (I.subtype (· ∈ T)) (by
    rw [card_subtype]
    exact (card_filter_le _ _).trans hI)
  refine ⟨fun a => if ha : a ∈ T then x (⟨a, ha⟩, s ⟨a, ha⟩) else 0, ⟨fun a => ?_, ?_⟩,
    fun a ha => ?_, fun i j => ?_⟩
  · by_cases ha : a ∈ T
    · simpa only [ha, ↓reduceDIte] using hx.1.1 _
    · simp only [ha, ↓reduceDIte, le_refl]
  · rw [← hx.1.2, Fintype.sum_prod_type,
      ← sum_subset (subset_univ T) fun a _ ha => dite_eq_right ha, ← sum_coe_sort T]
    refine sum_congr rfl fun a _ => ?_
    refine (dite_eq_left a.2).trans
      (sum_eq_single_of_mem (f := fun g => x (a, g)) (s a) (mem_univ _) fun g _ hg => ?_).symm
    by_contra hne
    exact hg (hxs a g hne).2
  · by_cases haT : a ∈ T
    · simp only [haT, ↓reduceDIte]
      by_contra hne
      exact (hxs _ _ hne).1 (mem_subtype.2 ha)
    · simp only [haT, ↓reduceDIte]
  · have key : ∀ i, colorPoint (fun a => if ha : a ∈ T then
        (e.symm.trans (Equiv.mulLeft (s ⟨a, ha⟩))).trans e else 1)
        (fun a => if ha : a ∈ T then x (⟨a, ha⟩, s ⟨a, ha⟩) else 0) i = P x (e.symm i) := by
      intro i
      funext y
      by_cases ha : y.1 ∈ T
      · simp only [colorPoint, P, ha, ↓reduceDIte, Equiv.trans_apply, Equiv.coe_mulLeft]
        split_ifs with hi
        · rw [← hi, e.symm_apply_apply, mul_inv_cancel_right]
        · by_contra hne
          refine hi ?_
          rw [← (hxs _ _ (Ne.symm hne)).2, inv_mul_cancel_right, e.apply_symm_apply]
      · simp only [colorPoint, P, ha, ↓reduceDIte, ite_self]
    rw [key, key]
    exact hxL _ _

/-- **Theorem 1.1(ii) of arXiv:2612.30206** for a vertex set `V` that is partitioned into color
classes of `r` vertices each by a map `col : V → κ`. The parts of the rainbow partition are the sets
`{v | c v = i}`; each contains exactly one vertex of every color. For every set `I` of at most `t`
colors there are coefficients `w`, indexed by the colors, that vanish on `I`, such that the points
of the `r` parts in which the vertex of color `a` has the coefficient `w a` have the same image
under `f`. -/
theorem exists_rainbow_equal_coefficients_of_isPrimePow {r d t : ℕ} (hr : IsPrimePow r) (hd : 1 ≤ d)
    (h : r * t ≤ (r - 1) * d) {V κ : Type*} [Fintype V] [Fintype κ] [DecidableEq κ] (col : V → κ)
    (hcol : ∀ a, #{v | col v = a} = r) (hκ : (t + 1) * (r - 1) * d + 1 ≤ Fintype.card κ)
    (f : (V → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (simplex V)) :
    ∃ c : V → Fin r, (∀ i a, ∃! v, col v = a ∧ c v = i) ∧ ∀ I : Finset κ, #I ≤ t →
      ∃ w ∈ simplex κ, (∀ a ∈ I, w a = 0) ∧ ∀ i j,
        f (fun v => if c v = i then w (col v) else 0) =
          f (fun v => if c v = j then w (col v) else 0) := by
  classical
  let q : ∀ a, {v // col v = a} ≃ Fin r := fun a =>
    Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype, hcol])
  let E : V ≃ κ × Fin r :=
    ((Equiv.sigmaFiberEquiv col).symm.trans (Equiv.sigmaCongrRight q)).trans
      (Equiv.sigmaEquivProd κ (Fin r))
  have hE : ∀ v, (E v).1 = col v := fun v => rfl
  obtain ⟨σ, hσ⟩ := exists_perm_colorPoint_eq_of_isPrimePow hr hd h hκ (fun x => f (x ∘ E))
    (hf.comp (by fun_prop) fun x hx => ⟨fun v => hx.1 _, by
      rw [← hx.2]
      exact E.sum_comp x⟩)
  refine ⟨fun v => σ (E v).1 (E v).2, fun i a => ?_, fun I hI => hσ I hI⟩
  refine ⟨E.symm (a, (σ a).symm i), ⟨?_, ?_⟩, ?_⟩
  · rw [← hE, E.apply_symm_apply]
  · simp
  · rintro v ⟨rfl, rfl⟩
    rw [Equiv.eq_symm_apply, ← hE, Equiv.symm_apply_apply]

end TopComb.TolerantTverberg
