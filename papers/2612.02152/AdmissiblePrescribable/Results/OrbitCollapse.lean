module

public import TopComb.Prime.Ozaydin
public import TopComb.Prescribable.Inputs
public import PaperLib.Geometry.Convex.Tverberg

@[expose] public section

/-!
# Bourgin–Yang orbit collapsing: affine vs. continuous ([paper, §9.1])

The complex `[r]^{*(n+1)} ≅ (Δ_n)^{*r}_Δ` is the deleted join `J r n`: the point
`∑ λ_v x_v` with `x_v ∈ [r]` is recorded as `z i v = λ_v` if `x_v = i` and `0` otherwise.
`ℤ/r` acts on `[r]` by shifts, hence diagonally on the vertices `(i, v)`. In `J r n` this is
`tupAct` of the `r`-cycle `finRotate r : i ↦ i + 1`; the orbit of `z` is
`{tupAct (finRotate r ^ k) z | k}`.

An affine map `[r]^{*(n+1)} → ℝ^d` is determined by its vertex images `p i v`; on `J r n` it is
`joinAff p z = ∑ z i v • p i v`.

* `theorem_9_5`: every affine map collapses some `ℤ/r`-orbit if `n ≥ (r-1)d` (colorful
  Carathéodory, PaperLib's `Convex.colorful_caratheodory_fintype`).
* `theorem_9_4` (Soberón): `r` points with equal barycentric coordinates in pairwise disjoint
  faces with the same image (an orbit from 9.5).
* `lemma_9_6_cyclic` (in `TopComb/Prime/Ozaydin.lean`): the case of Dold's theorem used here: a
  `ℤ/p`-map `J p n → W_p^{⊕d}` has a zero if `p` is prime and `(p-1)d ≤ n`. It is also the core of
  `ozaydinInput_of_prime`.
* `theorem_9_7`: for `r` prime the same holds for continuous maps.
* `theorem_9_8`: for composite `r ≥ 4` and `d ≥ 3` it fails for continuous maps (given Özaydin's
  `ℤ/r`-map, `OzaydinCyclicStatement`; proved: `exists_cyclic_equivariant_map_of_not_prime`,
  `TopComb/Cyclic/Map.lean`).
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable
open TopComb

variable {r d n : ℕ}

/-- The affine map `[r]^{*(n+1)} → ℝ^d` with vertex images `p i v`, on the deleted join model
`J r n`. -/
def joinAff (p : Fin r → Fin (n + 1) → Fin d → ℝ) (z : Fin r → Fin (n + 1) → ℝ) : Fin d → ℝ :=
  ∑ i, ∑ v, z i v • p i v

/-- `f` collapses the `ℤ/r`-orbit `{t^k · z}` of `z` to one point, where `t = finRotate r`. -/
def CollapsesOrbit (f : (Fin r → Fin (n + 1) → ℝ) → Fin d → ℝ) (z : Fin r → Fin (n + 1) → ℝ) :
    Prop :=
  ∀ k : ℕ, f (tupAct (finRotate r ^ k) z) = f z

/-! ### The `ℤ/r`-action as shifts

For `r ≠ 0`, `finRotate r : i ↦ i + 1`, so `t^k · z = tupAct (finRotate r ^ k) z` is the shift
`i ↦ z (i - k)`. -/

open Fin.NatCast in
/-- `(finRotate r)^k` adds `k`. -/
theorem finRotate_pow_apply [NeZero r] (k : ℕ) (i : Fin r) :
    (finRotate r ^ k) i = i + (k : Fin r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, finRotate_apply, Nat.cast_succ, add_assoc]

open Fin.NatCast in
/-- `((finRotate r)^k)⁻¹` subtracts `k`. -/
theorem finRotate_pow_symm_apply [NeZero r] (k : ℕ) (i : Fin r) :
    (finRotate r ^ k).symm i = i - (k : Fin r) := by
  rw [Equiv.symm_apply_eq, finRotate_pow_apply, sub_add_cancel]

/-- `(finRotate r)⁻¹` subtracts `1`. -/
theorem finRotate_symm_apply_eq_sub_one [NeZero r] (i : Fin r) :
    (finRotate r).symm i = i - 1 := by
  rw [Equiv.symm_apply_eq, finRotate_apply, sub_add_cancel]

open Fin.NatCast in
/-- `t^k · x` is the shift `i ↦ x (i - k)`. -/
theorem tupAct_finRotate_pow [NeZero r] {α : Type*} (k : ℕ) (x : Fin r → α) :
    tupAct (finRotate r ^ k) x = fun i => x (i - (k : Fin r)) := by
  funext i
  rw [tupAct_apply, finRotate_pow_symm_apply]

/-- `t^a · x` is the shift `i ↦ x (i - a)`, for `a : Fin r`. -/
theorem tupAct_finRotate_pow_val {α : Type*} (a : Fin r) (x : Fin r → α) :
    tupAct (finRotate r ^ a.val) x = fun i => x (i - a) := by
  have := a.neZero
  rw [tupAct_finRotate_pow, Fin.cast_val_eq_self]

open Fin.NatCast in
/-- `f` collapses the orbit of `z` iff `f` is constant on the shifts `i ↦ z (i - a)`. -/
theorem collapsesOrbit_iff [NeZero r] {f : (Fin r → Fin (n + 1) → ℝ) → Fin d → ℝ}
    {z : Fin r → Fin (n + 1) → ℝ} :
    CollapsesOrbit f z ↔ ∀ a : Fin r, f (fun i => z (i - a)) = f z := by
  constructor
  · intro h a
    have := h a.val
    rwa [tupAct_finRotate_pow_val] at this
  · intro h k
    rw [tupAct_finRotate_pow]
    exact h k

/-- **Theorem 9.5** (affine orbit collapse): for `n ≥ (r-1)d`, every affine map
`[r]^{*(n+1)} → ℝ^d` collapses some `ℤ/r`-orbit to one point. -/
theorem theorem_9_5 (hr : 1 ≤ r) (hn : (r - 1) * d ≤ n) (p : Fin r → Fin (n + 1) → Fin d → ℝ) :
    ∃ z ∈ J r n, CollapsesOrbit (joinAff p) z := by
  classical
  have : NeZero r := ⟨by omega⟩
  -- `Q v i = F(vertex (i, v))`, the images of the orbit of the vertex `(i, v)`; `q v i` is its
  -- projection to `W = D^⊥`. The colour class of `v` is the orbit `{q v i | i}`.
  let Q : Fin (n + 1) → Fin r → Fin r → Fin d → ℝ := fun v i a => p (i + a) v
  let q : Fin (n + 1) → Fin r → Wsub r d := fun v i => ⟨pr (Q v i), mem_Wsub.mpr (pr_mem_W _)⟩
  -- The barycenter of each orbit lies in the diagonal, so `0` is in each colour class's hull.
  have hS : ∀ v, (0 : Wsub r d) ∈ convexHull ℝ (Set.range (q v)) := by
    intro v
    refine mem_convexHull_of_exists_fintype (fun _ : Fin r => (r : ℝ)⁻¹) (q v)
      (fun _ => by positivity) ?_ (fun i => ⟨i, rfl⟩) ?_
    · simp
    · apply Subtype.ext
      simp only [q, Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero]
      rw [← smul_sum, ← pr_sum, pr_eq_zero_iff.mpr, smul_zero]
      intro a b
      simp only [Finset.sum_apply, Q]
      exact (Equiv.sum_comp (Equiv.addRight a) (fun k => p k v)).trans
        (Equiv.sum_comp (Equiv.addRight b) (fun k => p k v)).symm
  have hcard : Module.finrank ℝ (Wsub r d) + 1 ≤ Fintype.card (Fin (n + 1)) := by
    rw [finrank_Wsub hr, Fintype.card_fin]
    omega
  -- Colorful Carathéodory: a choice `ci v` of one vertex per orbit captures `0`.
  obtain ⟨c, hcS, h0⟩ := Convex.colorful_caratheodory_fintype hcard
    (S := fun v => Set.range (q v)) hS
  choose ci hci using hcS
  rw [convexHull_range_eq_exists_affineCombination] at h0
  obtain ⟨s, w, hw0, hw1, hw⟩ := h0
  rw [affineCombination_eq_centerMass hw1, centerMass_eq_of_sum_1 _ _ hw1] at hw
  -- the weights, extended by zero to all colour classes
  let w' : Fin (n + 1) → ℝ := fun v => if v ∈ s then w v else 0
  have hw'0 : ∀ v, 0 ≤ w' v := fun v => by
    simp only [w']
    split_ifs with h
    · exact hw0 v h
    · exact le_rfl
  have hw'1 : ∑ v, w' v = 1 := by
    simp only [w', Finset.sum_ite_mem, univ_inter, hw1]
  have hsum : pr (∑ v, w' v • Q v (ci v)) = 0 := by
    have h := congrArg Subtype.val hw
    simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero] at h
    rw [← h, pr_sum, ← Finset.sum_subset (subset_univ s)]
    · refine Finset.sum_congr rfl fun v hv => ?_
      rw [pr_smul, ← hci v]
      simp [w', hv, q]
    · intro v _ hv
      simp [w', hv, ← prLin_apply]
  -- The point of the face `{(ci v, v)}` with barycentric coordinates `w'`.
  let z : Fin r → Fin (n + 1) → ℝ := fun i v => if i = ci v then w' v else 0
  have hz : ∀ a : Fin r, joinAff p (fun i => z (i - a)) = ∑ v, w' v • p (ci v + a) v := by
    intro a
    simp only [joinAff, z]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [ite_smul, zero_smul, sub_eq_iff_eq_add]
    rw [Finset.sum_ite_eq']
    simp
  refine ⟨z, ⟨fun i v => ?_, ?_, fun i j hij => ?_⟩, ?_⟩
  · simp only [z]
    split_ifs
    · exact hw'0 v
    · exact le_rfl
  · rw [Finset.sum_comm]
    simp only [z, Finset.sum_ite_eq', mem_univ, ite_true, hw'1]
  · rw [disjoint_supp_iff]
    intro v
    simp only [z]
    split_ifs with h1 h2
    · exact absurd (h1.trans h2.symm) hij
    all_goals simp
  · rw [collapsesOrbit_iff]
    intro a
    have h0 := hz 0
    simp only [sub_zero, add_zero] at h0
    rw [hz, h0]
    have := pr_eq_zero_iff.mp hsum a 0
    simpa [Finset.sum_apply, Q] using this

/-- **Theorem 9.4** (Soberón): for `n ≥ (r-1)d` and every affine map `f : [r]^{*(n+1)} → ℝ^d`
there are `x₁, …, x_r ∈ [r]^{*(n+1)}` with equal barycentric coordinates
(`∑ᵢ xₐ i v = ∑ᵢ x_b i v`), in pairwise disjoint faces (no vertex `(i, v)` carries weight in two
of them), with `f(x₁) = ⋯ = f(x_r)`. -/
theorem theorem_9_4 (hr : 1 ≤ r) (hn : (r - 1) * d ≤ n) (p : Fin r → Fin (n + 1) → Fin d → ℝ) :
    ∃ x : Fin r → Fin r → Fin (n + 1) → ℝ, (∀ a, x a ∈ J r n) ∧
      (∀ a b v, ∑ i, x a i v = ∑ i, x b i v) ∧
      (∀ a b, a ≠ b → ∀ i v, x a i v = 0 ∨ x b i v = 0) ∧
      ∀ a b, joinAff p (x a) = joinAff p (x b) := by
  have : NeZero r := ⟨by omega⟩
  obtain ⟨z, hz, hcol⟩ := theorem_9_5 hr hn p
  rw [collapsesOrbit_iff] at hcol
  refine ⟨fun a i => z (i - a), fun a => ?_, fun a b v => ?_, fun a b hab i v => ?_,
    fun a b => ?_⟩
  · show (fun i => z (i - a)) ∈ J r n
    rw [← tupAct_finRotate_pow_val]
    exact tupAct_mem_J _ hz
  · exact (Equiv.sum_comp (Equiv.subRight a) (fun i => z i v)).trans
      (Equiv.sum_comp (Equiv.subRight b) (fun i => z i v)).symm
  · have hne : i - a ≠ i - b := fun h => hab (sub_right_inj.mp h)
    exact mul_eq_zero.mp ((disjoint_supp_iff.mp (hz.2.2 _ _ hne)) v)
  · rw [hcol a, hcol b]

/-- **Theorem 9.7** (continuous orbit collapse for primes): if `r` is prime and `n ≥ (r-1)d`,
every continuous map `[r]^{*(n+1)} → ℝ^d` collapses some `ℤ/r`-orbit to one point. -/
theorem theorem_9_7 (hr : r.Prime) (hn : (r - 1) * d ≤ n)
    {f : (Fin r → Fin (n + 1) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f (J r n)) :
    ∃ z ∈ J r n, CollapsesOrbit f z := by
  have : NeZero r := ⟨hr.ne_zero⟩
  by_contra hcon
  push Not at hcon
  -- `sh j z` is the shift `t^{-j} · z`.
  let sh : Fin r → (Fin r → Fin (n + 1) → ℝ) → Fin r → Fin (n + 1) → ℝ :=
    fun j z i => z (i + j)
  have hshJ : ∀ j, ∀ z ∈ J r n, sh j z ∈ J r n := fun j z hz => by
    have h := tupAct_mem_J (finRotate r ^ (-j).val) hz
    rw [tupAct_finRotate_pow_val] at h
    simpa [sh, sub_neg_eq_add] using h
  have hshc : ∀ j, Continuous (sh j) := fun j => continuous_pi fun i => continuous_apply (i + j)
  refine lemma_9_6_cyclic hr hn ⟨fun z => pr (fun j => f (sh j z)), ?_, fun z hz => ?_,
    fun z _ => ?_⟩
  · exact continuous_pr.comp_continuousOn
      (continuousOn_pi.mpr fun j => hf.comp (hshc j).continuousOn fun z hz => hshJ j z hz)
  · refine ⟨pr_mem_W _, fun h0 => hcon z hz ?_⟩
    rw [collapsesOrbit_iff]
    intro a
    have := pr_eq_zero_iff.mp h0 (-a) 0
    simpa [sh, sub_eq_add_neg] using this
  · show pr _ = tupAct _ (pr _)
    rw [← pr_tupAct]
    congr 1
    funext j
    simp only [tupAct_apply, sh, finRotate_symm_apply_eq_sub_one, add_sub_assoc]

/-- **Theorem 9.8** (failure for composite `r`): for composite `r ≥ 4`, `d ≥ 3` and
`n ≤ (r-1)d` (the paper states `n = (r-1)d`), some continuous map `[r]^{*(n+1)} → ℝ^d` collapses
no `ℤ/r`-orbit, given Özaydin's `ℤ/r`-map.

Superseded by `Final.theorem_9_8` (`Results/Final.lean`), the final form. -/
theorem theorem_9_8 (hr : 4 ≤ r) (hnp : ¬ r.Prime) (hd : 3 ≤ d) (hn : n ≤ (r - 1) * d)
    (oz : OzaydinCyclicStatement r d) :
    ∃ f : (Fin r → Fin (n + 1) → ℝ) → Fin d → ℝ, ContinuousOn f (J r n) ∧
      ∀ z ∈ J r n, ¬ CollapsesOrbit f z := by
  have : NeZero r := ⟨by omega⟩
  obtain ⟨g, hgc, hgm, hge⟩ := oz hr hnp hd n hn
  refine ⟨fun z => g z 0, (continuous_apply 0).comp_continuousOn hgc, fun z hz hcol => ?_⟩
  rw [collapsesOrbit_iff] at hcol
  have hW := hgm hz
  apply (SW_subset_Wne hW).2
  rw [← pr_of_mem_W hW.1, pr_eq_zero_iff]
  have key : ∀ a : Fin r, g z (-a) = g z 0 := by
    intro a
    have h1 : g (tupAct (finRotate r ^ a.val) z) 0 = g z 0 := by
      rw [tupAct_finRotate_pow_val]
      exact hcol a
    rw [tupAct_finRotate_pow_eq (fun z hz => tupAct_mem_J _ hz) hge _ z hz,
      tupAct_finRotate_pow_val] at h1
    simpa using h1
  intro i j
  rw [← neg_neg i, ← neg_neg j, key, key]

end AdmissiblePrescribable

end
