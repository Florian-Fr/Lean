module

public import AdmissiblePrescribable.Prescribable.Inputs
public import AdmissiblePrescribable.Basic.Rep
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# The regular embedding `(ℤ/p)^α ↪ 𝔖_r` (paper, proof of Thm. 8.4)

For `r = p^α` a prime power, identify `[r]` with `(ℤ/p)^α` and let `(ℤ/p)^α` act on itself by
translations [Adem–Milgram, *Cohomology of finite groups*, Ex. III.2.7]. This gives a subgroup
`H ≤ 𝔖_r` whose elements commute and satisfy `h^p = 1`, and which acts transitively on `[r]`.

A transitive subgroup has no fixed point on `S(W_r^{⊕D})`: a fixed vector is constant, and a
constant vector with coordinate sum `0` is `0`.

* `exists_regular_subgroup`: the regular embedding;
* `exists_tupAct_ne_of_transitive`: no fixed point on `S(W_r^{⊕D})`;
* `not_isNConnected_of_map_Wne`: for `r` a prime power, an `m`-connected `𝔖_r`-space
  (`m = (r-1)D - 1`) has no `𝔖_r`-map to `W_r^{⊕D} ∖ 0`: restrict to the regular `(ℤ/p)^α`,
  normalize to the sphere, and apply `VolovikovInput`.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

/-- **The regular embedding** `(ℤ/p)^α ↪ 𝔖_r` for `r = p^α`: a subgroup of `𝔖_r` whose elements
commute and have `h^p = 1`, acting transitively on `[r]`. -/
theorem exists_regular_subgroup {r : ℕ} (hr : IsPrimePow r) :
    ∃ p, p.Prime ∧ ∃ H : Subgroup (Equiv.Perm (Fin r)),
      (∀ g ∈ H, ∀ h ∈ H, g * h = h * g) ∧ (∀ h ∈ H, h ^ p = 1) ∧
      ∀ i j : Fin r, ∃ h ∈ H, h i = j := by
  obtain ⟨p, k, hp, -, rfl⟩ := (isPrimePow_nat_iff _).1 hr
  have : Fact p.Prime := ⟨hp⟩
  have hcard : Fintype.card (Fin k → ZMod p) = Fintype.card (Fin (p ^ k)) := by
    simp [ZMod.card]
  let e : (Fin k → ZMod p) ≃ Fin (p ^ k) := Fintype.equivOfCardEq hcard
  let τ : (Fin k → ZMod p) → Equiv.Perm (Fin (p ^ k)) := fun a =>
    (e.symm.trans (Equiv.addRight a)).trans e
  have hτ : ∀ a x, τ a x = e (e.symm x + a) := fun _ _ => rfl
  let H : Subgroup (Equiv.Perm (Fin (p ^ k))) :=
    { carrier := {σ | ∃ a, ∀ x, σ x = e (e.symm x + a)}
      one_mem' := ⟨0, fun x => by simp⟩
      mul_mem' := by
        rintro σ ρ ⟨a, ha⟩ ⟨b, hb⟩
        exact ⟨b + a, fun x => by simp [Equiv.Perm.mul_apply, ha, hb, add_assoc]⟩
      inv_mem' := by
        rintro σ ⟨a, ha⟩
        refine ⟨-a, fun x => ?_⟩
        rw [Equiv.Perm.inv_eq_iff_eq, ha]
        simp }
  have hmem : ∀ σ, σ ∈ H ↔ ∃ a, ∀ x, σ x = e (e.symm x + a) := fun _ => Iff.rfl
  refine ⟨p, hp, H, ?_, ?_, ?_⟩
  · rintro g ⟨a, ha⟩ h ⟨b, hb⟩
    ext x
    simp [Equiv.Perm.mul_apply, ha, hb, add_assoc, add_comm a b]
  · rintro h ⟨a, ha⟩
    have hpow : ∀ n : ℕ, ∀ x, (h ^ n) x = e (e.symm x + n • a) := by
      intro n
      induction n with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        rw [pow_succ, Equiv.Perm.mul_apply, ih, ha, succ_nsmul]
        simp [add_assoc, add_comm a]
    have hpa : p • a = 0 := by
      funext i
      simp [nsmul_eq_mul]
    ext x
    simp [hpow, hpa]
  · intro i j
    refine ⟨τ (e.symm j - e.symm i), (hmem _).2 ⟨_, hτ _⟩, ?_⟩
    simp [hτ]

/-- A subgroup of `𝔖_r` acting transitively on `[r]` has no fixed point on `S(W_r^{⊕D})`. -/
theorem exists_tupAct_ne_of_transitive {r D : ℕ} {H : Subgroup (Equiv.Perm (Fin r))}
    (hH : ∀ i j : Fin r, ∃ h ∈ H, h i = j) {y : Fin r → Fin D → ℝ} (hy : y ∈ SW r D) :
    ∃ h ∈ H, tupAct h y ≠ y := by
  by_contra hcon
  push Not at hcon
  have hconst : ∀ i j, y i = y j := by
    intro i j
    obtain ⟨h, hh, hij⟩ := hH i j
    have hji : h.symm j = i := (Equiv.symm_apply_eq h).2 hij.symm
    have := congrFun (hcon h hh) j
    rwa [tupAct_apply, hji] at this
  have hzero : ∀ i, y i = 0 := by
    intro i
    have hsum : ∑ j, y j = (r : ℝ) • y i := by
      rw [Finset.sum_congr rfl fun j _ => hconst j i]
      simp [← Nat.cast_smul_eq_nsmul ℝ]
    have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos i).ne'
    have h0 : (r : ℝ) • y i = 0 := by rw [← hsum]; exact hy.1
    exact (smul_eq_zero.1 h0).resolve_left hr
  have h1 := hy.2
  simp [hzero] at h1

/-- For `r` a prime power and `m = (r-1)D - 1`, an `m`-connected space with a continuous
`𝔖_r`-action has no `𝔖_r`-map to `W_r^{⊕D} ∖ 0` (via `VolovikovInput`, restricted to the regular
`(ℤ/p)^α ≤ 𝔖_r`). -/
theorem not_isNConnected_of_map_Wne {r D : ℕ} (hr : IsPrimePow r) (vol : VolovikovInput r D)
    {X : Type} [TopologicalSpace X] [MulAction (Equiv.Perm (Fin r)) X]
    [ContinuousConstSMul (Equiv.Perm (Fin r)) X] {g : X → Fin r → Fin D → ℝ}
    (hg : Continuous g) (hgW : ∀ x, g x ∈ Wne r D)
    (hge : ∀ (π : Equiv.Perm (Fin r)) (x : X), g (π • x) = tupAct π (g x)) :
    ¬ TopologicalSpace.IsNConnected ((r - 1) * D - 1) X := by
  obtain ⟨p, hp, H, hcomm, htors, htrans⟩ := exists_regular_subgroup hr
  intro hconn
  have : ContinuousConstSMul H X := ⟨fun h => by
    simpa only [Subgroup.smul_def] using continuous_const_smul (h : Equiv.Perm (Fin r))⟩
  refine vol p hp H hcomm htors (fun y hy => exists_tupAct_ne_of_transitive htrans hy) X hconn
    (normalize ∘ g) (continuousOn_normalize.comp_continuous hg hgW)
    (fun x => normalize_mem_SW (hgW x)) ?_
  intro h x
  simp only [Function.comp_apply]
  rw [Subgroup.smul_def, hge, normalize_tupAct]

end AdmissiblePrescribable

end
