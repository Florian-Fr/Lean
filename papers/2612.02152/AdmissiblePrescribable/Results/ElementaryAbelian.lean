module

public import AdmissiblePrescribable.Results.OrbitCollapse
public import TopComb.Volovikov.Ozaydin

@[expose] public section

/-!
# Orbit collapsing for elementary abelian groups (§9.1, after Theorem 9.7)

For `r = p^α` the elementary abelian group `(ℤ/p)^α` acts on `[r]` regularly (by translations
of `(ℤ/p)^α ≅ [r]`) and hence on `[r]^{*(n+1)}`. The paper remarks after Theorem 9.7 that the
proof of Theorem 9.7, with Volovikov's theorem in place of Dold's, shows: for `n ≥ (r-1)d`, every
continuous map `[r]^{*(n+1)} → ℝ^d` collapses some `(ℤ/p)^α`-orbit to one point.

* `exists_collapsesOrbit_of_elementaryAbelian`: for every subgroup `H ≤ 𝔖_r` whose elements
  commute, have order dividing a prime `p`, and which acts transitively on `[r]`.
* `exists_collapsesOrbit_of_isPrimePow`: for `r` a prime power, with the regular subgroup of
  `exists_regular_subgroup`.

Proof. Such an `H` acts simply transitively on `[r]` (`eq_of_apply_eq`): for each `i` there is a
unique `σᵢ ∈ H` with `σᵢ 0 = i`. The test map `z ↦ (f(σᵢ⁻¹ · z))ᵢ`, projected to `W_r^{⊕d}`, is
`H`-equivariant, and it vanishes exactly at points whose `H`-orbit `f` collapses. A transitive
subgroup has no fixed point on `S(W_r^{⊕d})` (`exists_tupAct_ne_of_transitive`), and the
realization of `[r]^{*(n+1)}` is `(n-1)`-connected (`isConnBelow_joinCx`), so Volovikov's
theorem (`Volovikov.not_equivariant_of_isNConnected`) gives a zero.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable
open TopComb

variable {r d n : ℕ}

/-- In a commutative subgroup of `𝔖_r` acting transitively on `[r]`, an element is determined by
its value at one point. -/
theorem eq_of_apply_eq {H : Subgroup (Equiv.Perm (Fin r))}
    (hcomm : ∀ g ∈ H, ∀ h ∈ H, g * h = h * g) (htrans : ∀ i j : Fin r, ∃ h ∈ H, h i = j)
    {g h : Equiv.Perm (Fin r)} (hg : g ∈ H) (hh : h ∈ H) {i : Fin r} (he : g i = h i) :
    g = h := by
  ext j
  obtain ⟨k, hk, rfl⟩ := htrans i j
  have hc : ∀ g ∈ H, g (k i) = k (g i) := fun g hg => by
    simpa [Equiv.Perm.mul_apply] using congrArg (fun π : Equiv.Perm (Fin r) => π i)
      (hcomm g hg k hk)
  rw [hc g hg, hc h hh, he]

/-- **Orbit collapsing on an `H`-space** (the argument of Theorem 9.7 of arXiv:2612.02152 with
Volovikov's theorem): let `H ≤ 𝔖_r` be a subgroup whose elements commute and satisfy `h^p = 1` for
a prime `p`, acting transitively on `[r]`. Let `X` be an `((r-1)d - 1)`-connected `H`-space with an
equivariant map `ι : X → (ℝ^{n+1})^r` into an `H`-invariant set `S`. Then every map `f : S → ℝ^d`,
continuous on `S`, is constant on the `H`-orbit of some point `ι x`. -/
theorem exists_collapse_of_map {p : ℕ} (hp : p.Prime)
    {H : Subgroup (Equiv.Perm (Fin r))} (hcomm : ∀ g ∈ H, ∀ h ∈ H, g * h = h * g)
    (hpow : ∀ h ∈ H, h ^ p = 1) (htrans : ∀ i j : Fin r, ∃ h ∈ H, h i = j)
    {X : Type} [TopologicalSpace X] [MulAction H X] [ContinuousConstSMul H X]
    (hX : TopologicalSpace.IsNConnected ((r - 1) * d - 1) X)
    {ι : X → Fin r → Fin (n + 1) → ℝ} (hι : Continuous ι)
    (hιe : ∀ (h : H) (x : X), ι (h • x) = tupAct (h : Equiv.Perm (Fin r)) (ι x))
    {S : Set (Fin r → Fin (n + 1) → ℝ)} (hιS : ∀ x, ι x ∈ S)
    (hS : ∀ h ∈ H, ∀ z ∈ S, tupAct h z ∈ S)
    {f : (Fin r → Fin (n + 1) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f S) :
    ∃ x, ∀ h ∈ H, f (tupAct h (ι x)) = f (ι x) := by
  classical
  obtain ⟨x₀⟩ := (TopologicalSpace.isNConnected_iff.1 hX).1
  -- The degenerate cases: `ℝ^0` is a point, and `𝔖_1` and `𝔖_0` are trivial.
  rcases Nat.eq_zero_or_pos ((r - 1) * d) with h0 | hpos
  · refine ⟨x₀, fun h hh => ?_⟩
    rcases Nat.mul_eq_zero.1 h0 with h1 | h1
    · have : Subsingleton (Fin r) := Fin.subsingleton_iff_le_one.2 (by omega)
      rw [show h = 1 from Equiv.ext fun _ => Subsingleton.elim _ _, tupAct_one]
    · subst h1
      exact Subsingleton.elim _ _
  have hr : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h] at hpos; simp at hpos
    · exact h
  by_contra hcon
  push Not at hcon
  -- `σ i ∈ H` is the element with `σ i 0 = i`.
  let i0 : Fin r := ⟨0, hr⟩
  choose σ hσH hσ using htrans i0
  have hσ_eq : ∀ g ∈ H, σ (g i0) = g := fun g hg =>
    eq_of_apply_eq hcomm htrans (hσH _) hg (hσ _)
  -- The test map `F x = pr (i ↦ f (σᵢ⁻¹ · ι x))`.
  let Φ : (Fin r → Fin (n + 1) → ℝ) → Fin r → Fin d → ℝ :=
    fun z i => f (tupAct (σ i)⁻¹ z)
  have hΦ : ∀ h ∈ H, ∀ z, Φ (tupAct h z) = tupAct h (Φ z) := by
    intro h hh z
    funext i
    simp only [Φ, tupAct_apply, ← tupAct_mul]
    congr 2
    -- `σᵢ⁻¹ h = σ_{h⁻¹ i}⁻¹`, as both `h⁻¹ σᵢ` and `σ_{h⁻¹ i}` send `0` to `h⁻¹ i`.
    have hm : h⁻¹ * σ i ∈ H := H.mul_mem (H.inv_mem hh) (hσH i)
    have := hσ_eq _ hm
    rw [Equiv.Perm.mul_apply, hσ i] at this
    rw [show h.symm i = h⁻¹ i from rfl, this, mul_inv_rev, inv_inv]
  let F : X → Fin r → Fin d → ℝ := fun x => pr (Φ (ι x))
  have hFc : Continuous F := by
    refine continuous_pr.comp (continuous_pi fun i => ?_)
    exact hf.comp_continuous ((continuous_tupAct _).comp hι)
      fun x => hS _ (H.inv_mem (hσH i)) _ (hιS x)
  have hFne : ∀ x, F x ∈ Wne r d := by
    intro x
    refine ⟨pr_mem_W _, fun h0 => ?_⟩
    obtain ⟨h, hh, hne⟩ := hcon x
    refine hne ?_
    have hall := pr_eq_zero_iff.1 h0
    -- `h = σ_{h⁻¹ 0}⁻¹`, and `σ_0 = 1`.
    have h1 : σ i0 = 1 := by
      have := hσ_eq 1 H.one_mem
      rwa [Equiv.Perm.one_apply] at this
    have h2 : σ (h⁻¹ i0) = h⁻¹ := hσ_eq _ (H.inv_mem hh)
    have := hall (h⁻¹ i0) i0
    simp only [Φ, h2, h1, inv_inv, inv_one, tupAct_one] at this
    exact this
  have hFe : ∀ (h : H) (x : X), F (h • x) = tupAct (h : Equiv.Perm (Fin r)) (F x) := by
    intro h x
    simp only [F]
    rw [hιe, hΦ _ h.2, pr_tupAct]
  refine Volovikov.not_equivariant_of_isNConnected r d p hp H hcomm hpow
    (fun y hy => exists_tupAct_ne_of_transitive htrans hy) X hX (normalize ∘ F)
    (continuousOn_normalize.comp_continuous hFc hFne) (fun x => normalize_mem_SW (hFne x)) ?_
  intro h x
  simp only [Function.comp_apply]
  rw [hFe, normalize_tupAct]

/-- **Orbit collapsing for elementary abelian groups** (arXiv:2612.02152, §9.1, after
Theorem 9.7): let `H ≤ 𝔖_r` be a subgroup whose elements commute and satisfy `h^p = 1` for a prime
`p`, acting transitively on `[r]`. For `n ≥ (r-1)d`, every continuous map `[r]^{*(n+1)} → ℝ^d`
collapses some `H`-orbit to one point. -/
theorem exists_collapsesOrbit_of_elementaryAbelian {p : ℕ} (hp : p.Prime)
    {H : Subgroup (Equiv.Perm (Fin r))} (hcomm : ∀ g ∈ H, ∀ h ∈ H, g * h = h * g)
    (hpow : ∀ h ∈ H, h ^ p = 1) (htrans : ∀ i j : Fin r, ∃ h ∈ H, h i = j) (hr : 1 ≤ r)
    (hn : (r - 1) * d ≤ n) {f : (Fin r → Fin (n + 1) → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f (J r n)) :
    ∃ z ∈ J r n, ∀ h ∈ H, f (tupAct h z) = f z := by
  classical
  -- The degenerate cases: `ℝ^0` is a point, and `𝔖_1` is trivial.
  rcases Nat.eq_zero_or_pos ((r - 1) * d) with h0 | hpos
  · obtain ⟨z, hz⟩ := J_nonempty (r := r) (N := n) hr
    refine ⟨z, hz, fun h hh => ?_⟩
    rcases Nat.mul_eq_zero.1 h0 with h1 | h1
    · obtain rfl : r = 1 := by omega
      rw [Subsingleton.elim h 1, tupAct_one]
    · subst h1
      exact Subsingleton.elim _ _
  let X := (joinCx r n).Realization
  let _ : MulAction H X := (joinCx r n).realizationMulAction H
  have : ContinuousConstSMul H X := (joinCx r n).continuousConstSMul_realization H
  have hconn : TopologicalSpace.IsNConnected ((r - 1) * d - 1) X := by
    have h : TopologicalSpace.IsConnBelow (n - 1 + 1) X := by
      rw [Nat.sub_add_cancel (show 1 ≤ n by omega)]
      exact isConnBelow_joinCx hr
    rw [isConnBelow_succ_iff_isNConnected, TopologicalSpace.isNConnected_iff] at h
    rw [TopologicalSpace.isNConnected_iff]
    exact ⟨h.1, fun j hj x => h.2 j (by omega) x⟩
  have he : ∀ (h : H) (x : X), joinToJ (h • x) = tupAct (h : Equiv.Perm (Fin r)) (joinToJ x) :=
    fun h x => joinToJ_eq_tupAct h x (h • x)
      (AbstractSimplicialComplex.realizationMulAction_smul_val _ h x)
  obtain ⟨x, hx⟩ := exists_collapse_of_map hp hcomm hpow htrans hconn continuous_joinToJ he
    joinToJ_mem_J (fun g _ z hz => tupAct_mem_J g hz) hf
  exact ⟨_, joinToJ_mem_J x, hx⟩

/-- **Orbit collapsing for `(ℤ/p)^α`** (arXiv:2612.02152, §9.1, after Theorem 9.7): for
`r = p^α` a prime power, `(ℤ/p)^α` embeds in `𝔖_r` as a subgroup `H` acting regularly on `[r]`,
and for `n ≥ (r-1)d` every continuous map `[r]^{*(n+1)} → ℝ^d` collapses some `H`-orbit to one
point. -/
theorem exists_collapsesOrbit_of_isPrimePow (hr : IsPrimePow r) :
    ∃ p, p.Prime ∧ ∃ H : Subgroup (Equiv.Perm (Fin r)),
      (∀ g ∈ H, ∀ h ∈ H, g * h = h * g) ∧ (∀ h ∈ H, h ^ p = 1) ∧
      (∀ i j : Fin r, ∃ h ∈ H, h i = j) ∧
      ∀ n, (r - 1) * d ≤ n → ∀ f : (Fin r → Fin (n + 1) → ℝ) → Fin d → ℝ,
        ContinuousOn f (J r n) → ∃ z ∈ J r n, ∀ h ∈ H, f (tupAct h z) = f z := by
  obtain ⟨p, hp, H, hcomm, hpow, htrans⟩ := exists_regular_subgroup hr
  exact ⟨p, hp, H, hcomm, hpow, htrans, fun n hn f hf =>
    exists_collapsesOrbit_of_elementaryAbelian hp hcomm hpow htrans hr.one_lt.le hn hf⟩

end AdmissiblePrescribable

end
