module

public import AdmissiblePrescribable.Basic.Rep

@[expose] public section

/-!
# Averaging (Blueprint Lemma 1.3) and equivariant extension (Blueprint Lemma 8.4)

For a `𝔖_r`-action `actE` on `E` and `h : E → (Fin r → M)`,
`average actE h x = |𝔖_r|⁻¹ ∑_γ γ⁻¹ • h (γ • x)` is equivariant, continuous where `h` is, and
agrees with `h` wherever `h` is already equivariant. Combined with Tietze's extension theorem
and `pr`, this extends an `𝔖_r`-map from a closed invariant set into `W` to the whole space.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

variable {r : ℕ}

theorem tupAct_finset_sum {M : Type*} [AddCommMonoid M] {ι : Type*} (π : Equiv.Perm (Fin r))
    (s : Finset ι) (y : ι → Fin r → M) : tupAct π (∑ k ∈ s, y k) = ∑ k ∈ s, tupAct π (y k) := by
  funext i
  simp [Finset.sum_apply]

/-- `actE` is a (left) action of `𝔖_r`. -/
structure IsAct {E : Type*} (actE : Equiv.Perm (Fin r) → E → E) : Prop where
  one : ∀ x, actE 1 x = x
  mul : ∀ γ σ x, actE (γ * σ) x = actE γ (actE σ x)

theorem isAct_tupAct {α : Type*} : IsAct (tupAct (r := r) (α := α)) :=
  ⟨tupAct_one, tupAct_mul⟩

theorem isAct_hAct {N : ℕ} : IsAct (hAct (r := r) (N := N)) :=
  ⟨fun _ => rfl, fun γ σ x => by simp [hAct, tupAct_mul, qAct_mul]⟩

variable {E : Type*} {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- **Lemma 1.3.** The average `|𝔖_r|⁻¹ ∑_γ γ⁻¹ • h (γ • x)`. -/
def average (actE : Equiv.Perm (Fin r) → E → E) (h : E → Fin r → M) (x : E) : Fin r → M :=
  ((Fintype.card (Equiv.Perm (Fin r)) : ℝ))⁻¹ • ∑ γ, tupAct γ⁻¹ (h (actE γ x))

theorem average_equivariant {actE : Equiv.Perm (Fin r) → E → E} (hact : IsAct actE)
    (h : E → Fin r → M) (σ : Equiv.Perm (Fin r)) (x : E) :
    average actE h (actE σ x) = tupAct σ (average actE h x) := by
  unfold average
  have hsum : ∑ γ, tupAct γ⁻¹ (h (actE γ (actE σ x))) =
      ∑ τ, tupAct σ (tupAct τ⁻¹ (h (actE τ x))) := by
    refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun γ => ?_
    simp only [Equiv.coe_mulRight, mul_inv_rev, hact.mul, ← tupAct_mul, mul_inv_cancel_left]
  rw [hsum, ← tupAct_finset_sum, tupAct_smul]

/-- On points where `h` is already equivariant, averaging does nothing. -/
theorem average_eq_of_equivariant {actE : Equiv.Perm (Fin r) → E → E} {h : E → Fin r → M}
    {x : E} (hx : ∀ γ, h (actE γ x) = tupAct γ (h x)) : average actE h x = h x := by
  unfold average
  simp only [hx, tupAct_inv_tupAct, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

theorem continuousOn_average [TopologicalSpace E] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousSMul ℝ M] {actE : Equiv.Perm (Fin r) → E → E} {h : E → Fin r → M} {X : Set E}
    (hh : ContinuousOn h X) (hcont : ∀ γ, Continuous (actE γ))
    (hinv : ∀ γ, Set.MapsTo (actE γ) X X) : ContinuousOn (average actE h) X := by
  unfold average
  have hs : ContinuousOn (fun x => ∑ γ, tupAct γ⁻¹ (h (actE γ x))) X :=
    continuousOn_finsetSum _ fun γ _ =>
      (continuous_tupAct γ⁻¹).comp_continuousOn (hh.comp (hcont γ).continuousOn (hinv γ))
  exact (continuousOn_const (c := ((Fintype.card (Equiv.Perm (Fin r)) : ℝ))⁻¹)).smul hs

theorem continuous_average [TopologicalSpace E] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousSMul ℝ M] {actE : Equiv.Perm (Fin r) → E → E} {h : E → Fin r → M}
    (hh : Continuous h) (hcont : ∀ γ, Continuous (actE γ)) : Continuous (average actE h) := by
  rw [← continuousOn_univ]
  exact continuousOn_average hh.continuousOn hcont fun _ _ _ => Set.mem_univ _

theorem average_mem_W {d : ℕ} {actE : Equiv.Perm (Fin r) → E → E} {h : E → Fin r → Fin d → ℝ}
    {x : E} (hx : ∀ γ, h (actE γ x) ∈ W r d) : average actE h x ∈ W r d := by
  unfold average
  exact smul_mem_W _ (sum_mem_W _ fun γ _ => tupAct_mem_W _ (hx γ))

/-- **Lemma 8.4 (equivariant extension).** Let `A` be a closed invariant subset of a metric
`𝔖_r`-space `E`, and `L` an `𝔖_r`-map `A → W_r^{⊕D}`. Then `L` extends to a continuous map
`E → W_r^{⊕D}` that is equivariant everywhere. -/
theorem exists_equivariant_extension [MetricSpace E] {D : ℕ}
    {actE : Equiv.Perm (Fin r) → E → E} (hact : IsAct actE) (hcont : ∀ γ, Continuous (actE γ))
    {A : Set E} (hA : IsClosed A) (hAinv : ∀ γ, Set.MapsTo (actE γ) A A)
    {L : E → Fin r → Fin D → ℝ} (hL : IsSrMap actE tupAct A (W r D) L) :
    ∃ L' : E → Fin r → Fin D → ℝ, Continuous L' ∧ (∀ x, L' x ∈ W r D) ∧
      (∀ γ x, L' (actE γ x) = tupAct γ (L' x)) ∧ ∀ x ∈ A, L' x = L x := by
  let F : C(A, Fin r → Fin D → ℝ) := ⟨fun x => L x, hL.1.domRestrict⟩
  obtain ⟨g, hg⟩ := F.exists_restrict_eq hA
  have hgA : ∀ x ∈ A, g x = L x := fun x hx => DFunLike.congr_fun hg ⟨x, hx⟩
  refine ⟨average actE (fun x => pr (g x)), continuous_average (continuous_pr.comp g.continuous)
    hcont, fun x => average_mem_W fun γ => pr_mem_W _, average_equivariant hact _, ?_⟩
  intro x hx
  rw [average_eq_of_equivariant fun γ => ?_]
  · rw [hgA x hx, pr_of_mem_W (hL.2.1 hx)]
  · rw [hgA _ (hAinv γ hx), hgA x hx, pr_of_mem_W (hL.2.1 (hAinv γ hx)),
      pr_of_mem_W (hL.2.1 hx), hL.2.2 γ x hx]

end AdmissiblePrescribable

end
