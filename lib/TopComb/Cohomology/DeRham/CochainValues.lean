module

public import TopComb.Cohomology.DeRham.SimplexForms
public import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic

public section

/-!
# Real cochains as functions on simplices

Real functions on the simplices of a simplicial set, with the alternating face sum `δV`, the
Alexander–Whitney cup product `cupV` and its Leibniz rule, and the coboundary predicate `Bd`.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/CochainValues.lean`.
-/

noncomputable section
open CategoryTheory Limits TauCeti
open scoped Simplicial

namespace TopComb.CochainValues

variable (L : SSet.{0})

/-- The coboundary of a real function on `n`-simplices. -/
@[expose] def δV {n : ℕ} (f : L _⦋n⦌ → ℝ) (σ : L _⦋n + 1⦌) : ℝ :=
  ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) * f (L.δ i σ)

/-- The Alexander–Whitney cup product of real functions on simplices. -/
@[expose] def cupV {p q n : ℕ} (h : p + q = n) (f : L _⦋p⦌ → ℝ) (g : L _⦋q⦌ → ℝ) (σ : L _⦋n⦌) : ℝ :=
  f (L.map (SimplexCategory.subinterval 0 p (by omega)).op σ) *
    g (L.map (SimplexCategory.subinterval p q (by omega)).op σ)

/-- Coboundaries of real functions on simplices; in degree `0` only `0`. -/
@[expose] def Bd (n : ℕ) : (L _⦋n⦌ → ℝ) → Prop :=
  match n with
  | 0 => fun f ↦ f = 0
  | m + 1 => fun f ↦ ∃ u : L _⦋m⦌ → ℝ, f = δV L u

variable {L}

theorem δV_add {n : ℕ} (f g : L _⦋n⦌ → ℝ) : δV L (f + g) = δV L f + δV L g := by
  funext σ; simp [δV, mul_add, Finset.sum_add_distrib]

theorem δV_smul {n : ℕ} (c : ℝ) (f : L _⦋n⦌ → ℝ) : δV L (c • f) = c • δV L f := by
  funext σ; simp [δV, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem δV_zero {n : ℕ} : δV L (0 : L _⦋n⦌ → ℝ) = 0 := by
  funext σ; simp [δV]

theorem Bd_zero (n : ℕ) : Bd L n 0 := by
  cases n with
  | zero => rfl
  | succ m => exact ⟨0, δV_zero.symm⟩

theorem Bd_add {n : ℕ} {f g : L _⦋n⦌ → ℝ} (hf : Bd L n f) (hg : Bd L n g) : Bd L n (f + g) := by
  cases n with
  | zero => change f = 0 at hf; change g = 0 at hg; change f + g = 0; simp [hf, hg]
  | succ m =>
    obtain ⟨u, rfl⟩ := hf
    obtain ⟨v, rfl⟩ := hg
    exact ⟨u + v, (δV_add u v).symm⟩

theorem Bd_δV {m : ℕ} (u : L _⦋m⦌ → ℝ) : Bd L (m + 1) (δV L u) := ⟨u, rfl⟩

theorem cupV_sub_left {p q n : ℕ} (h : p + q = n) (f f' : L _⦋p⦌ → ℝ) (g : L _⦋q⦌ → ℝ) :
    cupV L h (f - f') g = cupV L h f g - cupV L h f' g := by
  funext σ; simp [cupV, sub_mul]

theorem cupV_sub_right {p q n : ℕ} (h : p + q = n) (f : L _⦋p⦌ → ℝ) (g g' : L _⦋q⦌ → ℝ) :
    cupV L h f (g - g') = cupV L h f g - cupV L h f g' := by
  funext σ; simp [cupV, mul_sub]

theorem cupV_zero_left {p q n : ℕ} (h : p + q = n) (g : L _⦋q⦌ → ℝ) :
    cupV L h (0 : L _⦋p⦌ → ℝ) g = 0 := by
  funext σ; simp [cupV]

theorem cupV_zero_right {p q n : ℕ} (h : p + q = n) (f : L _⦋p⦌ → ℝ) :
    cupV L h f (0 : L _⦋q⦌ → ℝ) = 0 := by
  funext σ; simp [cupV]

/-- The Leibniz rule for the cup product of functions on simplices. -/
theorem δV_cupV {p q : ℕ} (f : L _⦋p⦌ → ℝ) (g : L _⦋q⦌ → ℝ) :
    δV L (cupV L rfl f g) =
      cupV L (show p + 1 + q = p + q + 1 by omega) (δV L f) g +
        (-1 : ℝ) ^ p • cupV L (show p + (q + 1) = p + q + 1 by omega) f (δV L g) := by
  funext σ
  have := SimplexForms.aw_leibniz (p := p) (q := q) (fun τ ↦ f (L.map τ.op σ))
    (fun τ ↦ g (L.map τ.op σ))
  simp only [δV, cupV, Pi.add_apply, Pi.smul_apply, smul_eq_mul, SimplicialObject.δ_def,
    ← Functor.map_comp_apply, ← op_comp] at this ⊢
  rw [this, Finset.sum_mul]

end TopComb.CochainValues
