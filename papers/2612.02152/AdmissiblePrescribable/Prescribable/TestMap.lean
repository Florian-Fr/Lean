module

public import AdmissiblePrescribable.Prescribable.Defs
public import AdmissiblePrescribable.Basic.Rep

@[expose] public section

/-!
# The deleted-product test map

For `f : Δ_N → ℝ^d`, the test map `x ↦ pr (f(x₁), …, f(x_r))` is an `𝔖_r`-map
`Π_r^{dd}(Δ_N) → W_r^{⊕d}`. It vanishes exactly at tuples with `f(x₁) = ⋯ = f(x_r)`. So if `f`
maps no `r` pairwise disjoint faces of dimensions `≤ dᵢ` to sets with a common point, the test
map lands in `W_r^{⊕d} ∖ 0` (`isSrMap_testPi`).

This is the standard configuration-space/test-map reduction. The paper uses it in the proofs of
Theorems 4.3, 7.1, 8.1 and 8.4.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

variable {r N d : ℕ}

/-- The test map `x ↦ pr (f(x₁), …, f(x_r))`. -/
def testPi (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (x : Fin r → Fin (N + 1) → ℝ) :
    Fin r → Fin d → ℝ :=
  pr fun i => f (x i)

theorem testPi_tupAct (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (π : Equiv.Perm (Fin r))
    (x : Fin r → Fin (N + 1) → ℝ) : testPi f (tupAct π x) = tupAct π (testPi f x) :=
  pr_tupAct π fun i => f (x i)

theorem testPi_mem_W (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (x : Fin r → Fin (N + 1) → ℝ) :
    testPi f x ∈ W r d :=
  pr_mem_W _

theorem testPi_eq_zero_iff {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} {x : Fin r → Fin (N + 1) → ℝ} :
    testPi f x = 0 ↔ ∀ i j, f (x i) = f (x j) :=
  pr_eq_zero_iff

theorem continuousOn_testPi {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f (Simplex N)) :
    ContinuousOn (testPi (r := r) f) {x | ∀ i, x i ∈ Simplex N} :=
  continuous_pr.comp_continuousOn
    (continuousOn_pi.2 fun i => hf.comp (continuous_apply i).continuousOn fun _ hx => hx i)

/-- A zero of the test map on `Π_r^{dd}(Δ_N)` gives `r` pairwise disjoint faces of dimensions
`≤ dᵢ` whose images meet: the supports of the `xᵢ`, reindexed along the permutation that witnesses
the fitting. -/
theorem exists_disjFaces_of_testPi_eq_zero {dd : Fin r → ℕ} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    {x : Fin r → Fin (N + 1) → ℝ} (hx : x ∈ PiSet r N dd) (h0 : testPi f x = 0) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), DisjFaces dd σ ∧ ImagesMeet f σ := by
  obtain ⟨hS, hdisj, π, hπ⟩ := hx
  have heq := testPi_eq_zero_iff.1 h0
  refine ⟨fun j => supp (x (π.symm j)), ⟨fun j => ⟨supp_nonempty_of_mem_Simplex (hS _), ?_⟩,
    fun i j hij => hdisj _ _ (π.symm.injective.ne hij)⟩, ?_⟩
  · have := hπ (π.symm j)
    rw [Equiv.apply_symm_apply] at this
    exact this
  · rcases isEmpty_or_nonempty (Fin r) with hr | ⟨⟨i₀⟩⟩
    · exact ⟨0, fun i => hr.elim i⟩
    · exact ⟨f (x i₀), fun j => ⟨x (π.symm j), mem_face_supp (hS _), heq _ _⟩⟩

/-- If `f` maps no `r` pairwise disjoint faces of dimensions `≤ dᵢ` to sets with a common point,
the test map is an `𝔖_r`-map `Π_r^{dd}(Δ_N) → W_r^{⊕d} ∖ 0`. -/
theorem isSrMap_testPi {dd : Fin r → ℕ} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f (Simplex N))
    (hno : ∀ σ : Fin r → Finset (Fin (N + 1)), DisjFaces dd σ → ¬ ImagesMeet f σ) :
    IsSrMap tupAct tupAct (PiSet r N dd) (Wne r d) (testPi f) :=
  ⟨(continuousOn_testPi hf).mono fun _ hx => hx.1,
    fun x hx => ⟨testPi_mem_W f x, fun h0 => by
      obtain ⟨σ, hσ, hm⟩ := exists_disjFaces_of_testPi_eq_zero hx h0
      exact hno σ hσ hm⟩,
    fun π x _ => testPi_tupAct f π x⟩

end AdmissiblePrescribable

end
