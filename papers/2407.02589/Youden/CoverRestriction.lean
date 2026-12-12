module

public import Youden.CoverDefs
public import Mathlib.Data.Fin.Tuple.Embedding

@[expose] public section

/-! # General position under deletion and hyperplane restriction -/

noncomputable section
namespace Youden.Cover

open Module Finset

variable {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {f : Fin (n+1) → Module.Dual ℝ E}

/-- Deleting the final functional preserves general position. -/
theorem GeneralPosition.initial (h : GeneralPosition f) : GeneralPosition (initial f) := by
  intro m e hm
  exact h (e.trans Fin.castSuccEmb) hm

/-- In positive ambient dimension every functional in general position is nonzero. -/
theorem GeneralPosition.last_ne_zero (h : GeneralPosition f) (hd : 0 < finrank ℝ E) :
    f (Fin.last n) ≠ 0 := by
  let e : Fin 1 ↪ Fin (n+1) := ⟨fun _ => Fin.last n, fun _ _ _ => Subsingleton.elim _ _⟩
  exact (h e hd).ne_zero 0

variable [FiniteDimensional ℝ E]

/-- The kernel of the final nonzero functional has codimension one. -/
theorem finrank_hyperplane (h : f (Fin.last n) ≠ 0) :
    finrank ℝ (hyperplane f) + 1 = finrank ℝ E :=
  Module.Dual.finrank_ker_add_one_of_ne_zero h

omit [FiniteDimensional ℝ E] in
/-- A functional which vanishes on the kernel of a nonzero functional is proportional to it. -/
private theorem eq_smul_of_zero_on_ker {a b : Module.Dual ℝ E} (ha : a ≠ 0)
    (hb : ∀ y : a.ker, b y = 0) : ∃ c : ℝ, b = c • a := by
  obtain ⟨u, hu⟩ := LinearMap.surjective ha (1 : ℝ)
  refine ⟨b u, LinearMap.ext fun v => ?_⟩
  have hv : v - a v • u ∈ a.ker := by simp [LinearMap.mem_ker, hu]
  have hz := hb ⟨_, hv⟩
  simpa [LinearMap.smul_apply, smul_eq_mul, mul_comm] using (sub_eq_zero.mp (by
    simpa only [map_sub, map_smul, smul_eq_mul] using hz : b v - a v * b u = 0))

/-- Restricting all other functionals to the final hyperplane preserves general
position in its intrinsic dimension. -/
theorem GeneralPosition.restrict (h : GeneralPosition f) (hd : 0 < finrank ℝ E) :
    GeneralPosition (restrict f) := by
  intro m e hm
  let e' := e.trans Fin.castSuccEmb
  have hlast : Fin.last n ∉ Set.range e' := by
    rintro ⟨j, hj⟩
    exact Fin.castSucc_ne_last (e j) hj
  let e'' := Fin.Embedding.snoc e' hlast
  have hne := h.last_ne_zero hd
  have hdim := finrank_hyperplane hne
  have hi := h e'' (by omega)
  apply Fintype.linearIndependent_iff.mpr
  intro w hw i
  let L : Module.Dual ℝ E := ∑ j, w j • Cover.initial f (e j)
  have hz (y : hyperplane f) : L y = 0 := by
    simpa only [L, LinearMap.sum_apply, LinearMap.smul_apply, Cover.restrict, LinearMap.comp_apply,
      Submodule.subtype_apply, LinearMap.zero_apply] using
      congrArg (fun g : Module.Dual ℝ (hyperplane f) => g y) hw
  obtain ⟨c, hc⟩ := eq_smul_of_zero_on_ker hne hz
  let w' : Fin (m+1) → ℝ := Fin.snoc w (-c)
  have hall : ∑ j, w' j • f (e'' j) = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [w', e'', Fin.snoc_castSucc, Fin.snoc_last, Fin.Embedding.snoc_castSucc, Fin.Embedding.snoc_last]
    change L + (-c) • f (Fin.last n) = 0
    rw [hc, ← add_smul, add_neg_cancel, zero_smul]
  simpa only [w', Fin.snoc_castSucc] using Fintype.linearIndependent_iff.mp hi _ hall i.castSucc

end Youden.Cover
