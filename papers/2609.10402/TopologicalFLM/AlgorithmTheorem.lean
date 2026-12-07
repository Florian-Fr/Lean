module

public import TopologicalFLM.OperationCounts

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms

variable {V F C : Type} [Fintype V] [Field F] {K : AbstractSimplicialComplex V}
def ringWork [DecidableEq V] (oracle : Oracle V F C) (fs : Facets V) (r L k : ℕ) :=
  let D := depth (coeff r) L
  ringCharge (access oracle fs r L) r D (volume fs L D) k
/-- Theorem 29(2), as a quasipolynomial reduction to the standard
expanded-face and finite-field linear algebra algorithms. -/
theorem ring_quasipolynomial [DecidableEq V] (u : HF F K.Realization 0) (oracle : Oracle V F C)
    (ho : OrdinaryInput oracle) (hu : UnitInput K u)
    (small : ∀ faces D,Small (oracle faces) D faces.card)
    (fs : Facets V) (hp : Presents K fs) (r L : ℕ) (hr : 0 < r) (hn : 2 ≤ Fintype.card V) (hl : Fintype.card V ≤ L)
    (hf : Fits fs L) :
    Presentation (skeletalMap K u (depth (coeff r) L)) r (depth (coeff r) L) (access oracle fs r L) (ringGrid oracle fs r L) ∧
    ∀ k,(ringWork oracle fs r L k:ℝ) ≤ Real.exp (((32*(coeff r:ℝ)+40)*(4*k+4))*Real.log (L:ℝ)^3) := by
  refine ⟨ring_algorithm K u oracle ho hu fs hp r L hr hn hl,fun k => ?_⟩
  let D := depth (coeff r) L
  let W := volume fs L D
  have hw : (expand fs D).card ≤ W := (output_bound _ _).trans (by unfold W volume;omega)
  have sm : Small (access oracle fs r L) D W := by
    intro d hd;obtain ⟨h,h'⟩ := small (expand fs D) D d hd
    exact ⟨h.trans hw,fun s => (h' s).trans hw⟩
  have hb := ring_charge_bound r W k sm (by unfold W volume;omega) (by unfold W volume;omega)
  calc
    _ ≤ (W:ℝ)^(4*k+4) := by exact_mod_cast hb
    _ ≤ _ := by simpa using polynomial_work fs (coeff r) L (4*k+4) (hn.trans hl) hf

variable [LinearOrder V]
open Sheets
def heightWork (s : V → V) (fs : Facets V) (L k : ℕ) :=
  heightCharge s fs (depth 8 L) (volume fs L (depth 8 L)) k
/-- Theorem 29(1) under the classical height/index inequality, the
sheet formula on ordered simplex orbits, and binary Gaussian elimination. -/
theorem height_quasipolynomial (t : Involution K) (w : Height.H (QuotientSpace t) 1)
    (formula : FormulaInput t w) (ind : IndexInput t w)
    (test : Solver V) (elim : EliminationInput test) (fs : Facets V) (hp : Presents K fs) (L)
    (hn : 2 ≤ Fintype.card V) (hl : Fintype.card V ≤ L) (hf : Fits fs L) :
    Maximum (PowerNonzero t w) (compute t.s test fs L) ∧
    ∀ k,(heightWork t.s fs L k:ℝ) ≤ Real.exp ((296*(4*k+2))*Real.log (L:ℝ)^3) := by
  refine ⟨height t w formula ind test elim fs hp L hn hl hf.1,fun k => ?_⟩
  calc
    _ ≤ (volume fs L (depth 8 L):ℝ)^(4*k+2) := by exact_mod_cast height_charge_bound t.s fs L (depth 8 L) k (hn.trans hl)
    _ ≤ _ := by
      have h := polynomial_work fs 8 L (4*k+2) (hn.trans hl) hf
      norm_num at h;exact h
end TopologicalFLM.Algorithms
