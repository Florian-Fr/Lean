module

public import TopComb.AlgebraicHelly.ShatterFiniteChains
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Homology rank control for finite chain diagrams

Quotient-of-cycles homology spaces and induced linear maps. An enlargement
which fills all old ambient boundaries yields a map of homology (and its dual)
whose rank is at most the rank of the map to the prescribed ambient complex.
-/

@[expose] public section

namespace TopComb.AlgebraicHelly.SubchainDiagram

open Submodule

variable {K ι : Type*} [Field K] [Preorder ι]
variable {C : ℕ → Type*} [∀ q, AddCommGroup (C q)] [∀ q, Module K (C q)]
variable {bd : ∀ q, C (q+1) →ₗ[K] C q}

/-- The cycles of degree `q` in the ambient chain complex. -/
def ambientCycles (bd : ∀ q, C (q+1) →ₗ[K] C q) (q : ℕ) : Submodule K (C q) :=
  match q with
  | 0 => ⊤
  | q+1 => (bd q).ker

/-- The cycles of degree `q` in the subcomplex at the index `i`. -/
def cycleSpace (D : SubchainDiagram (ι := ι) bd) (i : ι) (q : ℕ) : Submodule K (C q) :=
  D.V i q ⊓ ambientCycles bd q

/-- The boundaries of degree `q` in the subcomplex at the index `i`. -/
def boundarySpace (D : SubchainDiagram (ι := ι) bd) (i : ι) (q : ℕ) : Submodule K (C q) :=
  Submodule.map (bd q) (D.V i (q+1))

theorem boundarySpace_le_cycleSpace
    (hdd : ∀ q, (bd q).comp (bd (q+1)) = 0)
    (D : SubchainDiagram (ι := ι) bd) (i : ι) (q : ℕ) :
    boundarySpace D i q ≤ cycleSpace D i q := by
  refine le_inf (D.boundary i q) ?_
  cases q with
  | zero => exact le_top
  | succ q =>
    intro x hx
    obtain ⟨y, _, rfl⟩ := Submodule.mem_map.mp hx
    exact LinearMap.mem_ker.mpr (by
      have h := DFunLike.congr_fun (hdd q) y
      simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using h)

/-- The boundaries as a subspace of the cycles. -/
def cycleBoundaries (D : SubchainDiagram (ι := ι) bd) (i : ι) (q : ℕ) :
    Submodule K (cycleSpace D i q) :=
  Submodule.comap (cycleSpace D i q).subtype (boundarySpace D i q)

/-- The homology of degree `q` of the subcomplex at the index `i`: cycles modulo boundaries. -/
abbrev homologySpace (D : SubchainDiagram (ι := ι) bd) (i : ι) (q : ℕ) :=
  cycleSpace D i q ⧸ cycleBoundaries D i q

variable {D E A : SubchainDiagram (ι := ι) bd}

theorem cycleSpace_mono (h : ∀ i q, D.V i q ≤ E.V i q) (i : ι) (q : ℕ) :
    cycleSpace D i q ≤ cycleSpace E i q := inf_le_inf (h i q) le_rfl

theorem boundarySpace_mono (h : ∀ i q, D.V i q ≤ E.V i q) (i : ι) (q : ℕ) :
    boundarySpace D i q ≤ boundarySpace E i q :=
  Submodule.map_mono (h i (q+1))

/-- The inclusion-induced map on the quotient-of-cycles homology. -/
def homologyMap (h : ∀ i q, D.V i q ≤ E.V i q) (i : ι) (q : ℕ) :
    homologySpace D i q →ₗ[K] homologySpace E i q :=
  (cycleBoundaries D i q).mapQ (cycleBoundaries E i q)
    (Submodule.inclusion (cycleSpace_mono h i q))
    (by
      intro z hz
      exact boundarySpace_mono h i q hz)

theorem homologyMap_eq_zero_of_boundary_elimination
    (hDE : ∀ i q, D.V i q ≤ E.V i q)
    (hDA : ∀ i q, D.V i q ≤ A.V i q)
    (i : ι) (q : ℕ)
    (hfill : D.V i q ⊓ boundarySpace A i q ≤ boundarySpace E i q) :
    LinearMap.ker (homologyMap hDA i q) ≤ LinearMap.ker (homologyMap hDE i q) := by
  intro z hz
  obtain ⟨x, rfl⟩ := (cycleBoundaries D i q).mkQ_surjective z
  change (homologyMap hDA i q) (Submodule.Quotient.mk x) = 0 at hz
  change (homologyMap hDE i q) (Submodule.Quotient.mk x) = 0
  rw [homologyMap, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hz ⊢
  exact hfill ⟨x.property.1, hz⟩

/-- Rank comparison for the induced homology map after enlargement. -/
theorem finrank_homologyMap_le_ambient
    (hDE : ∀ i q, D.V i q ≤ E.V i q)
    (hDA : ∀ i q, D.V i q ≤ A.V i q)
    (i : ι) (q : ℕ) (hD : (D.V i q).FG)
    (hfill : D.V i q ⊓ boundarySpace A i q ≤ boundarySpace E i q) :
    Module.finrank K (LinearMap.range (homologyMap hDE i q)) ≤
      Module.finrank K (LinearMap.range (homologyMap hDA i q)) := by
  let _ : Module.Finite K (D.V i q) := Module.Finite.iff_fg.mpr hD
  let _ : Module.Finite K (cycleSpace D i q) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_left)
      (Submodule.inclusion_injective inf_le_left)
  let _ : Module.Finite K (homologySpace D i q) := Module.Finite.quotient K _
  have hker := homologyMap_eq_zero_of_boundary_elimination hDE hDA i q hfill
  have hdim := Submodule.finrank_mono hker
  have h₁ := LinearMap.finrank_range_add_finrank_ker (homologyMap hDE i q)
  have h₂ := LinearMap.finrank_range_add_finrank_ker (homologyMap hDA i q)
  omega

/-- The dual homology map of finite approximations has rank bounded by the
ambient Betti number. This uses only finiteness of the ambient homology in
the selected degree. -/
theorem finrank_dual_homologyMap_le
    (hDE : ∀ i q, D.V i q ≤ E.V i q)
    (hDA : ∀ i q, D.V i q ≤ A.V i q)
    (i : ι) (q : ℕ) (hD : (D.V i q).FG) (hE : (E.V i q).FG)
    [Module.Finite K (homologySpace A i q)]
    (hfill : D.V i q ⊓ boundarySpace A i q ≤ boundarySpace E i q) :
    Module.finrank K (LinearMap.range (homologyMap hDE i q).dualMap) ≤
      Module.finrank K (homologySpace A i q) := by
  let _ : Module.Finite K (D.V i q) := Module.Finite.iff_fg.mpr hD
  let _ : Module.Finite K (E.V i q) := Module.Finite.iff_fg.mpr hE
  let _ : Module.Finite K (cycleSpace D i q) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_left)
      (Submodule.inclusion_injective inf_le_left)
  let _ : Module.Finite K (cycleSpace E i q) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_left)
      (Submodule.inclusion_injective inf_le_left)
  let _ : Module.Finite K (homologySpace D i q) := Module.Finite.quotient K _
  let _ : Module.Finite K (homologySpace E i q) := Module.Finite.quotient K _
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range]
  exact (finrank_homologyMap_le_ambient hDE hDA i q hD hfill).trans
    (Submodule.finrank_le _)

end TopComb.AlgebraicHelly.SubchainDiagram
