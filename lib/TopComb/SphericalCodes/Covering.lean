module

public import TopComb.SphericalCodes.NearOrthogonal
public import TauCeti.Analysis.Normed.Module.CoveringNumber
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import TopComb.Index.Antipodal
public import TopComb.Index.DoubleCover
public import TopComb.Rips.Angular

@[expose] public section

/-!
# Coverings of the sphere

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/RipsPolynomial.lean` (general part).
-/

noncomputable section
open Finset
namespace TopComb.Rips

open Examples Metric InnerProductGeometry
open scoped NNReal
variable {d : ℕ} {r : ℝ}
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin (d+1))
theorem chord (x y : S d) : θ x y ≤ 2 * dist x.val y.val := by
  let t := θ x y
  have ht : 0 ≤ t := angle_nonneg _ _
  have ht' : t ≤ Real.pi := angle_le_pi _ _
  have hs := Real.mul_le_sin (x := t/2) (by linarith) (by linarith)
  have hb : t/4 ≤ Real.sin (t/2) := by
    calc
      _ ≤ t/Real.pi := by gcongr; exact Real.pi_le_four
      _ ≤ _ := by convert hs using 1; ring
  have hh := (pow_le_pow_left₀ (by positivity) hb 2).trans_eq (Real.sin_sq_eq_half_sub _)
  rw [show 2*(t/2) = t by ring,cosθ] at hh
  have he := norm_sub_sq_real x.val y.val
  rw [unit,unit,← dist_eq_norm] at he
  nlinarith [dist_nonneg (x := x.val) (y := y.val)]

theorem covering_pos {ε : ℝ} (he : 0 < ε) : 0 < covering d ε := by
  obtain ⟨T,hT,hcard⟩ := covering_attained d he
  obtain ⟨x⟩ := sphere_nonempty d
  obtain ⟨j,hj,_⟩ := hT (projection d x)
  rw [← hcard]; exact card_pos.mpr ⟨j,hj⟩

theorem covering_volumetric {ε : ℝ} (he : 0 < ε) : (covering d ε : ℝ) ≤ (1+8/ε)^(d+1) := by
  classical
  let η : ℝ≥0 := ⟨ε/4,by positivity⟩
  have hη : η ≠ 0 := by apply ne_of_gt; exact (show 0 < ε/4 by positivity)
  obtain ⟨N,hN,hC,hcard⟩ := TauCeti.exists_finset_isCover_sphere (E := E d) hη
  let g (x : ↥N) := projection d ⟨x.val,hN x.property⟩
  let T := N.attach.image g
  have hc : Covers ε T := by
    intro z
    let x := rep z
    obtain ⟨y,hy,hd⟩ := hC x.property
    have hdist : dist x.val y ≤ ε/4 := by
      change edist x.val y ≤ ↑η at hd
      exact_mod_cast hd
    refine ⟨g ⟨y,hy⟩,mem_image.mpr ⟨⟨y,hy⟩,mem_attach _ _,rfl⟩,?_⟩
    let v : S d := ⟨y,hN hy⟩
    change pdist z (projection d v) < ε
    rw [← rep_proj z,pdist_proj]
    have hh := chord x v
    exact (min_le_left _ _).trans_lt (by change θ x v < ε; change dist x.val v.val ≤ ε/4 at hdist; linarith)
  have h : covering d ε ≤ T.card := Nat.sInf_le ⟨T,hc,rfl⟩
  have hh : T.card ≤ N.card := card_image_le.trans_eq (card_attach)
  refine (Nat.cast_le.mpr (h.trans hh)).trans ?_
  rw [finrank_euclideanSpace_fin] at hcard
  change (N.card : ℝ) ≤ (1+2/(ε/4))^(d+1) at hcard
  convert hcard using 1; ring

end TopComb.Rips
