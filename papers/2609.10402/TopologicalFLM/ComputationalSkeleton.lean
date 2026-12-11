module

public import TopologicalFLM.GeneratedClasses
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
open Finset
namespace TopologicalFLM.Postnikov
open TopComb TopComb.Postnikov

open CategoryTheory TauCeti Topology Topology.RelCWComplex
open scoped Classical
variable (V : Type) [Fintype V]
def sparse (n : ℕ) := (univ : Finset (Finset V)).filter (fun s => s.card ≤ n)
theorem sparse_bound (n : ℕ) : (sparse V n).card ≤ (Fintype.card V+1)^n := by
  induction n with
  | zero =>
    have h : sparse V 0 = {∅} := by ext; simp [sparse]
    simp [h]
  | succ n ih =>
    let T := sparse V n
    let W := T ∪ (univ : Finset V).biUnion (fun v => T.image (insert v))
    have sub : sparse V (n+1) ⊆ W := by
      intro s hs
      have he : s.card ≤ n+1 := (mem_filter.mp hs).2
      rcases s.eq_empty_or_nonempty with rfl|⟨v,hv⟩
      · exact mem_union_left _ (by simp [T,sparse])
      apply mem_union_right;apply mem_biUnion.mpr
      refine ⟨v,mem_univ _,mem_image.mpr ⟨s.erase v,?_,insert_erase hv⟩⟩
      exact mem_filter.mpr ⟨mem_univ _,by rw [card_erase_of_mem hv];omega⟩
    calc
      _ ≤ W.card := card_le_card sub
      _ ≤ T.card+∑ v : V,(T.image (insert v)).card := (card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _)
      _ ≤ T.card+∑ _v : V,T.card := Nat.add_le_add_left (sum_le_sum (fun _ _ => card_image_le)) _
      _ = T.card*(Fintype.card V+1) := by simp;ring
      _ ≤ _ := by rw [pow_succ];exact Nat.mul_le_mul_right _ ih

theorem size_quasipoly (L D : ℕ) (hL : 2 ≤ L) (hV : Fintype.card V ≤ L) (c : ℝ) (hc : (D:ℝ) ≤ c*Real.log (L:ℝ)^2) :
    ((sparse V (D+2)).card : ℝ) ≤ Real.exp ((2*c+16)*Real.log (L:ℝ)^3) := by
  have h : (2 : ℝ) ≤ L := by exact_mod_cast hL
  let t := Real.log (L:ℝ)
  have ht : 1/2 ≤ t := by
    have h₂ := Real.log_le_log (by norm_num : (0:ℝ)<2) h
    linarith [Real.log_two_gt_d9]
  have hsize : (Fintype.card V : ℝ)+1 ≤ (L:ℝ)^2 := by
    have he : (Fintype.card V : ℝ) ≤ L := by exact_mod_cast hV
    nlinarith
  have hd : (D:ℝ)+2 ≤ (c+8)*t^2 := by nlinarith
  calc
    _ ≤ ((Fintype.card V:ℝ)+1)^(D+2) := by exact_mod_cast sparse_bound V (D+2)
    _ ≤ ((L:ℝ)^2)^(D+2) := by gcongr
    _ = Real.exp (((D:ℝ)+2)*(2*t)) := by
      rw [show (D:ℝ)+2=(↑(D+2):ℝ) by push_cast;rfl,Real.exp_nat_mul,show (2:ℝ)*t=t+t by ring,
        Real.exp_add,show Real.exp t = (L:ℝ) from Real.exp_log (by linarith),pow_two]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hd (show 0 ≤ t by linarith)])

variable {V} (K : AbstractSimplicialComplex V)
def smallFaces (D : ℕ) := (sparse V (D+2)).filter (fun s => s ∈ K)
theorem enumerated_faces (L : ℕ) (hL : 2 ≤ L) (hN : 2 ≤ Fintype.card V) (hV : Fintype.card V ≤ L) (r) :
    ((smallFaces K (dimension r (Fintype.card V))).card : ℝ) ≤ Real.exp ((2*constant r+16)*Real.log (L:ℝ)^3) := by
  have h := constant_pos r
  have hN' : (1:ℝ) < Fintype.card V := by exact_mod_cast hN
  refine le_trans (Nat.cast_le.mpr (card_filter_le _ _)) (size_quasipoly V L _ hL hV _ ?_)
  refine (Nat.floor_le (by positivity)).trans ?_
  gcongr

variable {X : Type} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C]
/-- The (D+1)-skeleton determines the cohomology through degree D.
The pullback is compatible with cups by natural_cup. -/
theorem skeleton_cohomology {R : Type} [CommRing R] (M : ModuleCat.{0} R) {q D : ℕ} (hq : q ≤ D) :
    IsIso (pull (Truncated.inc C (D+1)) M q) := by
  have hc : (Truncated.inc C (D+1)).IsNConnected (D+1) :=
    isNConnected_inclusion_skeletonLT rfl (skeletonLT C _).subset_complex
  exact hc.isIso_singularCohomologyMap R R M (by omega)
end TopologicalFLM.Postnikov
