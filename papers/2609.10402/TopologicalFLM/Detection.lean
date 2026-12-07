module

public import TopologicalFLM.UniversalFactor

@[expose] public section
noncomputable section
open Finset
namespace TopologicalFLM.Postnikov

open Sampling TauCeti ContinuousMap Topology Topology.RelCWComplex
universe u
def Estimates (r d N : ℕ) := (d : ℝ) ≤ constant r * Real.log (N : ℝ)^2 ∧
  Real.exp (Real.sqrt ((d : ℝ)/constant r)) ≤ (N : ℝ)
theorem estimates {r d N} (hn : 2 ≤ N) (hd : d ≤ dimension r N) : Estimates r d N := by
  have hN : (1 : ℝ) < N := by exact_mod_cast hn
  have hc := constant_pos r
  have h : (d : ℝ) ≤ constant r*Real.log (N : ℝ)^2 :=
    (Nat.cast_le.mpr hd).trans (Nat.floor_le (by positivity))
  refine ⟨h,?_⟩
  rw [←Real.exp_log (show (0:ℝ)<N by linarith),Real.exp_le_exp]
  exact Real.sqrt_le_iff.mpr ⟨(Real.log_pos hN).le,(div_le_iff₀ hc).mpr (by rwa [mul_comm])⟩

variable {V : Type u} [Fintype V] (K : AbstractSimplicialComplex V)
variable {r d : ℕ} {T : Type*} [TopologicalSpace T]
/-- Corollary 23. It suffices to rule out finite CW factorizations below d. -/
theorem detection (hn : 2 ≤ Fintype.card V) (ht : Truncated.IsType T r) (f : C(K.Realization,T))
    (h : ∀ m < d, ∀ (Z : FiniteModel.{u} m) (a : C(K.Realization,Z.set)) (b : C(Z.set,T)), ¬(b.comp a).Homotopic f) :
    Estimates r d (Fintype.card V) := by
  obtain ⟨Z,j,_,hj⟩ := universal_factor K r hn
  obtain ⟨b,hb⟩ := hj T _ ht f
  exact estimates hn (not_lt.mp (fun he => h _ he Z j b hb))

variable [T2Space T] (C : Set T) [CWComplex C]
theorem to_skeleton {m} (Z : FiniteModel m) (hm : m < d) (g : C(Z.set,C)) :
    ∃ g' : C(Z.set,C), g'.Homotopic g ∧ ∀ x,(g' x).val ∈ skeletonLT C d := by
  obtain ⟨g',hg,hg'⟩ := exists_homotopicRel_forall_mapsTo_skeletonLT
    (C := Z.set) (fun n => {y : C | (y : T) ∈ skeletonLT C n})
    (fun n g hg => exists_homotopicRel_mapsTo_skeletonLT_succ n g hg) g (by simp [Set.MapsTo])
  have he := skeletonLT_eq_complex_of_isEmpty_cell Z.set d (fun n hn => Z.dim _ (hm.trans_le hn))
  refine ⟨g',hg'.homotopic.symm,fun x => hg d (x := x) ?_⟩
  change x.val ∈ (skeletonLT Z.set (d : ℕ∞) : Set _)
  rw [he]; exact x.property

theorem detection_skeleton (hn : 2 ≤ Fintype.card V) (ht : Truncated.IsType C r) (f : C(K.Realization,C))
    (h : ∀ g : C(K.Realization,C), (∀ x,(g x).val ∈ skeletonLT C d) → ¬g.Homotopic f) :
    Estimates r d (Fintype.card V) := by
  apply detection K hn ht f
  intro m hm Z a b hb
  obtain ⟨b',hh,hs⟩ := to_skeleton C Z hm b
  exact h (b'.comp a) (fun x => hs (a x)) ((hh.comp (Homotopic.refl a)).trans hb)
end TopologicalFLM.Postnikov
