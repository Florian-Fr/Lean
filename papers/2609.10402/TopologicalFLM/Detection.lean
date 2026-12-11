module

public import TopologicalFLM.UniversalFactor

@[expose] public section
noncomputable section
open Finset
namespace TopologicalFLM.Postnikov
open TopComb

open Sampling TauCeti ContinuousMap Topology Topology.RelCWComplex
universe u
def Estimates (r d N : ℕ) := (d : ℝ) ≤ constant r * Real.log (N : ℝ)^2 ∧
  Real.exp (Real.sqrt ((d : ℝ)/constant r)) ≤ (N : ℝ)
/-- With at least two vertices, the logarithmic bound implies the exponential one. -/
theorem estimates_of_le {r d N : ℕ} (hn : 2 ≤ N) (h : (d : ℝ) ≤ constant r*Real.log (N : ℝ)^2) :
    Estimates r d N := by
  have hN : (1 : ℝ) < N := by exact_mod_cast hn
  have hc := constant_pos r
  refine ⟨h,?_⟩
  rw [←Real.exp_log (show (0:ℝ)<N by linarith),Real.exp_le_exp]
  exact Real.sqrt_le_iff.mpr ⟨(Real.log_pos hN).le,(div_le_iff₀ hc).mpr (by rwa [mul_comm])⟩

theorem estimates {r d N} (hn : 2 ≤ N) (hd : d ≤ dimension r N) : Estimates r d N :=
  estimates_of_le hn ((Nat.cast_le.mpr hd).trans (Nat.floor_le (by have := constant_pos r; positivity)))

theorem Estimates.mono {r d e N : ℕ} (h : Estimates r d N) (he : e ≤ d) : Estimates r e N := by
  have hc := constant_pos r
  have he' : (e : ℝ) ≤ d := by exact_mod_cast he
  exact ⟨he'.trans h.1,(Real.exp_le_exp.mpr (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right he' hc.le))).trans h.2⟩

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

/-- Following Avvakumov, Balitskiy, Hubard and Karasev, a map to a CW complex is
topologically d-essential if it cannot be deformed into the (d-1)-skeleton. -/
def Essential (f : C(K.Realization,C)) (d : ℕ) : Prop :=
  ∀ g : C(K.Realization,C), (∀ x,(g x).val ∈ skeletonLT C d) → ¬g.Homotopic f

/-- The essentiality bound after (28): if a map from |K| to an aspherical CW complex,
for instance the classifying map to Bπ₁(K), is topologically d-essential, then
N ≥ exp(√(d/C₁)). -/
theorem essential_vertices (hn : 2 ≤ Fintype.card V) (ht : Truncated.IsType C 1)
    (f : C(K.Realization,C)) (h : Essential K C f d) : Estimates 1 d (Fintype.card V) :=
  detection_skeleton K C hn ht f h
end TopologicalFLM.Postnikov
