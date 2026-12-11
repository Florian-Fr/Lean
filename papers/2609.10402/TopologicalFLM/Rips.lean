module

public import TopComb.Rips.Angular
public import TopologicalFLM.FlagComplex
public import TopComb.Rips.Basic

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

namespace Rips
open TopComb.Rips
open Examples
variable {d : ℕ} {V : Type*}

variable (M : Model d V) {r : ℝ}

theorem finite_bound [Fintype V] [Nontrivial V] (hr : r < Real.pi) (h : 0 ≤ r) :
    index (action M hr h) ≤ ↑(4*(packing d (Real.pi-r) : ℝ)*Real.log (Fintype.card V)^2 : ℝ) :=
  Flag.map_bound (refl M hr h) (refl M hr h) id (fun _ _ h => h) (fun _ => rfl)
    (packing_pos d (sub_pos.mpr hr)) (rank_le M hr)

/-- Corollary 37 (48). The card of the sample is the number of signed vertices. -/
theorem antipodal_sample (T : Finset (S d)) (hT : ∀ x ∈ T, -x ∈ T) (hn : T.Nonempty)
    (hr : r < Real.pi) (h : 0 ≤ r) :
    index (action (sample T hT) hr h) ≤ ↑(4*(packing d (Real.pi-r) : ℝ)*Real.log T.card^2 : ℝ) := by
  obtain ⟨x,hx⟩ := hn
  have : Nontrivial ↥T := ⟨⟨-x,hT _ hx⟩,⟨x,hx⟩,fun e =>
    (projectiveDoubleCover d).free x (congrArg Subtype.val e)⟩
  simpa using finite_bound (sample T hT) hr h

/-- Corollary 37 (49), including the infinite vertex set. -/
theorem whole_sphere (d : ℕ) {r ε : ℝ} (hr : r < Real.pi) (h : 0 ≤ r)
    (he : 0 < ε) (hε : 2*ε < Real.pi-r) :
    index (action (whole d) hr h) ≤
      ↑(4*(packing d (Real.pi-r-2*ε) : ℝ)*Real.log (2*(covering d ε : ℝ))^2 : ℝ) := by
  obtain ⟨T,hT,hcard⟩ := covering_attained d he
  obtain ⟨x⟩ := sphere_nonempty d
  obtain ⟨j,hj,_⟩ := hT (projection d x)
  have : Nonempty ↥T := ⟨⟨j,hj⟩⟩
  obtain ⟨f,hf,ho⟩ := net T hT (by linarith)
  have hr' : r+2*ε < Real.pi := by linarith
  have h' : 0 ≤ r+2*ε := by positivity
  let y := fun x => (lifted T).v (f x)
  have edge (a b) (hh : (graph (whole d) hr).R a b) : (graph (lifted T) hr').R (f a) (f b) := by
    change θ a b ≤ r at hh
    change θ (y a) (y b) ≤ r+2*ε
    have ha : θ a (y a) < ε := hf a
    have hb : θ b (y b) < ε := hf b
    rw [comm] at ha
    linarith [triangle (y a) a (y b),triangle a b (y b)]
  have H := Flag.map_bound (refl (whole d) hr h) (refl (lifted T) hr' h') f edge ho
    (packing_pos d (sub_pos.mpr hr')) (rank_le (lifted T) hr')
  rw [show Real.pi-(r+2*ε) = Real.pi-r-2*ε by ring] at H
  simpa [action,Fintype.card_sum,← hcard,two_mul] using H
end Rips

end TopologicalFLM
