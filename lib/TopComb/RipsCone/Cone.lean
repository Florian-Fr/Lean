module

public import TopComb.RipsOperations.Transition

/-! # Nullhomotopic transitions by moving vertices towards a pole -/

@[expose] public section

noncomputable section

open CategoryTheory AbstractSimplicialComplex Metric TauCeti Real
open TopComb.OperationStability TopComb.Persistence
open scoped Classical RealInnerProductSpace

namespace TopComb.RipsOperations

variable {X : Type} [MetricSpace X] {s t : ℝ} {n : ℕ}

/-- A pole reachable by short steps, with diameter bounded by π. -/
def Pole (o : X) : Prop :=
  ∀ (x : X) (d : ℝ), 0 ≤ d → ∃ y, dist x y ≤ d ∧ dist y o ≤ max 0 (π - d)

theorem Pole.cone {o : X} (hp : Pole o) (hs : 0 < s) (hst : s ≤ t)
    (hc : s < 3*t - 2*π) :
    ∃ x : VR X t, (inc X hst).Homotopic (ContinuousMap.const _ x) := by
  let d := max 0 ((2 * π - t - s) / 4)
  have hd : 0 ≤ d := le_max_left _ _
  have hd₁ : π - d < t := by
    have := le_max_right (0 : ℝ) ((2 * π - t - s) / 4)
    unfold d
    linarith
  have hd₂ : d + d + s ≤ t := by
    unfold d
    rcases le_total 0 ((2 * π - t - s) / 4) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  choose f hf ho using fun x => hp x d hd
  have hm : ∀ σ ∈ strictRips X s, σ.image f ∈ strictRips X t := by
    intro σ hσ
    refine ⟨hσ.1.image _, ?_⟩
    intro i hi j hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
    have hh := dist_triangle (f x) x (f y)
    rw [dist_comm (f x) x] at hh
    linarith [hσ.2 x hx y hy, dist_triangle x y (f y), hf x, hf y]
  let F := onVerticesMap f hm
  have lift (z : VR X s) (j : Vert X t) (hj : j ∈ (F.realizationMap z).val.support) :
      ∃ i ∈ z.val.support, f i.val = j.val := by
    have hz : 0 ≤ z.val := fun i => Realization.nonneg (K X s) z i
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      Finsupp.support_mapDomain_of_nonneg hz] at hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact ⟨i, hi, rfl⟩
  let v : Vert X t := ⟨o, ⟨Finset.singleton_nonempty _, by simp [hs.trans_le hst]⟩⟩
  refine ⟨vertex (K X t) v, (segment _ F.realizationMap ?_).trans (segment _ _ ?_)⟩
  · intro z i hi j hj
    obtain ⟨a, ha, ea⟩ := mem_inc hst z hi
    obtain ⟨b, hb, eb⟩ := lift z j hj
    rw [← ea, ← eb]
    linarith [dist_triangle a.val b.val (f b.val), hf b.val, support_close z ha hb]
  intro z i hi j hj
  obtain ⟨a, _, he⟩ := lift z i hi
  have hj' : j = v := by
    change j ∈ (vertex (K X t) v).val.support at hj
    simpa [vertex_val] using hj
  rw [hj', ← he]
  exact (ho _).trans_lt (max_lt (hs.trans_le hst) hd₁)

end TopComb.RipsOperations
