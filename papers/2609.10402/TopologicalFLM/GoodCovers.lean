module

public import TopologicalFLM.ProjectiveUpper

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

/-- Every nonempty intersection of a nonempty finite subfamily is contractible. -/
def GoodCover {V X : Type*} [TopologicalSpace X] (U : V → Set X) :=
  (∀ i, IsOpen (U i)) ∧ (∀ x, ∃ i, x ∈ U i) ∧
    ∀ T : Finset V, T.Nonempty → (⋂ i ∈ T, U i).Nonempty → ContractibleSpace (⋂ i ∈ T, U i)

theorem good_cover_from_triangulation {V X : Type*} [Finite V] [TopologicalSpace X]
    (K : AbstractSimplicialComplex V) (e : K.Realization ≃ₜ X) : ∃ U : V → Set X, GoodCover U := by
  let U i := e.symm ⁻¹' Stars.star K i
  refine ⟨U,fun i => (Stars.open_star _ i).preimage e.symm.continuous,fun x => Stars.covered _ (e.symm x),?_⟩
  intro T hn hx
  have eq (x : X) : x ∈ ⋂ i ∈ T, U i ↔ e.symm x ∈ Stars.common K T := by simp [U,Stars.common,Stars.star]
  have : ContractibleSpace (Stars.common K T) := Stars.contraction K T hn ⟨_,(eq _).mp hx.choose_spec⟩
  exact (e.symm.subtype eq).contractibleSpace

/-- Remark 6, upper bound. -/
theorem projective_good_cover_upper (d : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (U : V → Set (Examples.RP d)), GoodCover U ∧
      (Nat.card V : ℝ) ≤ (2 : ℝ) ^ (10 * Real.sqrt ((d : ℝ) + 1)) := by
  obtain ⟨V,inst,K,⟨e⟩,hb⟩ := projective_triangulation_upper d
  let _ := inst
  obtain ⟨U,hu⟩ := good_cover_from_triangulation K e
  exact ⟨V,inst,U,hu,hb⟩

/-- Remark 6, lower bound. Empty members are permitted. -/
theorem projective_good_cover_lower {V : Type*} [Fintype V] (d : ℕ) (U : V → Set (Examples.RP d))
    (h : GoodCover U) : Real.exp (Real.sqrt (d : ℝ) / 2) / 2 ≤ (Nat.card V : ℝ) := by
  classical
  let W := {i // (U i).Nonempty}
  have hg := projective_cover d (fun i : W => U i.val) (fun i => h.1 _) (fun x => by
    obtain ⟨i,hi⟩ := h.2.1 x; exact ⟨⟨i,x,hi⟩,hi⟩) (fun i => by
    have he : (⋂ j ∈ ({i.val} : Finset V), U j) = U i.val := by simp
    have hh := h.2.2 {i.val} (by simp)
    rw [he] at hh
    exact hh i.property) (fun i j => by
    rcases eq_empty_or_nonempty (U i.val ∩ U j.val) with eq|ne
    · rw [eq]; exact isPreconnected_empty
    have he : (⋂ a ∈ ({i.val,j.val} : Finset V), U a) = U i.val ∩ U j.val := by simp
    have hh := h.2.2 {i.val,j.val} (by simp)
    rw [he] at hh
    have := hh ne
    exact isPreconnected_iff_preconnectedSpace.mpr inferInstance)
  rw [Nat.card_eq_fintype_card]
  exact hg.trans (Nat.cast_le.mpr (Fintype.card_subtype_le _))

end TopologicalFLM
