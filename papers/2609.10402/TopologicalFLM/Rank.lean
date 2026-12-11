module

public import TopologicalFLM.CoverBound

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

namespace Flag
open TopComb.FlagComplex
variable {V : Type*} (G : Data V)
def Cross (C : Finset V) := ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.R x y ∧ G.R x (G.s y)
variable [Fintype V]

/-- A largest set of representatives of pairs spanning a crosspolytope. -/
theorem exists_max_cross [Nonempty V] : ∃ C, Cross G C ∧ 0 < C.card ∧ RankLE G C.card := by
  classical
  let A := Finset.univ.filter (Cross G)
  let v := Classical.arbitrary V
  have mem (D : Finset V) : D ∈ A ↔ Cross G D := by simp [A]
  have hv : {v} ∈ A := (mem _).mpr (by simp [Cross])
  obtain ⟨C,hC,h⟩ := Finset.exists_max_image A Finset.card ⟨_,hv⟩
  exact ⟨C,(mem _).mp hC,by simpa using h _ hv,fun D hD => h D ((mem _).mpr hD)⟩

def rank [Nonempty V] := (exists_max_cross G).choose.card
theorem rank_spec [Nonempty V] : 0 < rank G ∧ RankLE G (rank G) := (exists_max_cross G).choose_spec.2

theorem flag_index [Nontrivial V] :
    index (flip G) ≤ ↑(4 * (rank G : ℝ) * Real.log (Fintype.card V)^2 : ℝ) :=
  realization_bound G (rank_spec G).1 (rank_spec G).2

end Flag
namespace Signed
open TopComb.Signed
variable {I : Type*}

theorem same {a b : Label I} (he : base a = base b) : b = a ∨ b = flip I a := by
  rcases a with a|a <;> rcases b with b|b <;> change a = b at he <;> subst b <;> simp

theorem injOn {G : FlagComplex.Data (Label I)} (hs : G.s = flip I) {C : Finset (Label I)}
    (h : Flag.Cross G C) : Set.InjOn base (↑C : Set (Label I)) := by
  intro a ha b hb he
  by_contra hn
  have hr := (h a ha b hb hn).1
  rcases same he with hh|hh
  · exact hn hh.symm
  · rw [hh, ← hs] at hr
    exact G.noPair _ hr

variable [Fintype I] [Nonempty I]
theorem witness (G : FlagComplex.Data (Label I)) (hs : G.s = flip I) (R : I → I → Prop)
    (hR : ∀ a b, base a ≠ base b → G.R a b → G.R a (G.s b) → R (base a) (base b)) :
    ∃ C : Finset I, 0 < C.card ∧ FlagComplex.RankLE G C.card ∧ (∀ i ∈ C, ∀ j ∈ C, i ≠ j → R i j) := by
  classical
  obtain ⟨D,hD,hpos,hr⟩ := Flag.exists_max_cross G
  have he : (D.image base).card = D.card := Finset.card_image_iff.mpr (injOn hs hD)
  refine ⟨D.image base, he.symm ▸ hpos,he.symm ▸ hr,?_⟩
  intro i hi j hj hn
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hj
  obtain ⟨h,h'⟩ := hD _ ha _ hb (fun he => hn (congrArg base he))
  exact hR a b hn h h'
end Signed

end TopologicalFLM
