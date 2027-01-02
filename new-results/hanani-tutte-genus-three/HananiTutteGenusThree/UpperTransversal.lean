import HananiTutteGenusThree.UpperDrawing

/-!
# Transversal crossings and proper drawings

Two subsets `A`, `B` of a space cross transversally at a point `x` if some open neighbourhood of
`x` is homeomorphic to the open unit square (the unit ball of `ℝ × ℝ` in the max norm) by a
homeomorphism sending `x` to the origin, the trace of `A` onto the horizontal axis and the trace
of `B` onto the vertical axis.

A drawing of `K` is *proper* if any two distinct edges meet in finitely many points, each of
which is either the point of a common end, or a transversal crossing of the two edges through
which no third edge passes. This is the notion of drawing of the manuscript.
-/

namespace HananiTutteGenusThree.Upper

open HananiTutteGenusThree.Grid Set

/-- `A` and `B` cross transversally at `x`. -/
def TransversalAt {X : Type} [TopologicalSpace X] (A B : Set X) (x : X) : Prop :=
  ∃ (U : Set X) (_ : IsOpen U) (hx : x ∈ U) (φ : U ≃ₜ Metric.ball (0 : ℝ × ℝ) 1),
    ((φ ⟨x,hx⟩ : ℝ × ℝ) = 0) ∧ (∀ u : U, (u : X) ∈ A ↔ (φ u : ℝ × ℝ).2 = 0) ∧
      (∀ u : U, (u : X) ∈ B ↔ (φ u : ℝ × ℝ).1 = 0)

theorem TransversalAt.map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : Set X} {x : X} (h : TransversalAt A B x) (ψ : X ≃ₜ Y) :
    TransversalAt (ψ '' A) (ψ '' B) (ψ x) := by
  obtain ⟨U,hU,hx,φ,h0,hA,hB⟩ := h
  let e : U ≃ₜ ψ '' U := ψ.image U
  have hx' : ψ x ∈ ψ '' U := ⟨x,hx,rfl⟩
  have he : e.symm ⟨ψ x,hx'⟩ = ⟨x,hx⟩ := by
    rw [Homeomorph.symm_apply_eq]; rfl
  have hval : ∀ u : ψ '' U, (u : Y) = ψ (e.symm u : X) := by
    intro u
    have := congrArg Subtype.val (e.apply_symm_apply u)
    exact this.symm
  refine ⟨ψ '' U,ψ.isOpenMap U hU,hx',e.symm.trans φ,?_,?_,?_⟩
  · simp only [Homeomorph.trans_apply,he]; exact h0
  · intro u
    rw [Homeomorph.trans_apply,← hA,hval u,ψ.injective.mem_set_image]
  · intro u
    rw [Homeomorph.trans_apply,← hB,hval u,ψ.injective.mem_set_image]

namespace KDrawing

variable {X : Type} [TopologicalSpace X] (Dr : KDrawing X)

/-- Any two distinct edges meet in finitely many points, each the point of a common end or a
transversal crossing of exactly these two edges. -/
def IsProper : Prop :=
  ∀ e f, e≠f → (range (Dr.arc e) ∩ range (Dr.arc f)).Finite ∧
    ∀ x ∈ range (Dr.arc e) ∩ range (Dr.arc f),
      (∃ v, (v=(ends e).1 ∨ v=(ends e).2) ∧ (v=(ends f).1 ∨ v=(ends f).2) ∧ x = Dr.site v) ∨
      (TransversalAt (range (Dr.arc e)) (range (Dr.arc f)) x ∧
        ∀ g, x ∈ range (Dr.arc g) → g = e ∨ g = f)

theorem map_isProper {Y : Type} [TopologicalSpace Y] (ψ : X ≃ₜ Y) (h : Dr.IsProper) :
    (Dr.map ψ).IsProper := by
  intro e f hef
  obtain ⟨hfin,hpts⟩ := h e f hef
  rw [map_inter]
  refine ⟨hfin.image _,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  rcases hpts x hx with ⟨v,h1,h2,rfl⟩|⟨ht,hg⟩
  · exact .inl ⟨v,h1,h2,rfl⟩
  · refine .inr ⟨?_,?_⟩
    · rw [map_range,map_range]; exact ht.map ψ
    · intro g hxg
      rw [map_range,ψ.injective.mem_set_image] at hxg
      exact hg g hxg

end KDrawing

end HananiTutteGenusThree.Upper
