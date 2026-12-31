import RandomThresholds.TopologyFanSubdivision

/-! Exact quantitative mark overhead of the genuine selective fan
subdivision. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
variable {V E F : Type} (X : TriComplex V E F)
variable (Q : Set E) (R : Set F)
variable [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
open Classical

noncomputable local instance : Fintype (MidEdge Q) := Fintype.ofFinite _
noncomputable local instance : Fintype (OldEdge Q) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.AffectedFace Q R) :=
  Fintype.ofInjective (fun f : X.AffectedFace Q R => f.1) Subtype.val_injective
noncomputable local instance : Fintype (X.UnaffectedFace Q R) :=
  Fintype.ofInjective (fun f : X.UnaffectedFace Q R => f.1) Subtype.val_injective
noncomputable local instance (f : X.AffectedFace Q R) : Fintype (X.FanRole Q R f) :=
  Fintype.ofFinite _
noncomputable local instance : Fintype (X.FanVertex Q R) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.FanEdge Q R) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.FanFace Q R) := Fintype.ofFinite _

/-- Exact number of vertices: one new midpoint per selected edge and
one private center per affected original face. -/
theorem fan_vertex_count :
    Nat.card (X.FanVertex Q R) = Nat.card V + Nat.card Q + Nat.card (X.AffectedFace Q R) := by
  change Nat.card (V ⊕ (MidEdge Q ⊕ X.AffectedFace Q R)) = _
  simp only [Nat.card_sum,Nat.add_assoc]

/-- Every affected face charges either to an explicit repair face or
to an actual selected-edge incidence. Since every surface edge has
degree at most two, the private centers number at most r+2s. -/
theorem fan_affected_count (hdeg : ∀ e : E, X.degree e ≤ 2) :
    Nat.card (X.AffectedFace Q R) ≤ Nat.card R + 2*Nat.card Q := by
  classical
  let Y (e : MidEdge Q) := {f : F // X.incident e.1 f}
  let a (f : X.AffectedFace Q R) : R ⊕ (Σ e : MidEdge Q, Y e) :=
    if hf : f.1 ∈ R then .inl ⟨f.1,hf⟩ else by
      have H : ∃ i, (X.boundary f.1 i).1 ∈ Q := f.2.resolve_left hf
      let i := Classical.choose H
      exact .inr ⟨⟨(X.boundary f.1 i).1,Classical.choose_spec H⟩,⟨f.1,i,rfl⟩⟩
  let forget (u : R ⊕ (Σ e : MidEdge Q, Y e)) : F :=
    match u with
    | .inl f => f.1
    | .inr ⟨_,f⟩ => f.1
  have ha : Function.Injective a := by
    intro f g H
    have hh (f : X.AffectedFace Q R) : forget (a f) = f.1 := by
      dsimp only [a]
      split <;> rfl
    exact Subtype.ext ((hh f).symm.trans ((congrArg forget H).trans (hh g)))
  have hcard := Nat.card_le_card_of_injective a ha
  rw [Nat.card_sum] at hcard
  let : ∀ e : MidEdge Q, Fintype (Y e) := fun _ => Fintype.ofFinite _
  let : Fintype (Σ e : MidEdge Q, Y e) := Fintype.ofFinite _
  have hσ : Nat.card (Σ e : MidEdge Q,Y e) ≤ 2*Nat.card Q := by
    rw [Nat.card_eq_fintype_card]
    have H : Fintype.card (Σ e : MidEdge Q,Y e) = ∑ e : MidEdge Q, Fintype.card (Y e) := by
      convert Fintype.card_sigma (α := Y) using 1
      simp only [← Nat.card_eq_fintype_card]
    rw [H,Nat.card_eq_fintype_card]
    have h (e : MidEdge Q) : Fintype.card (Y e) ≤ 2 := by
      have hh : Fintype.card (Y e) = X.degree e.1 := by
        unfold degree
        exact Fintype.card_of_subtype _ (fun f => by simp)
      exact hh.trans_le (hdeg e.1)
    simpa [Nat.mul_comm] using (Finset.sum_le_sum (s:=Finset.univ) (fun e _ => h e))
  omega

/-- Each actual affected triangular face has at most six polygon
boundary roles, so it creates at most six marked fan triangles. -/
theorem fan_role_card_le_six (f : X.AffectedFace Q R) :
    Nat.card (X.FanRole Q R f) ≤ 6 := by
  classical
  change Nat.card (Fin 3 ⊕ {i : Fin 3 // (X.boundary f.1 i).1 ∈ Q}) ≤ 6
  rw [Nat.card_sum]
  have H := Nat.card_le_card_of_injective (fun a : {i : Fin 3 // (X.boundary f.1 i).1 ∈ Q} => a.1) Subtype.val_injective
  simp only [Nat.card_eq_fintype_card,Fintype.card_fin] at H ⊢
  omega

theorem fan_new_face_marks_count :
    Nat.card (Σ f : X.AffectedFace Q R, X.FanRole Q R f) ≤ 6*Nat.card (X.AffectedFace Q R) := by
  classical
  let : Fintype (Σ f : X.AffectedFace Q R,X.FanRole Q R f) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  have H : Fintype.card (Σ f : X.AffectedFace Q R,X.FanRole Q R f) =
      ∑ f : X.AffectedFace Q R,Fintype.card (X.FanRole Q R f) := by
    convert Fintype.card_sigma (α := fun f : X.AffectedFace Q R => X.FanRole Q R f) using 1
    simp only [← Nat.card_eq_fintype_card]
  rw [H,Nat.card_eq_fintype_card]
  have h (f : X.AffectedFace Q R) : Fintype.card (X.FanRole Q R f) ≤ 6 := by
    simpa only [Nat.card_eq_fintype_card] using X.fan_role_card_le_six Q R f
  simpa [Nat.mul_comm] using (Finset.sum_le_sum (s:=Finset.univ) (fun f _ => h f))

/-- The quantitative overhead required by the counting proof:
three new vertices and twelve new affected faces per selected edge,
plus one vertex and six faces per explicitly repaired face. -/
theorem fan_small_mark_overhead (hdeg : ∀ e : E, X.degree e ≤ 2) :
    Nat.card (X.FanVertex Q R) ≤ Nat.card V + Nat.card R + 3*Nat.card Q ∧
    Nat.card (Σ f : X.AffectedFace Q R,X.FanRole Q R f) ≤ 6*Nat.card R+12*Nat.card Q := by
  have h := X.fan_affected_count Q R hdeg
  have hv := X.fan_vertex_count Q R
  have hf := X.fan_new_face_marks_count Q R
  omega

/-- The genuine fan construction preserves the Euler characteristic
exactly, independently of how many additional repair faces we chose. -/
theorem fan_chi_preserved :
    (Nat.card (X.FanVertex Q R) : ℤ) - Nat.card (X.FanEdge Q R) + Nat.card (X.FanFace Q R) =
      (Nat.card V : ℤ) - Nat.card E + Nat.card F := by
  classical
  have hE : Nat.card (OldEdge Q) + Nat.card Q = Nat.card E := by
    have H := Fintype.card_subtype_compl (fun e : E => e ∈ Q)
    have hle : Fintype.card (MidEdge Q) ≤ Fintype.card E :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    simp only [← Nat.card_eq_fintype_card] at H hle
    change Nat.card (OldEdge Q) = Nat.card E - Nat.card Q at H
    change Nat.card Q ≤ Nat.card E at hle
    omega
  have hF : Nat.card (X.UnaffectedFace Q R) + Nat.card (X.AffectedFace Q R) = Nat.card F := by
    have H := Fintype.card_subtype_compl (fun f : F => f ∈ R ∨ ∃ i, (X.boundary f i).1 ∈ Q)
    have hle : Fintype.card (X.AffectedFace Q R) ≤ Fintype.card F :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    simp only [← Nat.card_eq_fintype_card] at H hle
    change Nat.card (X.UnaffectedFace Q R) = Nat.card F - Nat.card (X.AffectedFace Q R) at H
    omega
  have hb : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
  change (Nat.card (X.FanVertex Q R) : ℤ) -
    Nat.card (OldEdge Q ⊕ ((MidEdge Q × Bool) ⊕ (Σ f : X.AffectedFace Q R,X.FanRole Q R f))) +
    Nat.card (X.UnaffectedFace Q R ⊕ (Σ f : X.AffectedFace Q R,X.FanRole Q R f)) = _
  rw [X.fan_vertex_count Q R]
  simp only [Nat.card_sum,Nat.card_prod,hb]
  push_cast
  change (Nat.card V : ℤ) + Nat.card Q + Nat.card (X.AffectedFace Q R) -
    (Nat.card (OldEdge Q) + (Nat.card Q * 2 + Nat.card (Σ f : X.AffectedFace Q R,X.FanRole Q R f))) +
    (Nat.card (X.UnaffectedFace Q R) + Nat.card (Σ f : X.AffectedFace Q R,X.FanRole Q R f)) = _
  omega

end TriComplex
end RandomThresholds
