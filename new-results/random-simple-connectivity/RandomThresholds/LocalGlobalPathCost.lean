import RandomThresholds.LocalGlobalWeakCircleLoop

/-! Quantitative path homotopy calculus, retaining the exact number
of elementary moves under concatenation, reversal and cancellation.
These are moves in the actual simplicial edge-path model. -/
namespace RandomThresholds.LocalGlobal
open TopComb AbstractSimplicialComplex
noncomputable section

variable {ι : Type*} {K : AbstractSimplicialComplex ι}

namespace EdgePathSteps

theorem trans {a b : ι} {p q t : K.EdgePath a b} {n m : ℕ}
    (h₁ : EdgePathSteps n p q) (h₂ : EdgePathSteps m q t) :
    EdgePathSteps (n+m) p t := by
  induction h₂ with
  | zero => simpa using h₁
  | @succ m q r t hs ht ih => simpa only [Nat.add_assoc] using EdgePathSteps.succ (ih h₁) ht

theorem single {a b : ι} {p q : K.EdgePath a b} (h : K.EdgePathStep p q) :
    EdgePathSteps 1 p q := .succ (.zero _) h

theorem symm {a b : ι} {p q : K.EdgePath a b} {n : ℕ} (h : EdgePathSteps n p q) :
    EdgePathSteps n q p := by
  induction h with
  | zero => exact .zero _
  | succ _ hstep ih => simpa [Nat.add_comm] using (single hstep.symm).trans ih

theorem step_append_left {a b c : ι} (p : K.EdgePath a b) {q r : K.EdgePath b c}
    (h : K.EdgePathStep q r) : K.EdgePathStep (p.append q) (p.append r) := by
  cases h with
  | loop_del q h t => simpa only [EdgePath.append_assoc] using EdgePathStep.loop_del (p.append q) h t
  | loop_ins q h t => simpa only [EdgePath.append_assoc] using EdgePathStep.loop_ins (p.append q) h t
  | triangle_contract q h₁ h₂ h₃ ht t =>
    simpa only [EdgePath.append_assoc] using EdgePathStep.triangle_contract (p.append q) h₁ h₂ h₃ ht t
  | triangle_expand q h₁ h₂ h₃ ht t =>
    simpa only [EdgePath.append_assoc] using EdgePathStep.triangle_expand (p.append q) h₁ h₂ h₃ ht t

theorem step_append_right {a b c : ι} {p q : K.EdgePath a b} (h : K.EdgePathStep p q)
    (r : K.EdgePath b c) : K.EdgePathStep (p.append r) (q.append r) := by
  cases h with
  | loop_del p ha q => simpa only [EdgePath.append_assoc,EdgePath.cons_append] using EdgePathStep.loop_del p ha (q.append r)
  | loop_ins p ha q => simpa only [EdgePath.append_assoc,EdgePath.cons_append] using EdgePathStep.loop_ins p ha (q.append r)
  | triangle_contract p h₁ h₂ h₃ ht q =>
    simpa only [EdgePath.append_assoc,EdgePath.cons_append] using EdgePathStep.triangle_contract p h₁ h₂ h₃ ht (q.append r)
  | triangle_expand p h₁ h₂ h₃ ht q =>
    simpa only [EdgePath.append_assoc,EdgePath.cons_append] using EdgePathStep.triangle_expand p h₁ h₂ h₃ ht (q.append r)

theorem append_left {a b c : ι} (p : K.EdgePath a b) {q r : K.EdgePath b c} {n : ℕ}
    (h : EdgePathSteps n q r) : EdgePathSteps n (p.append q) (p.append r) := by
  induction h with
  | zero => exact .zero _
  | succ _ ht ih => exact .succ ih (step_append_left p ht)

theorem append_right {a b c : ι} {p q : K.EdgePath a b} {n : ℕ}
    (h : EdgePathSteps n p q) (r : K.EdgePath b c) :
    EdgePathSteps n (p.append r) (q.append r) := by
  induction h with
  | zero => exact .zero _
  | succ _ ht ih => exact .succ ih (step_append_right ht r)

theorem triangle_reverse {a b c : ι} (h : K.IsTriangle a b c) : K.IsTriangle c b a := by
  obtain ⟨s,hs,ha,hb,hc⟩ := K.isTriangle_iff.mp h
  exact K.isTriangle_iff.mpr ⟨s,hs,hc,hb,ha⟩

theorem step_reverse {a b : ι} {p q : K.EdgePath a b} (h : K.EdgePathStep p q) :
    K.EdgePathStep p.reverse q.reverse := by
  cases h with
  | loop_del p h q =>
    simpa [EdgePath.reverse_append,EdgePath.reverse_cons,EdgePath.append_assoc] using
      EdgePathStep.loop_del q.reverse h.symm p.reverse
  | loop_ins p h q =>
    simpa [EdgePath.reverse_append,EdgePath.reverse_cons,EdgePath.append_assoc] using
      EdgePathStep.loop_ins q.reverse h.symm p.reverse
  | triangle_contract p h₁ h₂ h₃ ht q =>
    simpa [EdgePath.reverse_append,EdgePath.reverse_cons,EdgePath.append_assoc] using
      EdgePathStep.triangle_contract q.reverse h₂.symm h₁.symm h₃.symm (triangle_reverse ht) p.reverse
  | triangle_expand p h₁ h₂ h₃ ht q =>
    simpa [EdgePath.reverse_append,EdgePath.reverse_cons,EdgePath.append_assoc] using
      EdgePathStep.triangle_expand q.reverse h₂.symm h₁.symm h₃.symm (triangle_reverse ht) p.reverse

theorem reverse {a b : ι} {p q : K.EdgePath a b} {n : ℕ} (h : EdgePathSteps n p q) :
    EdgePathSteps n p.reverse q.reverse := by
  induction h with
  | zero => exact .zero _
  | succ _ ht ih => exact .succ ih (step_reverse ht)

theorem contract_triangle {a b c : ι} (h₁ : K.IsEdge a b) (h₂ : K.IsEdge b c) (h₃ : K.IsEdge a c)
    (ht : K.IsTriangle a b c) :
    EdgePathSteps 1 ((EdgePath.single h₁).append (EdgePath.single h₂)) (EdgePath.single h₃) :=
  single (.triangle_contract .nil h₁ h₂ h₃ ht .nil)

theorem contract_spur {a b : ι} (h : K.IsEdge a b) :
    EdgePathSteps 2 ((EdgePath.single h).append (EdgePath.single h.symm)) (.nil : K.EdgePath a a) := by
  exact (contract_triangle h h.symm (K.isEdge_self a) h.isTriangle_back).trans
    (single (.loop_del .nil (K.isEdge_self a) .nil))

theorem cancel {a b : ι} (p : K.EdgePath a b) :
    EdgePathSteps (2*edgePathLength p) (p.append p.reverse) (.nil : K.EdgePath a a) := by
  induction p with
  | nil => exact .zero _
  | @cons a b c h p ih =>
    let e := EdgePath.single h
    have H := (ih.append_left e).append_right e.reverse
    change EdgePathSteps _ ((e.append (p.append p.reverse)).append e.reverse)
      (e.append e.reverse) at H
    have E := contract_spur h
    have H' := H.trans E
    change EdgePathSteps (2*edgePathLength p+2) _ _ at H'
    simpa [e,EdgePath.single_def,EdgePath.append_assoc,edgePathLength_cons,Nat.mul_add] using H'

end EdgePathSteps

def PathCost {a b : ι} (n : ℕ) (p q : K.EdgePath a b) : Prop :=
  ∃ k≤n, EdgePathSteps k p q

namespace PathCost

theorem of_steps {a b : ι} {p q : K.EdgePath a b} {n : ℕ} (h : EdgePathSteps n p q) : PathCost n p q :=
  ⟨n,le_rfl,h⟩

theorem mono {a b : ι} {p q : K.EdgePath a b} {n m : ℕ} (h : PathCost n p q) (hm : n≤m) :
    PathCost m p q := by obtain ⟨k,hk,h⟩ := h; exact ⟨k,hk.trans hm,h⟩

theorem trans {a b : ι} {p q t : K.EdgePath a b} {n m : ℕ}
    (h₁ : PathCost n p q) (h₂ : PathCost m q t) : PathCost (n+m) p t := by
  obtain ⟨k,hk,hk'⟩ := h₁
  obtain ⟨l,hl,hl'⟩ := h₂
  exact ⟨k+l,Nat.add_le_add hk hl,hk'.trans hl'⟩

theorem append_left {a b c : ι} (p : K.EdgePath a b) {q r : K.EdgePath b c} {n : ℕ}
    (h : PathCost n q r) : PathCost n (p.append q) (p.append r) := by
  obtain ⟨k,hk,hh⟩ := h
  exact ⟨k,hk,hh.append_left p⟩

theorem append_right {a b c : ι} {p q : K.EdgePath a b} {n : ℕ}
    (h : PathCost n p q) (r : K.EdgePath b c) : PathCost n (p.append r) (q.append r) := by
  obtain ⟨k,hk,hh⟩ := h
  exact ⟨k,hk,hh.append_right r⟩

theorem symm {a b : ι} {p q : K.EdgePath a b} {n : ℕ} (h : PathCost n p q) : PathCost n q p := by
  obtain ⟨k,hk,hh⟩ := h
  exact ⟨k,hk,hh.symm⟩

theorem reverse {a b : ι} {p q : K.EdgePath a b} {n : ℕ} (h : PathCost n p q) : PathCost n p.reverse q.reverse := by
  obtain ⟨k,hk,hh⟩ := h
  exact ⟨k,hk,hh.reverse⟩

/-- Actual bounded move sequence turns an existing (or short
degenerate) drawing into a drawing at the stated linear cost. -/
theorem drawing {a : ι} {p q : K.EdgePath a a} {n A : ℕ} (h : PathCost n p q)
    (hp : (edgeWord p).length<3 ∨ WordDrawing K (edgeWord p) A) (hq : 3≤edgePathLength q) :
    WordDrawing K (edgeWord q) (A+5*n) := by
  obtain ⟨k,hk,hh⟩ := h
  rcases wordDrawing_of_steps_gen hh A hp with h|h
  · rw [edgeWord_length] at h
    omega
  · exact h.mono (by omega)

end PathCost
end
end RandomThresholds.LocalGlobal
