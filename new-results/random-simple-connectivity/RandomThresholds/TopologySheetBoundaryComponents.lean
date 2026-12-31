import RandomThresholds.TopologySheetComponents
set_option linter.unusedSectionVars false

namespace RandomThresholds
namespace TriComplex

open scoped Classical
noncomputable section

variable {V E F : Type*} (X : TriComplex V E F)
variable (he : ∀ e : E, ∃ f i, (X.boundary f i).1=e)
variable [Fintype F] [Fintype E] [Fintype X.NormalVertex]

noncomputable local instance (c : X.SheetClass) : Fintype (X.SheetFace c) := Fintype.ofFinite _
noncomputable local instance (c : X.SheetClass) : Fintype (X.SheetEdge he c) := Fintype.ofFinite _
noncomputable local instance (c : X.SheetClass) : Fintype (X.SheetVertex he c) := Fintype.ofFinite _
noncomputable local instance : Fintype X.SheetClass := Fintype.ofFinite _

def boundarySheetClass (v : X.normalize.BoundaryVertex) : X.SheetClass := X.vertexClass he v.val

def liftSheetBoundaryEdge (c : X.SheetClass) (e : X.normalize.BoundaryEdge)
    (hc : X.edgeClass he e.val=c) : (X.sheet he c).BoundaryEdge :=
  ⟨⟨e.val,hc⟩,by rw [X.sheet_degree he]; exact e.property⟩

def forgetSheetBoundaryEdge (c : X.SheetClass) (e : (X.sheet he c).BoundaryEdge) :
    X.normalize.BoundaryEdge :=
  ⟨e.val.val,by change X.degree e.val.val=1; rw [← X.sheet_degree he e.val]; exact e.property⟩

def liftSheetBoundaryVertex (c : X.SheetClass) (v : X.normalize.BoundaryVertex)
    (hc : X.boundarySheetClass he v=c) : (X.sheet he c).BoundaryVertex := by
  refine ⟨⟨v.val,hc⟩,?_⟩
  obtain ⟨e,b,hev⟩ := v.property
  have hc' : X.edgeClass he e.val=c := by
    have h := congrArg (X.vertexClass he) hev
    change X.edgeClass he e.val=X.vertexClass he v.val at h
    exact h.trans hc
  refine ⟨X.liftSheetBoundaryEdge he c e hc',b,?_⟩
  exact Subtype.ext hev

def forgetSheetBoundaryVertex (c : X.SheetClass) (v : (X.sheet he c).BoundaryVertex) :
    X.normalize.BoundaryVertex := by
  refine ⟨v.val.val,?_⟩
  obtain ⟨e,b,hev⟩ := v.property
  exact ⟨X.forgetSheetBoundaryEdge he c e,b,congrArg Subtype.val hev⟩

theorem forget_lift_sheet_boundary (c : X.SheetClass) (v : X.normalize.BoundaryVertex)
    (hc : X.boundarySheetClass he v=c) :
    X.forgetSheetBoundaryVertex he c (X.liftSheetBoundaryVertex he c v hc)=v := rfl

theorem forget_sheet_boundary_class (c : X.SheetClass) (v : (X.sheet he c).BoundaryVertex) :
    X.boundarySheetClass he (X.forgetSheetBoundaryVertex he c v)=c := v.val.property

theorem lift_forget_sheet_boundary (c : X.SheetClass) (v : (X.sheet he c).BoundaryVertex) :
    X.liftSheetBoundaryVertex he c (X.forgetSheetBoundaryVertex he c v)
      (X.forget_sheet_boundary_class he c v)=v := rfl

theorem boundaryAdj_class {v w : X.normalize.BoundaryVertex} (h : X.normalize.boundaryAdj v w) :
    X.boundarySheetClass he v=X.boundarySheetClass he w := by
  obtain ⟨e,rfl,rfl⟩ := h
  rfl

theorem boundaryEqv_class {v w : X.normalize.BoundaryVertex}
    (h : X.normalize.boundarySetoid.r v w) :
    X.boundarySheetClass he v=X.boundarySheetClass he w := by
  induction h with
  | rel v w h => exact X.boundaryAdj_class he h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem lift_boundaryAdj {v w : X.normalize.BoundaryVertex}
    (h : X.normalize.boundaryAdj v w) (c : X.SheetClass)
    (hv : X.boundarySheetClass he v=c) (hw : X.boundarySheetClass he w=c) :
    (X.sheet he c).boundaryAdj (X.liftSheetBoundaryVertex he c v hv) (X.liftSheetBoundaryVertex he c w hw) := by
  obtain ⟨e,rfl,rfl⟩ := h
  exact ⟨X.liftSheetBoundaryEdge he c e hv,rfl,rfl⟩

theorem lift_boundaryEqv {v w : X.normalize.BoundaryVertex}
    (h : X.normalize.boundarySetoid.r v w) (c : X.SheetClass)
    (hv : X.boundarySheetClass he v=c) (hw : X.boundarySheetClass he w=c) :
    (X.sheet he c).boundarySetoid.r (X.liftSheetBoundaryVertex he c v hv) (X.liftSheetBoundaryVertex he c w hw) := by
  induction h with
  | rel a b h => exact .rel _ _ (X.lift_boundaryAdj he h c hv hw)
  | refl => exact .refl _
  | symm a b h ih => exact .symm _ _ (ih hw hv)
  | trans a b d h₁ h₂ ih₁ ih₂ =>
    have hb := (X.boundaryEqv_class he h₁).symm.trans hv
    exact .trans _ _ _ (ih₁ hv hb) (ih₂ hb hw)

theorem forget_boundaryAdj {c : X.SheetClass} {v w : (X.sheet he c).BoundaryVertex}
    (h : (X.sheet he c).boundaryAdj v w) :
    X.normalize.boundaryAdj (X.forgetSheetBoundaryVertex he c v) (X.forgetSheetBoundaryVertex he c w) := by
  obtain ⟨e,rfl,rfl⟩ := h
  exact ⟨X.forgetSheetBoundaryEdge he c e,rfl,rfl⟩

theorem forget_boundaryEqv {c : X.SheetClass} {v w : (X.sheet he c).BoundaryVertex}
    (h : (X.sheet he c).boundarySetoid.r v w) :
    X.normalize.boundarySetoid.r (X.forgetSheetBoundaryVertex he c v) (X.forgetSheetBoundaryVertex he c w) := by
  induction h with
  | rel a b h => exact .rel _ _ (X.forget_boundaryAdj he h)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

def boundaryVertexSigma (v : X.normalize.BoundaryVertex) :
    Σ c : X.SheetClass,(X.sheet he c).BoundaryComponent :=
  ⟨X.boundarySheetClass he v,(X.sheet he (X.boundarySheetClass he v)).component
    (X.liftSheetBoundaryVertex he (X.boundarySheetClass he v) v rfl)⟩

theorem boundaryVertexSigma_eq (v : X.normalize.BoundaryVertex) (c : X.SheetClass)
    (hc : X.boundarySheetClass he v=c) :
    X.boundaryVertexSigma he v = ⟨c,(X.sheet he c).component (X.liftSheetBoundaryVertex he c v hc)⟩ := by
  subst c
  rfl

def boundaryComponentSigma : X.normalize.BoundaryComponent →
    Σ c : X.SheetClass,(X.sheet he c).BoundaryComponent :=
  Quotient.lift (X.boundaryVertexSigma he) (fun v w h => by
    let c := X.boundarySheetClass he v
    have hw : X.boundarySheetClass he w=c := (X.boundaryEqv_class he h).symm
    rw [X.boundaryVertexSigma_eq he w c hw]
    exact congrArg (Sigma.mk c) (Quotient.sound (X.lift_boundaryEqv he h c rfl hw)))

def boundaryComponentFromSigma :
    (Σ c : X.SheetClass,(X.sheet he c).BoundaryComponent) → X.normalize.BoundaryComponent :=
  fun p => Quotient.lift (fun v => X.normalize.component (X.forgetSheetBoundaryVertex he p.1 v))
    (fun _ _ h => Quotient.sound (X.forget_boundaryEqv he h)) p.2

/-- Global normalized boundary components are exactly the disjoint sum
of the genuine components of the actual face-dual sheets. -/
def boundaryComponentSheetEquiv : X.normalize.BoundaryComponent ≃
    Σ c : X.SheetClass,(X.sheet he c).BoundaryComponent where
  toFun := X.boundaryComponentSigma he
  invFun := X.boundaryComponentFromSigma he
  left_inv := by
    intro u
    refine Quotient.inductionOn u ?_
    intro v
    rfl
  right_inv := by
    rintro ⟨c,u⟩
    refine Quotient.inductionOn u ?_
    intro v
    change X.boundaryVertexSigma he (X.forgetSheetBoundaryVertex he c v) = _
    rw [X.boundaryVertexSigma_eq he _ c (X.forget_sheet_boundary_class he c v),
      X.lift_forget_sheet_boundary he c v]
    rfl


noncomputable local instance (c : X.SheetClass) : Fintype (X.sheet he c).BoundaryVertex := Fintype.ofFinite _
noncomputable local instance (c : X.SheetClass) : Fintype (X.sheet he c).BoundaryEdge := Fintype.ofFinite _
noncomputable local instance (c : X.SheetClass) : Fintype (X.sheet he c).BoundaryComponent := Fintype.ofFinite _
noncomputable local instance : Fintype X.normalize.BoundaryComponent := Fintype.ofFinite _

theorem sheet_boundary_component_count :
    ∑ c : X.SheetClass, Fintype.card (X.sheet he c).BoundaryComponent =
      Fintype.card X.normalize.BoundaryComponent := by
  rw [← Fintype.card_sigma]
  exact (Fintype.card_congr (X.boundaryComponentSheetEquiv he)).symm

theorem sheet_capped_euler_sum (hd : ∀ e : E,X.degree e=1 ∨ X.degree e=2) :
    ∑ c : X.SheetClass, (X.sheet he c).capped.chi =
      X.normalize.chi+(Fintype.card X.normalize.BoundaryComponent:ℤ) := by
  have h (c : X.SheetClass) : (X.sheet he c).capped.chi =
      (X.sheet he c).chi+(Fintype.card (X.sheet he c).BoundaryComponent:ℤ) :=
    (X.sheet he c).capped_euler (X.sheet_every_edge he) (X.sheet_every_vertex he)
      (fun e => by rw [X.sheet_degree he]; exact hd e.val) (X.sheet_connected_links he)
  simp_rw [h]
  rw [Finset.sum_add_distrib,X.sheet_chi_sum he,← Nat.cast_sum,X.sheet_boundary_component_count he]

/-- Exact integer Euler-genus budget after cutting into actual sheets and
capping each boundary component. No choice of topological genus model or
orientability is needed for the arithmetic identity. -/
theorem sheet_capped_genus_sum (hd : ∀ e : E,X.degree e=1 ∨ X.degree e=2) :
    2-X.normalize.chi =
      (∑ c : X.SheetClass,(2-(X.sheet he c).capped.chi)) +
        (Fintype.card X.normalize.BoundaryComponent:ℤ) -
        2*(Fintype.card X.SheetClass:ℤ)+2 := by
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    X.sheet_capped_euler_sum he hd]
  ring

end
end TriComplex
end RandomThresholds
