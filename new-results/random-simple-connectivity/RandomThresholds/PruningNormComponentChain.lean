import RandomThresholds.PruningNormGraphOnly

/-! Actual degree and rational H2-kernel transfer from the original
triangular state to its normalized connected-component restrictions. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.TriComplex

variable {V E F : Type*} (X : TriComplex V E F)
variable (c : X.normalize.GraphComponent)

theorem normComponent_incident (e : X.normalize.ComponentE c) (f : X.normalize.ComponentF c) :
    (X.NormComponent c).incident e f ↔ X.incident e.1 f.1 := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,Subtype.ext hi⟩

variable [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq V]
variable [Fintype (X.normalize.ComponentE c)] [Fintype (X.normalize.ComponentF c)]
variable [DecidableEq (X.normalize.ComponentV c)]

theorem normComponent_degree (e : X.normalize.ComponentE c) :
    (X.NormComponent c).degree e = X.degree e.1 := by
  classical
  unfold degree
  apply Finset.card_bij (fun f _ => f.1)
  · intro f hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (X.normComponent_incident c e f).mp (Finset.mem_filter.mp hf).2⟩
  · intro f hf g hg he
    exact Subtype.ext he
  · intro f hf
    obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hf).2
    have hfc : X.normalize.componentFace f = c :=
      (X.normalize.component_side f i).symm.trans ((congrArg X.normalize.componentEdge hi).trans e.2)
    exact ⟨⟨f,hfc⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨i,Subtype.ext hi⟩⟩,rfl⟩

variable {K : Type*} [Field K]

theorem normComponent_faceChain (f : X.normalize.ComponentF c) (e : X.normalize.ComponentE c) :
    (X.NormComponent c).faceChain (K := K) f e = X.faceChain f.1 e.1 := by
  classical
  unfold faceChain
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  unfold dartChain
  by_cases h : (X.boundary f.1 i).2
  · simp [componentBoundary,componentComplex,Pi.single_apply,Subtype.ext_iff,h,NormComponent]
  · simp [componentBoundary,componentComplex,Pi.single_apply,Subtype.ext_iff,h,NormComponent]

/-- Actual boundary coefficient vanishes at any edge outside a
component for every face inside that component. -/
theorem normComponent_faceChain_outside (f : X.normalize.ComponentF c) (e : E)
    (he : X.normalize.componentEdge e ≠ c) : X.faceChain (K := K) f.1 e = 0 := by
  classical
  unfold faceChain
  simp only [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  have hne : e ≠ (X.boundary f.1 i).1 := by
    intro heq
    apply he
    rw [heq]
    exact (X.normalize.component_side f.1 i).trans f.2
  unfold dartChain
  by_cases h : (X.boundary f.1 i).2 <;> simp [hne,h]

noncomputable def normComponent_extend (x : X.normalize.ComponentF c → K) (f : F) : K := by
  classical
  exact if h : X.normalize.componentFace f = c then x ⟨f,h⟩ else 0

theorem normComponent_extend_inside (x : X.normalize.ComponentF c → K) (f : X.normalize.ComponentF c) :
    X.normComponent_extend c x f.1 = x f := by simp [normComponent_extend,f.2]

/-- Extending by zero commutes with the actual cellular boundary on
every inside edge, and is zero on all other old edges. -/
theorem normComponent_boundary2_inside (x : X.normalize.ComponentF c → K) (e : X.normalize.ComponentE c) :
    X.boundary2 (X.normComponent_extend c x) e.1 = (X.NormComponent c).boundary2 x e := by
  classical
  change (∑ f : F, X.normComponent_extend c x f • X.faceChain f) e.1 =
    (∑ f : X.normalize.ComponentF c, x f • (X.NormComponent c).faceChain f) e
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have hsum := Finset.sum_subtype (F := inferInstanceAs (Fintype (X.normalize.ComponentF c))) (p := fun f : F => X.normalize.componentFace f = c) (Finset.univ.filter (fun f : F => X.normalize.componentFace f = c))
    (fun f => by simp) (fun f : F => X.normComponent_extend c x f * X.faceChain f e.1)
  rw [Finset.sum_filter] at hsum
  have hleft : (∑ f : F, X.normComponent_extend c x f * X.faceChain f e.1) =
      ∑ f : F, if X.normalize.componentFace f = c then X.normComponent_extend c x f * X.faceChain f e.1 else 0 := by
    apply Finset.sum_congr rfl
    intro f hf
    by_cases h : X.normalize.componentFace f = c <;> simp [normComponent_extend,h]
  rw [hleft,hsum]
  apply Finset.sum_congr rfl
  intro f hf
  rw [X.normComponent_extend_inside,X.normComponent_faceChain]

theorem normComponent_boundary2_outside (x : X.normalize.ComponentF c → K) (e : E)
    (he : X.normalize.componentEdge e ≠ c) :
    X.boundary2 (X.normComponent_extend c x) e = 0 := by
  classical
  change (∑ f : F, X.normComponent_extend c x f • X.faceChain f) e = 0
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro f hf
  by_cases h : X.normalize.componentFace f = c
  · rw [X.normComponent_faceChain_outside c ⟨f,h⟩ e he,mul_zero]
  · simp [normComponent_extend,h]

/-- A rationally H2-free original state has rationally H2-free actual
normalized components, because the cellular boundary submatrix embeds
by zero-extension with no ignored edge constraints. -/
theorem normComponent_boundary2_ker (h : (X.boundary2 (K := K)).ker = ⊥) :
    ((X.NormComponent c).boundary2 (K := K)).ker = ⊥ := by
  rw [LinearMap.ker_eq_bot] at h ⊢
  intro x y he
  have heq : X.boundary2 (X.normComponent_extend c x) =
      X.boundary2 (X.normComponent_extend c y) := by
    funext e
    by_cases hmem : X.normalize.componentEdge e = c
    · have h₁ := X.normComponent_boundary2_inside c x ⟨e,hmem⟩
      have h₂ := X.normComponent_boundary2_inside c y ⟨e,hmem⟩
      exact h₁.trans ((congrFun he _).trans h₂.symm)
    · rw [X.normComponent_boundary2_outside c x e hmem,X.normComponent_boundary2_outside c y e hmem]
  have hh := h heq
  funext f
  have h₁ := congrFun hh f.1
  rw [X.normComponent_extend_inside c x f,X.normComponent_extend_inside c y f] at h₁
  exact h₁

#print axioms normComponent_degree
#print axioms normComponent_boundary2_ker
end RandomThresholds.TriComplex
