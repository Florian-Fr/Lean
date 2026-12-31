import RandomThresholds.PruningPhaseIteration

/-! Actual finite pruning states inherit the ambient selective density
condition, irrespective of cap swaps. Rational independence of their
ambient cell columns implies the actual retained boundary-map kernel
is zero, and zero frozen active mass gives no actual degree-one edges. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning
open TriComplex
variable {V E F : Type} [DecidableEq E] [DecidableEq F] [DecidableEq V]
variable (X : TriComplex V E F) (S : FaceState X.incident)

theorem state_incident_iff (e : StateEdge X S) (f : StateFace X S) :
    (stateComplex X S).incident e f ↔ X.incident e.1 f.1 := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,Subtype.ext hi⟩

variable [Fintype V] [Fintype E] [Fintype F]


theorem state_faceChain (f : StateFace X S) (e : StateEdge X S) :
    (stateComplex X S).faceChain (K := ℚ) f e = X.faceChain f.1 e.1 := by
  classical
  unfold faceChain
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  unfold dartChain
  by_cases h : (X.boundary f.1 i).2 <;>
    simp [stateComplex,Pi.single_apply,Subtype.ext_iff,h]

theorem state_faceChain_outside (f : StateFace X S) (e : E) (he : e ∉ S.edges) :
    X.faceChain (K := ℚ) f.1 e = 0 :=
  (X.faceChain_apply_eq_zero_iff f.1 e).mpr (fun hi => he (S.closed f.1 f.2 e hi))

/-- Genuine actual retained rational cellular boundary kernel from old
ambient column independence. All outside edge constraints vanish
because the retained state is closed under face incidence. -/
theorem state_rational_free
    (hB : LinearIndependent ℚ (fun f : OldFace S => X.faceChain (K := ℚ) f.1)) :
    ((stateComplex X S).boundary2 (K := ℚ)).ker = ⊥ := by
  classical
  rw [LinearMap.ker_eq_bot]
  intro x y h
  rw [linearIndependent_iff'] at hB
  have hz : ∑ f : StateFace X S, (x f-y f) • X.faceChain (K := ℚ) f.1 = 0 := by
    funext e
    simp only [Finset.sum_apply,Pi.smul_apply]
    by_cases he : e ∈ S.edges
    · let k : StateEdge X S := ⟨e,he⟩
      have hh := congrFun h k
      change (∑ f : StateFace X S, x f • (stateComplex X S).faceChain f) k =
        (∑ f : StateFace X S, y f • (stateComplex X S).faceChain f) k at hh
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,state_faceChain] at hh
      simp only [smul_eq_mul,sub_mul,Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr hh
    · apply Finset.sum_eq_zero
      intro f hf
      rw [state_faceChain_outside X S f e he,smul_zero]
  funext f
  exact sub_eq_zero.mp (hB Finset.univ (fun f => x f-y f) hz f (Finset.mem_univ _))

theorem FrozenFaces.state_no_degree_one (P : FrozenFaces X S) (hz : P.active X S = 0) :
    ∀ e, (stateComplex X S).degree e ≠ 1 := by
  classical
  intro e h
  obtain ⟨f,hf⟩ := Finset.card_eq_one.mp h
  have hin : (stateComplex X S).incident e f := by
    have H : f ∈ Finset.univ.filter (fun g => (stateComplex X S).incident e g) := by rw [hf]; simp
    exact (Finset.mem_filter.mp H).2
  let : Nonempty E := ⟨e.1⟩
  let : Nonempty (OldFace S) := ⟨f⟩
  obtain ⟨g,hg,hne,hinc⟩ := P.noFree_of_zero X hz f.1 f.2 e.1 ((state_incident_iff X S e f).mp hin)
  let g' : StateFace X S := ⟨g,hg⟩
  have H : g' ∈ Finset.univ.filter (fun t => (stateComplex X S).incident e t) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(state_incident_iff X S e g').mpr hinc⟩
  rw [hf,Finset.mem_singleton] at H
  exact hne (congrArg Subtype.val H)

def stateFaceImage (Q : Set (StateFace X S)) : Set F :=
  {f | ∃ g ∈ Q, g.1 = f}

noncomputable def stateSupportFaceEquiv (Q : Set (StateFace X S)) :
    Q ≃ stateFaceImage X S Q :=
  Equiv.ofBijective (fun f => ⟨f.1.1,f.1,f.2,rfl⟩)
    ⟨fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun f : stateFaceImage X S Q => f.1) h)),
      fun f => by obtain ⟨g,hg,hgf⟩ := f.2; exact ⟨⟨g,hg⟩,Subtype.ext hgf⟩⟩

noncomputable def stateSupportEdgeEquiv (Q : Set (StateFace X S)) :
    (stateComplex X S).SupportEdge Q ≃ X.SupportEdge (stateFaceImage X S Q) :=
  Equiv.ofBijective (fun e => ⟨e.1.1,by
    obtain ⟨f,hf,hi⟩ := e.2
    exact ⟨f.1,⟨f,hf,rfl⟩,(state_incident_iff X S e.1 f).mp hi⟩⟩)
    ⟨fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun e : X.SupportEdge (stateFaceImage X S Q) => e.1) h)),
      fun e => by
        obtain ⟨f,⟨g,hg,rfl⟩,hi⟩ := e.2
        let k : StateEdge X S := ⟨e.1,S.closed g.1 g.2 _ hi⟩
        exact ⟨⟨k,⟨g,hg,(state_incident_iff X S k g).mpr hi⟩⟩,Subtype.ext rfl⟩⟩

noncomputable def stateSupportVertexEquiv (Q : Set (StateFace X S)) :
    (stateComplex X S).SupportVertex Q ≃ X.SupportVertex (stateFaceImage X S Q) :=
  Equiv.ofBijective (fun v => ⟨v.1,by
    obtain ⟨e,b,h⟩ := v.2
    exact ⟨stateSupportEdgeEquiv X S Q e,b,h⟩⟩)
    ⟨fun _ _ h => Subtype.ext (congrArg (fun v : X.SupportVertex (stateFaceImage X S Q) => v.1) h),
      fun v => by
        obtain ⟨e,b,h⟩ := v.2
        obtain ⟨k,rfl⟩ := (stateSupportEdgeEquiv X S Q).surjective e
        exact ⟨⟨v.1,k,b,h⟩,Subtype.ext rfl⟩⟩

noncomputable def stateSupportRelabel (Q : Set (StateFace X S)) :
    ((stateComplex X S).supportComplex Q).SupportCellEquiv
      (X.supportComplex (stateFaceImage X S Q)) where
  vertex := stateSupportVertexEquiv X S Q
  edge := stateSupportEdgeEquiv X S Q
  face := stateSupportFaceEquiv X S Q
  endpoint_comm _ _ := Subtype.ext rfl
  boundary_comm _ _ := Prod.ext (Subtype.ext rfl) rfl

theorem state_selective_density (flag : Bool) (h : X.SelectiveDensity flag) :
    (stateComplex X S).SelectiveDensity flag := by
  classical
  intro Q hd hc hχ
  let : Fintype Q := Fintype.ofFinite _
  let : Fintype ((stateComplex X S).SupportEdge Q) := Fintype.ofFinite _
  exact X.selective_support_transport (stateComplex X S) flag h Q (stateFaceImage X S Q)
    (stateSupportRelabel X S Q) hd hc hχ

#print axioms state_rational_free
#print axioms FrozenFaces.state_no_degree_one
#print axioms state_selective_density
end RandomThresholds.Pruning
