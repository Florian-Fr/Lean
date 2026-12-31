import RandomThresholds.TopologyFanCounts

/-! Genuine simplicity repair by mids and private face centers. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
variable {V E F : Type} (X : TriComplex V E F)
variable (Q : Set E) (R : Set F)
open Classical

def ParallelEndpoints (a b : E) : Prop :=
  (X.endpoint a false = X.endpoint b false ∧ X.endpoint a true = X.endpoint b true) ∨
  (X.endpoint a false = X.endpoint b true ∧ X.endpoint a true = X.endpoint b false)

def SimpleEdges : Prop := ∀ a b : E, X.ParallelEndpoints a b → a = b

/-- Distinct original corners of private-center fans cannot be confused
with their centers, even for repeated actual original face labels. -/
theorem fanRole_ne_center (f g : X.AffectedFace Q R) (r : X.FanRole Q R f) :
    X.fanRoleVertex Q R f r ≠ .inr (.inr g) := by
  cases r <;> simp [fanRoleVertex]

/-- If all retained original edges are simple, the actual selective
fan subdivision has no loops or parallel edges. Midpoints distinguish
edge copies and private centers distinguish radial edges. -/
theorem fan_simple_edges
    (hkeep : ∀ a b : E, a ∉ Q → b ∉ Q → X.ParallelEndpoints a b → a = b) :
    (X.fanSubdivision Q R).SimpleEdges := by
  intro a b hp
  rcases a with a | (⟨a,s⟩ | ⟨a,r⟩) <;> rcases b with b | (⟨b,t⟩ | ⟨b,u⟩)
  · apply congrArg Sum.inl
    apply Subtype.ext
    apply hkeep _ _ a.2 b.2
    rcases hp with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact Or.inl ⟨Sum.inl.inj h1,Sum.inl.inj h2⟩
    · exact Or.inr ⟨Sum.inl.inj h1,Sum.inl.inj h2⟩
  · rcases hp with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> first | cases h1 | cases h2
  · rcases hp with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> first | cases h1 | cases h2
  · rcases hp with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> first | cases h1 | cases h2
  · rcases hp with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · have he : a = b := Sum.inl.inj (Sum.inr.inj h2)
      subst b
      have hs : s = t := by
        have H := Sum.inl.inj h1
        cases s <;> cases t <;> try rfl
        · exact (X.endpoint_ne a.1 H).elim
        · exact (X.endpoint_ne a.1 H.symm).elim
      subst t
      rfl
    · cases h1
  · rcases hp with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> first | cases h1 | cases h2
  · rcases hp with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> cases h1
  · rcases hp with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> cases h1
  · rcases hp with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · have he : a = b := Sum.inr.inj (Sum.inr.inj h1)
      subst b
      have hu : r = u := X.fanRoleVertex_injective Q R a h2
      subst u
      rfl
    · exact (X.fanRole_ne_center Q R b a u h1.symm).elim

/-- Every actual segment in the private-center fan of one face has its
own edge identity, including the two halves of every selected side. -/
theorem fanSegment_injective (f : X.AffectedFace Q R) :
    Function.Injective (fun r => (X.fanSegment Q R f r).1) := by
  intro r u h
  cases r with
  | inl i =>
    cases u with
    | inl j =>
      by_cases hi : (X.boundary f.1 i).1 ∈ Q <;> by_cases hj : (X.boundary f.1 j).1 ∈ Q
      · simp only [fanSegment,dite_eq_left hi,dite_eq_left hj,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq] at h
        exact congrArg Sum.inl (X.edge_inj f.1 (congrArg Subtype.val h.1))
      · simp [fanSegment,hi,hj] at h
      · simp [fanSegment,hi,hj] at h
      · simp only [fanSegment,dite_eq_right hi,dite_eq_right hj,Sum.inl.injEq] at h
        exact congrArg Sum.inl (X.edge_inj f.1 (congrArg Subtype.val h))
    | inr j =>
      by_cases hi : (X.boundary f.1 i).1 ∈ Q
      · simp only [fanSegment,dite_eq_left hi,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq] at h
        have he := X.edge_inj f.1 (congrArg Subtype.val h.1)
        subst i
        cases H : (X.boundary f.1 j.1).2 <;> simp [H] at h
      · simp [fanSegment,hi] at h
  | inr i =>
    cases u with
    | inl j =>
      by_cases hj : (X.boundary f.1 j).1 ∈ Q
      · simp only [fanSegment,dite_eq_left hj,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq] at h
        have he := X.edge_inj f.1 (congrArg Subtype.val h.1)
        subst j
        cases H : (X.boundary f.1 i.1).2 <;> simp [H] at h
      · simp [fanSegment,hj] at h
    | inr j =>
      have H := congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj h))
      exact congrArg Sum.inr (Subtype.ext (X.edge_inj f.1 (congrArg Subtype.val H)))

noncomputable def faceVertexSet (f : F) : Finset V :=
  Finset.univ.image (fun i : Fin 3 => X.corner f i)

def SimpleFaces : Prop := Function.Injective X.faceVertexSet

theorem fanFaceVertexSet_old (f : X.UnaffectedFace Q R) :
    (X.fanSubdivision Q R).faceVertexSet (.inl f) = (X.faceVertexSet f.1).image Sum.inl := by
  classical
  ext a
  simp only [faceVertexSet,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨X.corner f.1 i,⟨i,rfl⟩,rfl⟩
  · rintro ⟨v,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩

theorem fanFaceVertexSet_new (f : X.AffectedFace Q R) (r : X.FanRole Q R f) :
    (X.fanSubdivision Q R).faceVertexSet (.inr ⟨f,r⟩) =
      {X.fanRoleVertex Q R f r, X.fanRoleVertex Q R f (X.fanNext Q R f r), .inr (.inr f)} := by
  classical
  ext a
  simp only [faceVertexSet,Finset.mem_image]
  constructor
  · rintro ⟨i,_,rfl⟩
    fin_cases i
    · exact Finset.mem_insert.mpr (Or.inl (X.fanSegment_start Q R f r))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl rfl)))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))))
  · intro h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact ⟨0,Finset.mem_univ _,X.fanSegment_start Q R f r⟩
    · exact ⟨1,Finset.mem_univ _,rfl⟩
    · exact ⟨2,Finset.mem_univ _,rfl⟩

/-- Fan subdivision has distinct triangular faces if the unmodified
old faces were distinct and its repaired edge graph is simple. -/
theorem fan_simple_faces
    (hkeep : ∀ a b : E, a ∉ Q → b ∉ Q → X.ParallelEndpoints a b → a = b)
    (hface : Function.Injective (fun f : X.UnaffectedFace Q R => X.faceVertexSet f.1)) :
    (X.fanSubdivision Q R).SimpleFaces := by
  classical
  have hsimple := X.fan_simple_edges Q R hkeep
  intro a b H
  rcases a with a|⟨a,r⟩ <;> rcases b with b|⟨b,u⟩
  · apply congrArg Sum.inl
    apply hface
    rw [X.fanFaceVertexSet_old Q R a,X.fanFaceVertexSet_old Q R b] at H
    exact Finset.image_injective Sum.inl_injective H
  · rw [X.fanFaceVertexSet_old Q R a,X.fanFaceVertexSet_new Q R b u] at H
    have Hb : (Sum.inr (Sum.inr b) : X.FanVertex Q R) ∈
      (X.faceVertexSet a.1).image Sum.inl := by rw [H]; simp
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp Hb
    cases hv
  · rw [X.fanFaceVertexSet_new Q R a r,X.fanFaceVertexSet_old Q R b] at H
    have Ha : (Sum.inr (Sum.inr a) : X.FanVertex Q R) ∈
      (X.faceVertexSet b.1).image Sum.inl := by rw [← H]; simp
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp Ha
    cases hv
  · rw [X.fanFaceVertexSet_new Q R a r,X.fanFaceVertexSet_new Q R b u] at H
    have Ha : (Sum.inr (Sum.inr a) : X.FanVertex Q R) ∈
      ({X.fanRoleVertex Q R b u,X.fanRoleVertex Q R b (X.fanNext Q R b u),.inr (.inr b)} : Finset (X.FanVertex Q R)) := by rw [← H]; simp
    simp only [Finset.mem_insert,Finset.mem_singleton] at Ha
    have he : a = b := by
      rcases Ha with Ha|Ha|Ha
      · exact (X.fanRole_ne_center Q R b a u Ha.symm).elim
      · exact (X.fanRole_ne_center Q R b a _ Ha.symm).elim
      · exact Sum.inr.inj (Sum.inr.inj Ha)
    subst b
    have Hpair : ({X.fanRoleVertex Q R a r,X.fanRoleVertex Q R a (X.fanNext Q R a r)} : Finset (X.FanVertex Q R)) =
      {X.fanRoleVertex Q R a u,X.fanRoleVertex Q R a (X.fanNext Q R a u)} := by
      ext v
      by_cases h : v = .inr (.inr a)
      · subst v
        simp only [Finset.mem_insert,Finset.mem_singleton]
        constructor
        · rintro (h|h)
          · exact (X.fanRole_not_center Q R a r h.symm).elim
          · exact (X.fanRole_not_center Q R a (X.fanNext Q R a r) h.symm).elim
        · rintro (h|h)
          · exact (X.fanRole_not_center Q R a u h.symm).elim
          · exact (X.fanRole_not_center Q R a (X.fanNext Q R a u) h.symm).elim
      · have H' := congrArg (fun s : Finset (X.FanVertex Q R) => v ∈ s) H
        simpa [h] using H'
    have hpar : (X.fanSubdivision Q R).ParallelEndpoints (X.fanSegment Q R a r).1 (X.fanSegment Q R a u).1 := by
      have h1 : X.fanRoleVertex Q R a r = X.fanRoleVertex Q R a u ∨
          X.fanRoleVertex Q R a r = X.fanRoleVertex Q R a (X.fanNext Q R a u) := by
        have H' : X.fanRoleVertex Q R a r ∈ ({X.fanRoleVertex Q R a u,
          X.fanRoleVertex Q R a (X.fanNext Q R a u)} : Finset (X.FanVertex Q R)) := by rw [← Hpair]; simp
        simpa only [Finset.mem_insert,Finset.mem_singleton] using H'
      have h2 : X.fanRoleVertex Q R a (X.fanNext Q R a r) = X.fanRoleVertex Q R a u ∨
          X.fanRoleVertex Q R a (X.fanNext Q R a r) = X.fanRoleVertex Q R a (X.fanNext Q R a u) := by
        have H' : X.fanRoleVertex Q R a (X.fanNext Q R a r) ∈ ({X.fanRoleVertex Q R a u,
          X.fanRoleVertex Q R a (X.fanNext Q R a u)} : Finset (X.FanVertex Q R)) := by rw [← Hpair]; simp
        simpa only [Finset.mem_insert,Finset.mem_singleton] using H'
      have hne : X.fanRoleVertex Q R a r ≠ X.fanRoleVertex Q R a (X.fanNext Q R a r) :=
        fun H => X.fanNext_ne Q R a r (X.fanRoleVertex_injective Q R a H).symm
      rw [← X.fanSegment_start Q R a r,← X.fanSegment_start Q R a u,
        ← X.fanSegment_finish Q R a u] at h1
      rw [← X.fanSegment_finish Q R a r,← X.fanSegment_start Q R a u,
        ← X.fanSegment_finish Q R a u] at h2
      rw [← X.fanSegment_start Q R a r,← X.fanSegment_finish Q R a r] at hne
      unfold ParallelEndpoints
      cases hsr : (X.fanSegment Q R a r).2 <;> cases hsu : (X.fanSegment Q R a u).2 <;>
        simp only [hsr,hsu,Bool.not_true,Bool.not_false] at h1 h2 hne <;>
        rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;>
        first | exact (hne (h1.trans h2.symm)).elim | exact Or.inl ⟨h1,h2⟩ | exact Or.inl ⟨h2,h1⟩ |
          exact Or.inr ⟨h1,h2⟩ | exact Or.inr ⟨h2,h1⟩
    have Hr := X.fanSegment_injective Q R a (hsimple _ _ hpar)
    subst u
    rfl

end TriComplex
end RandomThresholds
