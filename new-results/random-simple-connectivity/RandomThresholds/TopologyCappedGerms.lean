import RandomThresholds.TopologyCapSphere

/-! Genuine capping preserves connected vertex-germ links: old germs
lift through old faces, boundary radials connect to original germs,
and all radial germs at each cap center follow its boundary cycle. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
variable {V E F : Type} (X : TriComplex V E F) [Fintype F]

def capOldDart (d : Dart E) : Dart X.CappedEdge := (.inl d.1,d.2)

theorem capOldDart_equiv (d e : Dart E) (h : X.linkSetoid.r d e) :
    X.capped.linkSetoid.r (X.capOldDart d) (X.capOldDart e) := by
  induction h with
  | rel d e h =>
    obtain ⟨f,j,rfl,rfl⟩ := h
    exact .rel _ _ ⟨.inl f,j,rfl,rfl⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

theorem cap_boundary_radial_old (e : X.BoundaryEdge) (b : Bool) :
    X.capped.linkSetoid.r (Sum.inr (X.boundaryEndpoint e b),false) (Sum.inl e.1,b) := by
  cases b
  · exact .rel _ _ ⟨Sum.inr e,2,rfl,rfl⟩
  · exact .symm _ _ (.rel _ _ ⟨Sum.inr e,0,rfl,rfl⟩)

theorem capped_old_germ_lift (d : Dart X.CappedEdge) (v : V)
    (h : X.capped.start d = Sum.inl v) :
    ∃ e : Dart E, X.start e=v ∧ X.capped.linkSetoid.r d (X.capOldDart e) := by
  rcases d with ⟨e,b⟩
  rcases e with e|u
  · exact ⟨(e,b),Sum.inl.inj h,.refl _⟩
  · cases b
    · change Sum.inl u.1 = Sum.inl v at h
      obtain ⟨e,b,hb⟩ := u.2
      have hu : u=X.boundaryEndpoint e b := Subtype.ext hb.symm
      exact ⟨(e,b),hb.trans (Sum.inl.inj h),hu ▸ X.cap_boundary_radial_old e b⟩
    · cases h

theorem cap_center_radial_equiv (v w : X.BoundaryVertex)
    (h : X.boundarySetoid.r v w) :
    X.capped.linkSetoid.r (Sum.inr v,true) (Sum.inr w,true) := by
  induction h with
  | rel a b h =>
    obtain ⟨e,rfl,rfl⟩ := h
    exact .symm _ _ (.rel _ _ ⟨Sum.inr e,1,rfl,rfl⟩)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- Actual cap preserves every connected germ link. -/
theorem capped_connected_germs
    (hconn : ∀ d e : Dart E, X.start d = X.start e → X.linkSetoid.r d e) :
    ∀ d e : Dart X.CappedEdge, X.capped.start d = X.capped.start e →
      X.capped.linkSetoid.r d e := by
  intro d e H
  rcases hd : X.capped.start d with v|c
  · obtain ⟨a,ha,hd'⟩ := X.capped_old_germ_lift d v hd
    obtain ⟨b,hb,he'⟩ := X.capped_old_germ_lift e v (H.symm.trans hd)
    exact .trans _ _ _ hd' (.trans _ _ _ (X.capOldDart_equiv a b (hconn a b (ha.trans hb.symm))) (.symm _ _ he'))
  · have hcenter (g : Dart X.CappedEdge) (hg : X.capped.start g = Sum.inr c) :
        ∃ a : X.BoundaryVertex, g=(Sum.inr a,true) ∧ X.component a=c := by
      rcases g with ⟨a,b⟩
      rcases a with a|a
      · cases hg
      · cases b
        · cases hg
        · exact ⟨a,rfl,Sum.inr.inj hg⟩
    obtain ⟨a,rfl,ha⟩ := hcenter d hd
    obtain ⟨b,rfl,hb⟩ := hcenter e (H.symm.trans hd)
    exact X.cap_center_radial_equiv a b (Quotient.exact (ha.trans hb.symm))

end TriComplex
end RandomThresholds
