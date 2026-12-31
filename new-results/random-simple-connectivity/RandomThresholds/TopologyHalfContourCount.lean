import RandomThresholds.TopologySeamKernel

/-! Exact count of midpoint-center contour edge identities and touched
vertex identities. The half-level seam-cut Euler characteristic is
preserved by a proved actual corner-kernel calculation. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
open Classical
variable {V E F : Type} (X : TriComplex V E F) (hc : X.GraphConnected) (r : V) (k : ℕ) (i : Fin k)
variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F]

abbrev HalfAffected := X.AffectedFace (X.halfSlabEdges r k i) ∅
abbrev HalfMid := MidEdge (X.halfSlabEdges r k i)
abbrev HalfContourRole := Σ f : X.HalfAffected r k i,
  {j : Fin 3 // (X.boundary f.1 j).1 ∈ X.halfSlabEdges r k i}

noncomputable local instance : Fintype (X.HalfAffected r k i) :=
  Fintype.ofInjective (fun f : X.HalfAffected r k i => f.1) Subtype.val_injective

noncomputable def halfContourEquiv :
    X.HalfContourRole r k i ≃ X.halfContour r k i := by
  let p (a : X.HalfContourRole r k i) : X.halfContour r k i :=
    ⟨.inr (.inr ⟨a.1,.inr a.2⟩),X.halfContour_radial_midpoint r k i a.1 a.2⟩
  apply Equiv.ofBijective p
  constructor
  · rintro ⟨f,j⟩ ⟨g,l⟩ h
    have H := Sum.inr.inj (Sum.inr.inj (congrArg Subtype.val h))
    have hfg := (Sigma.mk.inj_iff.mp H).1
    change f = g at hfg
    subst g
    have H' := eq_of_heq (Sigma.mk.inj_iff.mp H).2
    exact congrArg (fun t => (⟨f,t⟩ : X.HalfContourRole r k i)) (Sum.inr.inj H')
  · rintro ⟨e,f,j,rfl⟩
    exact ⟨⟨f,j⟩,rfl⟩

/-- Genuine crossing side incidences indexed instead by the midpoint
edge and its actual incident original face. -/
noncomputable def halfContourIncidentEquiv :
    X.HalfContourRole r k i ≃ (Σ e : X.HalfMid r k i,{f : F // X.incident e.1 f}) := by
  let p (a : X.HalfContourRole r k i) :
      (Σ e : X.HalfMid r k i,{f : F // X.incident e.1 f}) :=
    ⟨⟨(X.boundary a.1.1 a.2.1).1,a.2.2⟩,⟨a.1.1,a.2.1,rfl⟩⟩
  apply Equiv.ofBijective p
  constructor
  · rintro ⟨f,j⟩ ⟨g,l⟩ h
    have hfg : f.1 = g.1 := congrArg (fun z : Σ e : X.HalfMid r k i,{f : F // X.incident e.1 f} => z.2.1) h
    have hfg' : f=g := Subtype.ext hfg
    subst g
    have hE := congrArg (fun z : Σ e : X.HalfMid r k i,{f : F // X.incident e.1 f} => z.1.1) h
    exact congrArg (fun t => (⟨f,t⟩ : X.HalfContourRole r k i)) (Subtype.ext (X.edge_inj f.1 hE))
  · rintro ⟨e,f,hf⟩
    obtain ⟨j,hj⟩ := hf
    let f' : X.HalfAffected r k i := ⟨f,Or.inr ⟨j,hj ▸ e.2⟩⟩
    let j' : {t : Fin 3 // (X.boundary f'.1 t).1 ∈ X.halfSlabEdges r k i} := ⟨j,hj ▸ e.2⟩
    refine ⟨⟨f',j'⟩,?_⟩
    apply Sigma.ext
    · exact Subtype.ext hj
    · apply (Subtype.heq_iff_coe_eq (fun t => by rw [show (p ⟨f',j'⟩).1.1=e.1 from hj])).mpr
      rfl

include hc in
theorem halfContourRole_card :
    Nat.card (X.HalfContourRole r k i) = 2 * Nat.card (X.HalfAffected r k i) := by
  classical
  let A := X.HalfAffected r k i
  let B (f : A) := {j : Fin 3 // (X.boundary f.1 j).1 ∈ X.halfSlabEdges r k i}
  let : Fintype A := Fintype.ofInjective (fun f : A => f.1) Subtype.val_injective
  let : ∀ f : A, Fintype (B f) := fun f => Fintype.ofFinite _
  let : Fintype (Σ f : A,B f) := Fintype.ofFinite _
  have H (f : A) : Fintype.card (B f) = 2 := by
    have hh := X.crossed_face_two_sides hc r k i f.1 (f.2.resolve_left (by simp))
    rw [← Nat.card_eq_fintype_card]
    have h' : Nat.card (B f) = (Finset.univ.filter (fun j : Fin 3 =>
        (X.boundary f.1 j).1 ∈ X.halfSlabEdges r k i)).card := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_of_subtype _ (fun j => by simp)
    exact h'.trans hh
  change Nat.card (Σ f : A,B f) = 2 * Nat.card A
  rw [Nat.card_eq_fintype_card]
  have hσ : Fintype.card (Σ f : A,B f) = ∑ f : A,Fintype.card (B f) := by
    convert Fintype.card_sigma (α:=B) using 1
    simp only [← Nat.card_eq_fintype_card]
  rw [hσ]
  simp [H,Nat.card_eq_fintype_card,Nat.mul_comm]

theorem halfContourRole_card_mid (hd : ∀ e : E, X.degree e = 2) :
    Nat.card (X.HalfContourRole r k i) = 2 * Nat.card (X.HalfMid r k i) := by
  classical
  let A := X.HalfMid r k i
  let B (e : A) := {f : F // X.incident e.1 f}
  let : Fintype A := Fintype.ofFinite _
  let : ∀ e : A, Fintype (B e) := fun e => Fintype.ofFinite _
  let : Fintype (Σ e : A,B e) := Fintype.ofFinite _
  have H (e : A) : Fintype.card (B e) = 2 := by
    have h' : Fintype.card (B e) = X.degree e.1 := Fintype.card_of_subtype _ (fun f => by simp)
    exact h'.trans (hd e.1)
  rw [Nat.card_congr (X.halfContourIncidentEquiv r k i)]
  change Nat.card (Σ e : A,B e) = 2 * Nat.card A
  rw [Nat.card_eq_fintype_card]
  have hσ : Fintype.card (Σ e : A,B e) = ∑ e : A,Fintype.card (B e) := by
    convert Fintype.card_sigma (α:=B) using 1
    simp only [← Nat.card_eq_fintype_card]
  rw [hσ]
  simp [H,Nat.card_eq_fintype_card,Nat.mul_comm]

include hc in
theorem halfAffected_card (hd : ∀ e : E, X.degree e = 2) :
    Nat.card (X.HalfAffected r k i) = Nat.card (X.HalfMid r k i) := by
  have h₁ := X.halfContourRole_card hc r k i
  have h₂ := X.halfContourRole_card_mid r k i hd
  omega

/-- Exactly the new midpoint and private-center vertices are incident
to the contour; no old vertex is touched. -/
noncomputable def halfContourTouchedEquiv (he : ∀ e : E, ∃ f : F, X.incident e f) :
    (X.HalfMid r k i ⊕ X.HalfAffected r k i) ≃ (X.halfFan r k i).SeamTouched (X.halfContour r k i) := by
  let p (v : X.HalfMid r k i ⊕ X.HalfAffected r k i) :
      (X.halfFan r k i).SeamTouched (X.halfContour r k i) := ⟨Sum.inr v,by
    rcases v with e|f
    · obtain ⟨f,j,hj⟩ := he e.1
      let f' : X.HalfAffected r k i := ⟨f,Or.inr ⟨j,hj ▸ e.2⟩⟩
      let j' : {t : Fin 3 // (X.boundary f'.1 t).1 ∈ X.halfSlabEdges r k i} := ⟨j,hj ▸ e.2⟩
      refine ⟨.inr (.inr ⟨f',.inr j'⟩),X.halfContour_radial_midpoint r k i f' j',true,?_⟩
      exact congrArg Sum.inr (congrArg Sum.inl (Subtype.ext hj))
    · obtain ⟨j,hj⟩ := f.2.resolve_left (by simp)
      exact ⟨.inr (.inr ⟨f,.inr ⟨j,hj⟩⟩),X.halfContour_radial_midpoint r k i f ⟨j,hj⟩,false,rfl⟩⟩
  apply Equiv.ofBijective p
  constructor
  · intro u v H
    exact Sum.inr.inj (congrArg Subtype.val H)
  · rintro ⟨v,e,he',b,hb⟩
    obtain ⟨f,j,rfl⟩ := he'
    cases b
    · refine ⟨.inr f,Subtype.ext ?_⟩
      exact hb
    · refine ⟨.inl ⟨(X.boundary f.1 j.1).1,j.2⟩,Subtype.ext ?_⟩
      exact hb

include hc in
theorem halfContour_edge_vertex_count (hd : ∀ e : E, X.degree e = 2)
    (he : ∀ e : E, ∃ f : F, X.incident e f) :
    Nat.card (X.halfContour r k i) =
      Nat.card ((X.halfFan r k i).SeamTouched (X.halfContour r k i)) := by
  rw [← Nat.card_congr (X.halfContourEquiv r k i),
    ← Nat.card_congr (X.halfContourTouchedEquiv r k i he),Nat.card_sum,
    X.halfContourRole_card_mid r k i hd,X.halfAffected_card hc r k i hd]
  omega


noncomputable local instance : Fintype (X.UnaffectedFace (X.halfSlabEdges r k i) ∅) :=
  Fintype.ofInjective (fun f : X.UnaffectedFace (X.halfSlabEdges r k i) ∅ => f.1) Subtype.val_injective
noncomputable local instance (f : X.HalfAffected r k i) :
    Fintype (X.FanRole (X.halfSlabEdges r k i) ∅ f) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.HalfFanV r k i) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.HalfFanE r k i) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.HalfFanF r k i) := Fintype.ofFinite _

include hc in
/-- The literal fan-normalized seam cut at half-integer BFS levels
preserves the actual original Euler characteristic. -/
theorem halfContour_cut_chi (hd : ∀ e : E, X.degree e = 2)
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)
    (hv : ∀ v : V, ∃ d : Dart E, X.start d = v)
    (hconn : ∀ d e : Dart E, X.start d = X.start e → X.linkSetoid.r d e) :
    ((X.halfFan r k i).seamCut (X.halfContour r k i)).normalizedChi = X.chi := by
  classical
  let Q := X.halfSlabEdges r k i
  let Y := X.halfFan r k i
  let C := X.halfContour r k i
  let : Fintype (X.HalfFanV r k i) := Fintype.ofFinite _
  let : Fintype (X.HalfFanE r k i) := Fintype.ofFinite _
  let : Fintype (X.HalfFanF r k i) := Fintype.ofFinite _
  have hdeg (e : X.HalfFanE r k i) : Y.degree e = 2 := by
    rcases e with e|(⟨e,b⟩|⟨f,p⟩)
    · exact (X.fan_boundary_degree Q ∅ _ e.1 rfl).trans (hd e.1)
    · exact (X.fan_boundary_degree Q ∅ _ e.1 rfl).trans (hd e.1)
    · exact X.fan_radial_degree Q ∅ f p
  have heY (e : X.HalfFanE r k i) : ∃ f, Y.incident e f := by
    obtain ⟨f,j,h⟩ := X.fan_every_edge Q ∅ he e
    exact ⟨f,j,h⟩
  have hv' (v : V) : ∃ e b, X.endpoint e b = v := by
    obtain ⟨⟨e,b⟩,h⟩ := hv v
    exact ⟨e,b,h⟩
  have hvY (v : X.HalfFanV r k i) : ∃ d : Dart (X.HalfFanE r k i), Y.start d = v := by
    obtain ⟨e,b,h⟩ := X.fan_every_vertex Q ∅ hv' v
    exact ⟨(e,b),h⟩
  have hconnY := X.fan_connected_germs Q ∅ hconn he
  have H := Y.closed_seamCut_normalizedChi_exact C hdeg heY hvY hconnY
  have hcnt := X.halfContour_edge_vertex_count hc r k i hd (fun e => by
    obtain ⟨f,j,h⟩ := he e
    exact ⟨f,j,h⟩)
  change (Y.seamCut C).normalizedChi = Y.chi + (Nat.card C : ℤ) - Nat.card (Y.SeamTouched C) at H
  change Nat.card C = Nat.card (Y.SeamTouched C) at hcnt
  rw [hcnt,add_sub_cancel_right] at H
  have hchi := X.fan_chi_preserved Q ∅
  have hEq : Y.chi = X.chi := by
    simpa only [chi,← Nat.card_eq_fintype_card] using hchi
  exact H.trans hEq

end TriComplex
end RandomThresholds
