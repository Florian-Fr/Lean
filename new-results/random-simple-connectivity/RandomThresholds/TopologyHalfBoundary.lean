import RandomThresholds.TopologyHalfContourLabels

/-! The genuine cut boundary carries two copies of the contour:
a lower and an upper copy, distinguished by actual adjacent slab level. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
open Classical

/-- In a two-element level set the upper choice is the larger level. -/
noncomputable def upperLevel (A : Finset ℕ) (s : ℕ) : Bool :=
  decide (∃ t ∈ A, t < s)

theorem upperLevel_two_exists_unique (A : Finset ℕ) (hA : A.card=2) (b : Bool) :
    ∃! s, s∈A ∧ upperLevel A s = b := by
  classical
  obtain ⟨a,c,hne,rfl⟩ := Finset.card_eq_two.mp hA
  wlog hlt : a<c generalizing a c
  · have h' : c<a := by omega
    have H := this c a hne.symm (Finset.card_pair hne.symm) h'
    rw [Finset.pair_comm] at H
    exact H
  have ha : upperLevel {a,c} a = false := by
    unfold upperLevel
    apply decide_eq_false
    rintro ⟨t,ht,h⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl <;> omega
  have hc : upperLevel {a,c} c = true := by
    unfold upperLevel
    exact decide_eq_true ⟨a,by simp,hlt⟩
  cases b
  · refine ⟨a,⟨by simp,ha⟩,?_⟩
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht.1 with rfl|rfl
    · rfl
    · rw [hc] at ht
      cases ht.2
  · refine ⟨c,⟨by simp,hc⟩,?_⟩
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht.1 with rfl|rfl
    · rw [ha] at ht
      cases ht.2
    · rfl

theorem upperLevel_two_injective {A : Finset ℕ} (hA : A.card=2) {a b : ℕ}
    (ha : a∈A) (hb : b∈A) (h : upperLevel A a = upperLevel A b) : a=b := by
  obtain ⟨s,hs,hu⟩ := upperLevel_two_exists_unique A hA (upperLevel A b)
  exact (hu a ⟨ha,h⟩).trans (hu b ⟨hb,rfl⟩).symm

variable {V E F : Type} (X : TriComplex V E F) (hc : X.GraphConnected) (r : V) (k : ℕ) (i : Fin k)
variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F]

noncomputable local instance : Fintype (X.HalfAffected r k i) :=
  Fintype.ofInjective (fun f : X.HalfAffected r k i => f.1) Subtype.val_injective
noncomputable local instance : Fintype (X.UnaffectedFace (X.halfSlabEdges r k i) ∅) :=
  Fintype.ofInjective (fun f : X.UnaffectedFace (X.halfSlabEdges r k i) ∅ => f.1) Subtype.val_injective
noncomputable local instance (f : X.HalfAffected r k i) :
    Fintype (X.FanRole (X.halfSlabEdges r k i) ∅ f) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.HalfMid r k i) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.HalfFanV r k i) := instFintypeSum _ _
noncomputable local instance : Fintype (X.HalfFanE r k i) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.HalfFanF r k i) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.HalfCutE r k i) := Fintype.ofFinite _

variable (hd : ∀ e : E, X.degree e = 2)
variable (he : ∀ e : E, ∃ f j, (X.boundary f j).1 = e)

include hd in
theorem halfFan_closed_degree (e : X.HalfFanE r k i) : (X.halfFan r k i).degree e = 2 := by
  classical
  let Q := X.halfSlabEdges r k i
  rcases e with e|(⟨e,b⟩|⟨f,p⟩)
  · exact (X.fan_boundary_degree Q ∅ _ e.1 rfl).trans (hd e.1)
  · exact (X.fan_boundary_degree Q ∅ _ e.1 rfl).trans (hd e.1)
  · exact X.fan_radial_degree Q ∅ f p

abbrev HalfBoundaryEdge := (X.halfCut r k i).normalize.BoundaryEdge
abbrev HalfBoundaryVertex := (X.halfCut r k i).normalize.BoundaryVertex
abbrev HalfTouched := (X.halfFan r k i).SeamTouched (X.halfContour r k i)

include hd in
theorem halfBoundaryEdge_is_copy (e : X.HalfBoundaryEdge r k i) :
    ∃ q : (X.halfFan r k i).SeamSideCopy (X.halfContour r k i), e.1 = .inr q := by
  rcases e with ⟨e,h⟩
  rcases e with e|q
  · change (X.halfCut r k i).degree (Sum.inl e) = 1 at h
    rw [(X.halfFan r k i).seamCut_uncut_degree] at h
    have H := X.halfFan_closed_degree r k i hd e.1
    omega
  · exact ⟨q,rfl⟩

noncomputable def halfBoundaryEdgeProjection (e : X.HalfBoundaryEdge r k i) :
    X.halfContour r k i :=
  ⟨(X.halfFan r k i).seamProjection (X.halfContour r k i) e.1,by
    obtain ⟨q,hq⟩ := X.halfBoundaryEdge_is_copy r k i hd e
    rw [hq]
    exact q.2⟩

noncomputable def halfBoundaryVertexProjection (v : X.HalfBoundaryVertex r k i) :
    X.HalfTouched r k i :=
  ⟨(X.halfCut r k i).normalProjection v.1,by
    obtain ⟨e,b,h⟩ := v.2
    exact ⟨(X.halfBoundaryEdgeProjection r k i hd e).1,
      (X.halfBoundaryEdgeProjection r k i hd e).2,b,
      congrArg (X.halfCut r k i).normalProjection h⟩⟩

theorem halfBoundaryEdgeLevel_mem (e : X.HalfBoundaryEdge r k i) :
    X.halfCutEdgeSlab r k i he e.1 ∈ X.halfFanVertexLevels r k i
      ((X.halfFan r k i).endpoint (X.halfBoundaryEdgeProjection r k i hd e).1 true) := by
  obtain ⟨q,hq⟩ := X.halfBoundaryEdge_is_copy r k i hd e
  have H : X.halfCutEdgeSlab r k i he e.1 = X.halfFanFaceSlab r k i q.1.1 := by
    rw [hq]
    exact X.halfCutEdgeSlab_incident r k i he _ _ (((X.halfFan r k i).seamCut_copy_incident _ q _).mpr rfl)
  rw [H]
  have hf : (X.halfFan r k i).incident (X.halfBoundaryEdgeProjection r k i hd e).1 q.1.1 := by
    change (X.halfFan r k i).incident ((X.halfFan r k i).seamProjection _ e.1) q.1.1
    rw [hq]
    exact ⟨q.1.2,rfl⟩
  obtain ⟨j,hj⟩ := (X.halfFan r k i).endpoint_incident_is_corner _ true _ hf
  rw [← hj]
  exact X.halfFan_label_mem r k i q.1.1 j

noncomputable def halfBoundaryEdgeSide (e : X.HalfBoundaryEdge r k i) : Bool :=
  upperLevel (X.halfFanVertexLevels r k i ((X.halfFan r k i).endpoint (X.halfBoundaryEdgeProjection r k i hd e).1 true))
    (X.halfCutEdgeSlab r k i he e.1)

noncomputable def halfBoundaryVertexSide (v : X.HalfBoundaryVertex r k i) : Bool :=
  upperLevel (X.halfFanVertexLevels r k i ((X.halfCut r k i).normalProjection v.1))
    (X.halfCutVertexSlab r k i he v.1)

include hc in
theorem halfTouched_levels_card (v : X.HalfTouched r k i) :
    (X.halfFanVertexLevels r k i v.1).card = 2 := by
  obtain ⟨e,he,b,hb⟩ := v.2
  obtain ⟨f,p,rfl⟩ := he
  rw [← hb]
  cases b
  · exact X.halfAffected_labels_card hc r k i f
  · exact X.halfMid_labels_card r k i ⟨(X.boundary f.1 p.1).1,p.2⟩

include hc in
theorem halfBoundaryEdgeSide_endpoint (e : X.HalfBoundaryEdge r k i) (b : Bool) :
    X.halfBoundaryVertexSide r k i he ((X.halfCut r k i).normalize.boundaryEndpoint e b) =
      X.halfBoundaryEdgeSide r k i hd he e := by
  change upperLevel (X.halfFanVertexLevels r k i ((X.halfFan r k i).endpoint
      (X.halfBoundaryEdgeProjection r k i hd e).1 b)) (X.halfCutEdgeSlab r k i he e.1) =
    upperLevel (X.halfFanVertexLevels r k i ((X.halfFan r k i).endpoint
      (X.halfBoundaryEdgeProjection r k i hd e).1 true)) (X.halfCutEdgeSlab r k i he e.1)
  cases b
  · rw [X.halfContour_endpoint_levels hc r k i _ (X.halfBoundaryEdgeProjection r k i hd e).2]
  · rfl


noncomputable def halfContourEndpoint (e : X.halfContour r k i) (b : Bool) : X.HalfTouched r k i :=
  ⟨(X.halfFan r k i).endpoint e.1 b,e.1,e.2,b,rfl⟩

noncomputable def halfBoundaryEdgeMap (e : X.HalfBoundaryEdge r k i) :
    X.halfContour r k i × Bool :=
  (X.halfBoundaryEdgeProjection r k i hd e,X.halfBoundaryEdgeSide r k i hd he e)

noncomputable def halfBoundaryVertexMap (v : X.HalfBoundaryVertex r k i) :
    X.HalfTouched r k i × Bool :=
  (X.halfBoundaryVertexProjection r k i hd v,X.halfBoundaryVertexSide r k i he v)

include hc in
theorem halfBoundaryEdgeMap_bijective :
    Function.Bijective (X.halfBoundaryEdgeMap r k i hd he) := by
  classical
  constructor
  · intro a b H
    have Hp := congrArg Prod.fst H
    have Hs := congrArg Prod.snd H
    change X.halfBoundaryEdgeProjection r k i hd a = X.halfBoundaryEdgeProjection r k i hd b at Hp
    change X.halfBoundaryEdgeSide r k i hd he a = X.halfBoundaryEdgeSide r k i hd he b at Hs
    have hma := X.halfBoundaryEdgeLevel_mem r k i hd he a
    have hmb := X.halfBoundaryEdgeLevel_mem r k i hd he b
    unfold halfBoundaryEdgeSide at Hs
    rw [Hp] at Hs hma
    have hlabels := X.halfTouched_levels_card hc r k i
      (X.halfContourEndpoint r k i (X.halfBoundaryEdgeProjection r k i hd b) true)
    have Hlevel := upperLevel_two_injective hlabels hma hmb Hs
    obtain ⟨qa,ha⟩ := X.halfBoundaryEdge_is_copy r k i hd a
    obtain ⟨qb,hb⟩ := X.halfBoundaryEdge_is_copy r k i hd b
    have heq : (X.halfFan r k i).seamProjection (X.halfContour r k i) a.1 =
        (X.halfFan r k i).seamProjection (X.halfContour r k i) b.1 := congrArg Subtype.val Hp
    have ha' : X.halfCutEdgeSlab r k i he a.1 = X.halfFanFaceSlab r k i qa.1.1 := by
      rw [ha]
      exact X.halfCutEdgeSlab_incident r k i he _ _
        (((X.halfFan r k i).seamCut_copy_incident _ qa _).mpr rfl)
    have hb' : X.halfCutEdgeSlab r k i he b.1 = X.halfFanFaceSlab r k i qb.1.1 := by
      rw [hb]
      exact X.halfCutEdgeSlab_incident r k i he _ _
        (((X.halfFan r k i).seamCut_copy_incident _ qb _).mpr rfl)
    let e := X.halfBoundaryEdgeProjection r k i hd b
    have hai : (X.halfFan r k i).incident e.1 qa.1.1 := by
      change (X.halfFan r k i).incident ((X.halfFan r k i).seamProjection _ b.1) _
      rw [← heq,ha]
      exact ⟨qa.1.2,rfl⟩
    have hbi : (X.halfFan r k i).incident e.1 qb.1.1 := by
      change (X.halfFan r k i).incident ((X.halfFan r k i).seamProjection _ b.1) _
      rw [hb]
      exact ⟨qb.1.2,rfl⟩
    obtain ⟨f,hf,hu⟩ := X.halfContour_incident_label_unique r k i e.1 e.2 _ hmb
    have hfa := hu qa.1.1 ⟨hai,ha'.symm.trans Hlevel⟩
    have hfb := hu qb.1.1 ⟨hbi,hb'.symm⟩
    have hff := hfa.trans hfb.symm
    rw [ha,hb] at heq
    have hq : qa=qb := by
      apply Subtype.ext
      apply Prod.ext
      · exact hff
      · apply (X.halfFan r k i).edge_inj qa.1.1
        rw [hff]
        change ((X.halfFan r k i).boundary qa.1.1 qa.1.2).1 = ((X.halfFan r k i).boundary qb.1.1 qb.1.2).1 at heq
        rw [hff] at heq
        exact heq
    apply Subtype.ext
    rw [ha,hb,hq]
  · rintro ⟨e,b⟩
    have hlabels := X.halfTouched_levels_card hc r k i (X.halfContourEndpoint r k i e true)
    obtain ⟨s,⟨hs,hb⟩,_⟩ := upperLevel_two_exists_unique _ hlabels b
    obtain ⟨f,⟨hf,hslab⟩,_⟩ := X.halfContour_incident_label_unique r k i e.1 e.2 s hs
    obtain ⟨j,hj⟩ := hf
    let q : (X.halfFan r k i).SeamSideCopy (X.halfContour r k i) := ⟨(f,j),hj ▸ e.2⟩
    let a : X.HalfBoundaryEdge r k i :=
      ⟨.inr q,(X.halfFan r k i).seamCut_copy_degree _ q⟩
    have hp : X.halfBoundaryEdgeProjection r k i hd a = e := Subtype.ext hj
    have hlev : X.halfCutEdgeSlab r k i he a.1 = s :=
      (X.halfCutEdgeSlab_incident r k i he _ f
        (((X.halfFan r k i).seamCut_copy_incident _ q f).mpr rfl)).trans hslab
    refine ⟨a,Prod.ext hp ?_⟩
    change X.halfBoundaryEdgeSide r k i hd he a = b
    unfold halfBoundaryEdgeSide
    rw [hp,hlev]
    exact hb

include hc in
theorem halfBoundaryVertexMap_endpoint (e : X.HalfBoundaryEdge r k i) (b : Bool) :
    X.halfBoundaryVertexMap r k i hd he ((X.halfCut r k i).normalize.boundaryEndpoint e b) =
      (X.halfContourEndpoint r k i (X.halfBoundaryEdgeMap r k i hd he e).1 b,
        (X.halfBoundaryEdgeMap r k i hd he e).2) :=
  Prod.ext (Subtype.ext rfl) (X.halfBoundaryEdgeSide_endpoint hc r k i hd he e b)

include hc in
theorem halfBoundaryVertexMap_bijective (hv : ∀ v : V, ∃ e b, X.endpoint e b = v)
    (hconn : ∀ d e : Dart E, X.start d = X.start e → X.linkSetoid.r d e) :
    Function.Bijective (X.halfBoundaryVertexMap r k i hd he) := by
  classical
  constructor
  · intro a b H
    have hp := congrArg (fun q : X.HalfTouched r k i × Bool => q.1.1) H
    have hb := congrArg Prod.snd H
    change (X.halfCut r k i).normalProjection a.1 = (X.halfCut r k i).normalProjection b.1 at hp
    change X.halfBoundaryVertexSide r k i he a = X.halfBoundaryVertexSide r k i he b at hb
    have ha := X.halfCutVertexSlab_mem r k i he a.1
    have hb' := X.halfCutVertexSlab_mem r k i he b.1
    unfold halfBoundaryVertexSide at hb
    rw [hp] at hb ha
    have hlabels := X.halfTouched_levels_card hc r k i (X.halfBoundaryVertexProjection r k i hd b)
    have hs := upperLevel_two_injective hlabels ha hb' hb
    apply Subtype.ext
    apply (X.halfCutVertexMap_bijective hc r k i he hd hv hconn).1
    apply Sigma.ext hp
    exact (Subtype.heq_iff_coe_eq (fun t => by
      change t ∈ X.halfFanVertexLevels r k i ((X.halfCut r k i).normalProjection a.1) ↔
        t ∈ X.halfFanVertexLevels r k i ((X.halfCut r k i).normalProjection b.1)
      rw [hp])).mpr hs
  · rintro ⟨v,b⟩
    obtain ⟨e,he',c,hc'⟩ := v.2
    let e' : X.halfContour r k i := ⟨e,he'⟩
    obtain ⟨a,ha⟩ := (X.halfBoundaryEdgeMap_bijective hc r k i hd he).2 (e',b)
    refine ⟨(X.halfCut r k i).normalize.boundaryEndpoint a c,?_⟩
    rw [X.halfBoundaryVertexMap_endpoint hc r k i hd he,ha]
    exact Prod.ext (Subtype.ext hc') rfl


/-- Original genuine contour graph (no added face relations). -/
noncomputable def halfContourGraph : TriComplex (X.HalfTouched r k i) (X.halfContour r k i) PEmpty.{1} where
  endpoint := X.halfContourEndpoint r k i
  endpoint_ne e h := (X.halfFan r k i).endpoint_ne e.1 (congrArg Subtype.val h)
  boundary f := PEmpty.elim f
  cyclic f := PEmpty.elim f
  edge_inj f := PEmpty.elim f
  corner_inj f := PEmpty.elim f

include hc in
theorem halfBoundaryAdj_iff (hv : ∀ v : V, ∃ e b, X.endpoint e b = v)
    (hconn : ∀ d e : Dart E, X.start d = X.start e → X.linkSetoid.r d e)
    (v w : X.HalfBoundaryVertex r k i) :
    (X.halfCut r k i).normalize.boundaryAdj v w ↔
      (X.halfContourGraph r k i).graphAdj
        (X.halfBoundaryVertexMap r k i hd he v).1 (X.halfBoundaryVertexMap r k i hd he w).1 ∧
      (X.halfBoundaryVertexMap r k i hd he v).2 = (X.halfBoundaryVertexMap r k i hd he w).2 := by
  constructor
  · rintro ⟨e,rfl,rfl⟩
    rw [X.halfBoundaryVertexMap_endpoint hc r k i hd he e false,
      X.halfBoundaryVertexMap_endpoint hc r k i hd he e true]
    exact ⟨⟨(X.halfBoundaryEdgeMap r k i hd he e).1,rfl,rfl⟩,rfl⟩
  · rintro ⟨⟨e,he₀,he₁⟩,hs⟩
    let b := (X.halfBoundaryVertexMap r k i hd he v).2
    obtain ⟨a,ha⟩ := (X.halfBoundaryEdgeMap_bijective hc r k i hd he).2 (e,b)
    have hinj := (X.halfBoundaryVertexMap_bijective hc r k i hd he hv hconn).1
    refine ⟨a,hinj ?_,hinj ?_⟩
    · rw [X.halfBoundaryVertexMap_endpoint hc r k i hd he a false,ha]
      exact Prod.ext he₀.symm rfl
    · rw [X.halfBoundaryVertexMap_endpoint hc r k i hd he a true,ha]
      exact Prod.ext he₁.symm hs.symm

include hc in
theorem halfBoundarySetoid_iff (hv : ∀ v : V, ∃ e b, X.endpoint e b = v)
    (hconn : ∀ d e : Dart E, X.start d = X.start e → X.linkSetoid.r d e)
    (v w : X.HalfBoundaryVertex r k i) :
    (X.halfCut r k i).normalize.boundarySetoid.r v w ↔
      (X.halfContourGraph r k i).graphSetoid.r
        (X.halfBoundaryVertexMap r k i hd he v).1 (X.halfBoundaryVertexMap r k i hd he w).1 ∧
      (X.halfBoundaryVertexMap r k i hd he v).2 = (X.halfBoundaryVertexMap r k i hd he w).2 := by
  classical
  let M := X.halfBoundaryVertexMap r k i hd he
  let G := X.halfContourGraph r k i
  let N := (X.halfCut r k i).normalize
  constructor
  · intro h
    induction h with
    | rel v w h =>
      obtain ⟨h₀,h₁⟩ := (X.halfBoundaryAdj_iff hc r k i hd he hv hconn v w).mp h
      exact ⟨.rel _ _ h₀,h₁⟩
    | refl => exact ⟨.refl _,rfl⟩
    | symm _ _ _ ih => exact ⟨.symm _ _ ih.1,ih.2.symm⟩
    | trans _ _ _ _ _ ih₁ ih₂ => exact ⟨.trans _ _ _ ih₁.1 ih₂.1,ih₁.2.trans ih₂.2⟩
  · rintro ⟨h,hs⟩
    let P := Equiv.ofBijective M (X.halfBoundaryVertexMap_bijective hc r k i hd he hv hconn)
    let b := (M v).2
    have H (a c : X.HalfTouched r k i) (h : G.graphSetoid.r a c) :
        N.boundarySetoid.r (P.symm (a,b)) (P.symm (c,b)) := by
      induction h with
      | rel a c h =>
        apply Relation.EqvGen.rel
        apply (X.halfBoundaryAdj_iff hc r k i hd he hv hconn _ _).mpr
        change G.graphAdj (P (P.symm (a,b))).1 (P (P.symm (c,b))).1 ∧
          (P (P.symm (a,b))).2 = (P (P.symm (c,b))).2
        rw [P.apply_symm_apply,P.apply_symm_apply]
        exact ⟨h,rfl⟩
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
    have hv' : P.symm ((M v).1,b)=v := P.symm_apply_apply v
    have hw' : P.symm ((M w).1,b)=w := by
      change b = (M w).2 at hs
      unfold b at hs
      rw [show b=(M w).2 from hs]
      exact P.symm_apply_apply w
    have HH := H (M v).1 (M w).1 h
    rw [hv',hw'] at HH
    exact HH

/-- Every genuine boundary component is exactly an original contour
component and a choice of lower/upper side. This is an actual quotient
equivalence, not a count assumed from the picture. -/
noncomputable def halfBoundaryComponentEquiv
    (hv : ∀ v : V, ∃ e b, X.endpoint e b = v)
    (hconn : ∀ d e : Dart E, X.start d = X.start e → X.linkSetoid.r d e) :
    (X.halfCut r k i).normalize.BoundaryComponent ≃
      (X.halfContourGraph r k i).GraphClass × Bool := by
  classical
  let G := X.halfContourGraph r k i
  let M := X.halfBoundaryVertexMap r k i hd he
  let N := (X.halfCut r k i).normalize
  let p : N.BoundaryComponent → G.GraphClass × Bool :=
    Quotient.lift (fun v => (G.graphClass (M v).1,(M v).2)) (by
      intro v w h
      obtain ⟨hr,hs⟩ := (X.halfBoundarySetoid_iff hc r k i hd he hv hconn v w).mp h
      exact Prod.ext (Quotient.sound hr) hs)
  apply Equiv.ofBijective p
  constructor
  · intro a b H
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    apply Quotient.sound
    exact (X.halfBoundarySetoid_iff hc r k i hd he hv hconn _ _).mpr
      ⟨Quotient.exact (congrArg (fun q : G.GraphClass × Bool => q.1) H),congrArg (fun q : G.GraphClass × Bool => q.2) H⟩
  · rintro ⟨c,b⟩
    obtain ⟨v,rfl⟩ := Quotient.exists_rep c
    obtain ⟨w,hw⟩ := (X.halfBoundaryVertexMap_bijective hc r k i hd he hv hconn).2 (v,b)
    refine ⟨N.component w,?_⟩
    change (G.graphClass (M w).1,(M w).2) = (G.graphClass v,b)
    rw [show M w=(v,b) from hw]

end TriComplex
end RandomThresholds
