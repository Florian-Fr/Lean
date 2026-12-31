import RandomThresholds.TopologyHalfFanLabels

/-! Exact normalized vertex names in a half-integer cut are the
actual original fan vertex and its actual incident slab label. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
open Classical
variable {V E F : Type} (X : TriComplex V E F) (hc : X.GraphConnected) (r : V) (k : ℕ) (i : Fin k)
variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F]

abbrev HalfCutE := (X.halfFan r k i).SeamSplitEdge (X.halfContour r k i)
abbrev HalfLabelVertex := Σ v : X.HalfFanV r k i,{s : ℕ // s ∈ X.halfFanVertexLevels r k i v}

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
noncomputable abbrev halfCut := (X.halfFan r k i).seamCut (X.halfContour r k i)
noncomputable local instance : Fintype (X.HalfCutE r k i) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.halfCut r k i).NormalVertex :=
  Fintype.ofSurjective (Quotient.mk (X.halfCut r k i).linkSetoid) Quotient.mk_surjective

variable (he : ∀ e : E, ∃ f j, (X.boundary f j).1 = e)

include he in
theorem halfCut_every_edge (e : X.HalfCutE r k i) :
    ∃ f j, ((X.halfCut r k i).boundary f j).1 = e := by
  rcases e with e|q
  · obtain ⟨f,j,hj⟩ := X.fan_every_edge (X.halfSlabEdges r k i) ∅ he e.1
    exact ⟨f,((X.halfFan r k i).seamCut_uncut_incident (X.halfContour r k i) e f).mpr ⟨j,hj⟩⟩
  · exact ⟨q.1.1,((X.halfFan r k i).seamCut_copy_incident (X.halfContour r k i) q q.1.1).mpr rfl⟩

theorem halfCut_incident_slab_eq (e : X.HalfCutE r k i) (f g : X.HalfFanF r k i)
    (hf : (X.halfCut r k i).incident e f) (hg : (X.halfCut r k i).incident e g) :
    X.halfFanFaceSlab r k i f = X.halfFanFaceSlab r k i g := by
  rcases e with e|q
  · exact X.halfFan_nonContour_incident_slab r k i e.1 e.2 f g
      (((X.halfFan r k i).seamCut_uncut_incident (X.halfContour r k i) e f).mp hf)
      (((X.halfFan r k i).seamCut_uncut_incident (X.halfContour r k i) e g).mp hg)
  · have hf' := ((X.halfFan r k i).seamCut_copy_incident (X.halfContour r k i) q f).mp hf
    have hg' := ((X.halfFan r k i).seamCut_copy_incident (X.halfContour r k i) q g).mp hg
    rw [hf',hg']

noncomputable def halfCutEdgeSlab (e : X.HalfCutE r k i) : ℕ :=
  X.halfFanFaceSlab r k i (Classical.choose (X.halfCut_every_edge r k i he e))

theorem halfCutEdgeSlab_incident (e : X.HalfCutE r k i) (f : X.HalfFanF r k i)
    (hf : (X.halfCut r k i).incident e f) :
    X.halfCutEdgeSlab r k i he e = X.halfFanFaceSlab r k i f :=
  X.halfCut_incident_slab_eq r k i e _ f (Classical.choose_spec (X.halfCut_every_edge r k i he e)) hf

theorem halfCutGermSlab_equiv (d e : Dart (X.HalfCutE r k i))
    (h : (X.halfCut r k i).linkSetoid.r d e) :
    X.halfCutEdgeSlab r k i he d.1 = X.halfCutEdgeSlab r k i he e.1 := by
  induction h with
  | rel d e h =>
    obtain ⟨f,j,rfl,rfl⟩ := h
    exact (X.halfCutEdgeSlab_incident r k i he _ f ⟨j,rfl⟩).trans
      (X.halfCutEdgeSlab_incident r k i he _ f ⟨j+1,rfl⟩).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

noncomputable def halfCutVertexSlab : (X.halfCut r k i).NormalVertex → ℕ :=
  Quotient.lift (fun d => X.halfCutEdgeSlab r k i he d.1)
    (fun d e h => X.halfCutGermSlab_equiv r k i he d e h)

theorem halfCutVertexSlab_corner (f : X.HalfFanF r k i) (j : Fin 3) :
    X.halfCutVertexSlab r k i he ((X.halfCut r k i).normalize.corner f j) =
      X.halfFanFaceSlab r k i f :=
  X.halfCutEdgeSlab_incident r k i he _ f ⟨j,rfl⟩

theorem halfCut_vertex_projection_corner (f : X.HalfFanF r k i) (j : Fin 3) :
    (X.halfCut r k i).normalProjection ((X.halfCut r k i).normalize.corner f j) =
      (X.halfFan r k i).corner f j := by
  change (X.halfCut r k i).corner f j = _
  simp [halfCut,corner,start,seamCut,seamBoundary,seamProjection_side]

include he in
theorem halfCut_vertex_is_corner (v : (X.halfCut r k i).NormalVertex) :
    ∃ f : X.HalfFanF r k i, ∃ j : Fin 3, (X.halfCut r k i).normalize.corner f j = v := by
  obtain ⟨⟨e,b⟩,rfl⟩ := Quotient.exists_rep v
  obtain ⟨f,j,hj⟩ := X.halfCut_every_edge r k i he e
  exact ⟨f,(X.halfCut r k i).normalize.endpoint_incident_is_corner e b f ⟨j,hj⟩⟩

theorem halfCutVertexSlab_mem (v : (X.halfCut r k i).NormalVertex) :
    X.halfCutVertexSlab r k i he v ∈
      X.halfFanVertexLevels r k i ((X.halfCut r k i).normalProjection v) := by
  obtain ⟨f,j,rfl⟩ := X.halfCut_vertex_is_corner r k i he v
  rw [X.halfCutVertexSlab_corner r k i he,X.halfCut_vertex_projection_corner]
  exact X.halfFan_label_mem r k i f j

noncomputable def halfCutVertexMap (v : (X.halfCut r k i).NormalVertex) : X.HalfLabelVertex r k i :=
  ⟨(X.halfCut r k i).normalProjection v,
    ⟨X.halfCutVertexSlab r k i he v,X.halfCutVertexSlab_mem r k i he v⟩⟩

theorem halfCutVertexMap_surjective (hv : ∀ v : V, ∃ e b, X.endpoint e b = v) :
    Function.Surjective (X.halfCutVertexMap r k i he) := by
  rintro ⟨v,s,hs⟩
  obtain ⟨f,j,hv',hs'⟩ := X.halfFan_label_exists r k i he hv v s hs
  refine ⟨(X.halfCut r k i).normalize.corner f j,?_⟩
  have h₁ : (X.halfCutVertexMap r k i he ((X.halfCut r k i).normalize.corner f j)).1 = v :=
    (X.halfCut_vertex_projection_corner r k i f j).trans hv'
  have h₂ : (X.halfCutVertexMap r k i he ((X.halfCut r k i).normalize.corner f j)).2.1 = s :=
    (X.halfCutVertexSlab_corner r k i he f j).trans hs'
  apply Sigma.ext h₁
  exact (Subtype.heq_iff_coe_eq (fun t => by rw [h₁])).mpr h₂

include hc in
theorem halfLabelVertex_card :
    Nat.card (X.HalfLabelVertex r k i) =
      Nat.card V + 2*(Nat.card (X.HalfMid r k i)+Nat.card (X.HalfAffected r k i)) := by
  classical
  let A := X.HalfFanV r k i
  let B (v : A) := {s : ℕ // s ∈ X.halfFanVertexLevels r k i v}
  let : ∀ v : A, Fintype (B v) := fun v => Fintype.ofFinset _ (fun _ => Iff.rfl)
  let : Fintype (Σ v : A,B v) := Fintype.ofFinite _
  have hσ : Fintype.card (Σ v : A,B v) = ∑ v : A,Fintype.card (B v) := by
    convert Fintype.card_sigma (α:=B) using 1
    simp only [← Nat.card_eq_fintype_card]
  have H (v : A) : Fintype.card (B v) = (X.halfFanVertexLevels r k i v).card :=
    Fintype.card_of_subtype _ (fun _ => Iff.rfl)
  change Nat.card (Σ v : A,B v) = _
  rw [Nat.card_eq_fintype_card,hσ]
  simp only [H]
  have hsum : (∑ v : A, (X.halfFanVertexLevels r k i v).card) =
      Nat.card V + 2*(Nat.card (X.HalfMid r k i)+Nat.card (X.HalfAffected r k i)) := by
    -- Fintype instances may differ; explicitly reindex by the literal sum.
    let e : A ≃ (V ⊕ (X.HalfMid r k i ⊕ X.HalfAffected r k i)) := Equiv.refl _
    calc
      _ = ∑ v : V ⊕ (X.HalfMid r k i ⊕ X.HalfAffected r k i),
          (X.halfFanVertexLevels r k i (e.symm v)).card := Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = _ := by
        rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
        have h₁ (v : V) : (X.halfFanVertexLevels r k i (.inl v)).card = 1 := by simp [halfFanVertexLevels]
        change (∑ v : V, (X.halfFanVertexLevels r k i (.inl v)).card) +
          ((∑ e : X.HalfMid r k i, (X.halfFanVertexLevels r k i (.inr (.inl e))).card) +
          (∑ f : X.HalfAffected r k i, (X.halfFanVertexLevels r k i (.inr (.inr f))).card)) = _
        simp only [h₁,X.halfMid_labels_card r k i,
          X.halfAffected_labels_card hc r k i,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,mul_one]
        simp only [← Nat.card_eq_fintype_card]
        simp [Nat.mul_comm,Nat.mul_add,Nat.cast_id]
  exact hsum


include hc in
theorem halfCutVertexMap_bijective (hd : ∀ e : E, X.degree e = 2)
    (hv : ∀ v : V, ∃ e b, X.endpoint e b = v)
    (hconn : ∀ d e : Dart E, X.start d = X.start e → X.linkSetoid.r d e) :
    Function.Bijective (X.halfCutVertexMap r k i he) := by
  classical
  let Q := X.halfSlabEdges r k i
  let Y := X.halfFan r k i
  let C := X.halfContour r k i
  let Z := X.halfCut r k i
  have hv' (v : V) : ∃ d : Dart E, X.start d = v := by
    obtain ⟨e,b,h⟩ := hv v
    exact ⟨(e,b),h⟩
  have hdeg (e : X.HalfFanE r k i) : Y.degree e = 2 := by
    rcases e with e|(⟨e,b⟩|⟨f,p⟩)
    · exact (X.fan_boundary_degree Q ∅ _ e.1 rfl).trans (hd e.1)
    · exact (X.fan_boundary_degree Q ∅ _ e.1 rfl).trans (hd e.1)
    · exact X.fan_radial_degree Q ∅ f p
  have hE := Y.closed_seamCut_edge_count C hdeg
  have hχ := X.halfContour_cut_chi hc r k i hd he hv' hconn
  have hχ' := X.fan_chi_preserved Q ∅
  change (Nat.card Z.NormalVertex : ℤ) - Nat.card (X.HalfCutE r k i)+Nat.card (X.HalfFanF r k i) =
    X.chi at hχ
  have hvcount : Nat.card Z.NormalVertex = Nat.card (X.HalfFanV r k i) + Nat.card C := by
    unfold chi at hχ
    simp only [← Nat.card_eq_fintype_card] at hχ
    change (Nat.card (X.HalfFanV r k i) : ℤ) - Nat.card (X.HalfFanE r k i) +
      Nat.card (X.HalfFanF r k i) = (Nat.card V : ℤ) - Nat.card E + Nat.card F at hχ'
    change Nat.card (X.HalfCutE r k i) = Nat.card (X.HalfFanE r k i)+Nat.card C at hE
    omega
  have hC := Nat.card_congr (X.halfContourEquiv r k i)
  have hC' := X.halfContourRole_card_mid r k i hd
  have hA := X.halfAffected_card hc r k i hd
  have hFan := X.fan_vertex_count Q (∅ : Set F)
  have hLabel := X.halfLabelVertex_card hc r k i
  change Nat.card (X.HalfFanV r k i) = Nat.card V + Nat.card (X.HalfMid r k i)+Nat.card (X.HalfAffected r k i) at hFan
  have hCard : Nat.card Z.NormalVertex = Nat.card (X.HalfLabelVertex r k i) := by
    change Nat.card (X.HalfContourRole r k i) = Nat.card C at hC
    omega
  let : Fintype (X.HalfLabelVertex r k i) := Fintype.ofFinite _
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  exact ⟨X.halfCutVertexMap_surjective r k i he hv,by simpa only [← Nat.card_eq_fintype_card] using hCard⟩

end TriComplex
end RandomThresholds
