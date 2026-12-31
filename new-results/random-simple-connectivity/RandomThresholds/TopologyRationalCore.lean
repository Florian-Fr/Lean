import RandomThresholds.TopologyRationalH1

/-! Genuine rational minimal two-cycle core: closure, dual connectivity,
rank one, and redundancy under either sharp density model. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]

/-- All nonzero two-cycles of the actual pure support have full support. -/
def IsMinimalRationalCore : Prop :=
  (∃ x : (X.boundary2 (K:=ℚ)).ker, x ≠ 0) ∧
  ∀ x : (X.boundary2 (K:=ℚ)).ker, x ≠ 0 → ∀ f, x.1 f ≠ 0

theorem minimal_core_rank_one (h : X.IsMinimalRationalCore) :
    Module.finrank ℚ (X.boundary2 (K:=ℚ)).ker = 1 := by
  obtain ⟨w,hw⟩ := h.1
  exact relative_cycle_finrank (X.boundary2 (K:=ℚ))
    (LinearMap.id : (X.boundary2 (K:=ℚ)).ker →ₗ[ℚ] _) w hw (h.2 w hw)
      (fun z ⟨i,hi⟩ => by by_contra hn; exact h.2 z hn i hi)

theorem minimal_core_closed (h : X.IsMinimalRationalCore)
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e) :
    ∀ e : E, 2 ≤ X.degree e := by
  classical
  obtain ⟨w,hw⟩ := h.1
  intro e
  have hp : 0 < X.degreeIn Finset.univ e := by
    obtain ⟨f,i,hi⟩ := he e
    exact Finset.card_pos.mpr ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hi⟩⟩
  exact X.degreeIn_ge_two_of_boundary_zero Finset.univ w.1
    (fun f => ⟨fun _ => h.2 w hw f,fun _ => Finset.mem_univ _⟩) hp
    (congrFun (LinearMap.mem_ker.mp w.2) e)

theorem minimal_core_dualConnected (h : X.IsMinimalRationalCore)
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e) : X.DualConnected := by
  classical
  obtain ⟨w,hw⟩ := h.1
  have hne : Nonempty F := by
    by_contra hn
    let : IsEmpty F := not_nonempty_iff.mp hn
    apply hw
    apply Subtype.ext
    funext f
    exact isEmptyElim f
  refine ⟨hne,?_⟩
  intro f g
  by_contra hn
  let q (j : F) : ℚ := if X.faceClass j = X.faceClass f then w.1 j else 0
  have hz : X.boundary2 q = 0 := by
    funext e
    obtain ⟨j,i,hi⟩ := he e
    by_cases h' : X.faceClass j = X.faceClass f
    · have H : X.boundary2 q e = X.boundary2 w.1 e := by
        change (∑ k : F, q k • X.faceChain k) e = (∑ k : F, w.1 k • X.faceChain k) e
        rw [Finset.sum_apply,Finset.sum_apply]
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : X.incident e k
        · have hc : X.faceClass k = X.faceClass f := (X.faceClass_adj e hk ⟨i,hi⟩).trans h'
          simp [q,hc]
        · simp only [Pi.smul_apply,(X.faceChain_apply_eq_zero_iff k e).mpr hk,smul_zero]
      exact H.trans (congrFun (LinearMap.mem_ker.mp w.2) e)
    · change (∑ k : F, q k • X.faceChain k) e = 0
      rw [Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : X.incident e k
      · have hc : X.faceClass k ≠ X.faceClass f :=
          fun hc => h' ((X.faceClass_adj e ⟨i,hi⟩ hk).trans hc)
        simp [q,hc]
      · simp only [Pi.smul_apply,(X.faceChain_apply_eq_zero_iff k e).mpr hk,smul_zero]
  let z : (X.boundary2 (K:=ℚ)).ker := ⟨q,LinearMap.mem_ker.mpr hz⟩
  have hz' : z ≠ 0 := by
    intro hzero
    have H := congrArg (fun z : (X.boundary2 (K:=ℚ)).ker => z.1 f) hzero
    apply h.2 w hw f
    simpa [z,q] using H
  have hg : X.faceClass g ≠ X.faceClass f := fun h => hn (Quotient.exact h.symm)
  apply h.2 z hz' g
  simp [z,q,hg]

theorem minimal_core_chi_le_two (h : X.IsMinimalRationalCore)
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)
    (hv : ∀ v : V, ∃ e b, X.endpoint e b = v) :
    X.chi ≤ 2 := by
  classical
  have hdual := X.minimal_core_dualConnected h he
  have hg := X.graphConnected_of_dual he hv hdual
  have : Nonempty V := ⟨X.corner (Classical.choice hdual.1) 0⟩
  have h₁ := LinearMap.finrank_range_add_finrank_ker (X.boundary1 (K:=ℚ))
  have h₂ := LinearMap.finrank_range_add_finrank_ker (X.boundary2 (K:=ℚ))
  have hr : (X.boundary2 (K:=ℚ)).range ≤ (X.boundary1 (K:=ℚ)).ker := by
    rintro y ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (X.boundary1_boundary2 x)
  have hm := Submodule.finrank_mono hr
  rw [Module.finrank_fintype_fun_eq_card] at h₁ h₂
  rw [X.minimal_core_rank_one h] at h₂
  have hv' := X.boundary1_rank_lower (K:=ℚ) hg
  simp only [chi]
  omega

section Normalize
variable [Fintype X.NormalVertex] [DecidableEq X.NormalVertex]

theorem minimal_core_normalize (h : X.IsMinimalRationalCore) :
    X.normalize.IsMinimalRationalCore := h

/-- A normalized rational minimal core of Euler characteristic one cannot
be a closed degree-two sheet: the actual RP² fundamental group has
exponent two, forcing its rational cellular H2 to vanish. -/
theorem minimal_core_not_chi_one_degree_two (h : X.IsMinimalRationalCore)
    (hd : ∀ e : E, X.degree e = 2) (hc : X.DualConnected)
    (hχ : X.normalize.chi = 1) : False := by
  classical
  let Z := X.normalize
  let v := Z.corner (Classical.choice hc.1) 0
  have hgraph := Z.graphConnected_of_dual (fun e => X.edges_have_faces_of_degree_two hd e)
    X.normalize_every_vertex_has_edge (X.normalize_dualConnected hc)
  obtain ⟨iso⟩ := X.normalized_projectivePlane_pi1 hd hc hχ v
  let iso' := (Z.loopWordMulEquiv v).symm.trans iso
  have hp (u : Z.WordClass v v) : u*u=1 := by
    apply iso'.injective
    rw [map_mul,map_one]
    have h : ∀ a : Multiplicative (ZMod 2), a*a=1 := by
      intro a
      apply Multiplicative.toAdd.injective
      change a.toAdd + a.toAdd = 0
      rcases two_values a.toAdd with h | h
      · simp [h]
      · rw [h]; decide
    exact h (iso' u)
  have hn : (Z.boundary2 (K:=ℚ)).ker ≠ ⊥ := by
    obtain ⟨x,hx⟩ := (X.minimal_core_normalize h).1
    intro he
    have H : x.1 = 0 := by
      have hm : x.1 ∈ (Z.boundary2 (K:=ℚ)).ker := x.2
      have H : x.1 ∈ (⊥ : Submodule ℚ (F → ℚ)) := (congrArg (fun S : Submodule ℚ (F → ℚ) => x.1 ∈ S) he) ▸ hm
      simpa using H
    exact hx (Subtype.ext H)
  have H := Z.rational_cycle_exponent_two_chi_ge_two hgraph v hp hn
  change Z.chi = 1 at hχ
  omega

/-- Actual normalized redundant face descends to the original attaching
relation via the genuine projection of every oriented edge. -/
theorem normalize_redundancy_descends (f : F)
    (h : (X.normalize.restrictFaces {g | g ≠ f}).PathRel
      (X.normalize.start (X.normalize.boundary f 0))
      (X.normalize.start (X.normalize.boundary f 0)) (X.normalize.faceWord f) []) :
    (X.restrictFaces {g | g ≠ f}).PathRel (X.start (X.boundary f 0))
      (X.start (X.boundary f 0)) (X.faceWord f) [] := by
  let Z := X.normalize.restrictFaces {g | g ≠ f}
  let Y := X.restrictFaces {g | g ≠ f}
  let g : Z.CellMap Y := {
    vertex := X.normalProjection
    edge := id
    face := id
    endpoint_comm := fun _ _ => rfl
    boundary_comm := fun _ _ => rfl }
  have he := WordClass.sound h
  have H := congrArg (g.toVertexWordMorphism.mapClass
    (a:=X.normalize.start (X.normalize.boundary f 0))
    (b:=X.normalize.start (X.normalize.boundary f 0))) he
  rw [VertexWordMorphism.mapClass_mk,VertexWordMorphism.mapClass_mk] at H
  change Z.evalMappedWord Y g.vertex g.dartClass _ _ =
      Z.evalMappedWord Y g.vertex g.dartClass _ _ at H
  rw [g.evalMapped_eq,g.evalMapped_eq] at H
  have Hr := Quotient.exact H
  change Y.PathRel (X.start (X.boundary f 0)) (X.start (X.boundary f 0))
    ((X.normalize.faceWord f).map g.dart) (([] : List (Dart E)).map g.dart) at Hr
  have h' : (X.normalize.faceWord f).map g.dart = X.faceWord f := by
    simp [faceWord,CellMap.dart,g]
  rw [h',List.map_nil] at Hr
  exact Hr

/-- Sharp flag closed-core redundancy on actual normalized rational
minimal supports, under e <= 3(v-1) on their original cells. -/
theorem rational_minimal_flag_redundant (h : X.IsMinimalRationalCore)
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)
    (hv : ∀ v : V, ∃ e b, X.endpoint e b = v)
    (hdense : (Fintype.card E : ℤ) ≤ 3 * ((Fintype.card V : ℤ)-1)) :
    ∃ f : F, (X.restrictFaces {g | g ≠ f}).PathRel (X.start (X.boundary f 0))
      (X.start (X.boundary f 0)) (X.faceWord f) [] := by
  classical
  let Z := X.normalize
  have hm := X.minimal_core_normalize h
  have hdual := X.minimal_core_dualConnected h he
  have hd := X.minimal_core_closed h he
  have hχ := Z.minimal_core_chi_le_two hm (fun e => he e) X.normalize_every_vertex_has_edge
  have hv' := X.normalized_card_ge (fun v => by obtain ⟨e,b,hb⟩ := hv v; exact ⟨(e,b),hb⟩)
  have hdense' : (Fintype.card E : ℤ) ≤ 3 * ((Fintype.card X.NormalVertex : ℤ)-1) := by
    omega
  have hcl := Z.closed_density hd
  have hi := Z.euler_incidence_identity
  have hχ2 : Z.chi = 2 := by
    by_contra hn
    have hle : Z.chi ≤ 1 := by omega
    obtain ⟨h1,_,hdeg⟩ := Z.closed_equality hd hle hdense'
    exact X.minimal_core_not_chi_one_degree_two h hdeg hdual h1
  have hbudget : (∑ e : E, (Z.degree e-2)) ≤ 3 := by
    have H : (∑ e : E, ((Z.degree e - 2) + 2)) = ∑ e : E, Z.degree e := by
      apply Finset.sum_congr rfl
      intro e _
      exact Nat.sub_add_cancel (hd e)
    simp [Finset.sum_add_distrib] at H
    rw [Z.sum_degree] at H
    omega
  have : Nonempty F := hdual.1
  obtain ⟨f,hf⟩ := Z.redundant_face_chi_two
    (Z.graphConnected_of_dual (fun e => he e) X.normalize_every_vertex_has_edge (X.normalize_dualConnected hdual))
    (fun e => he e) hχ2 hd hbudget
  exact ⟨f,X.normalize_redundancy_descends f hf⟩

/-- Sharp LM closed-core redundancy on actual normalized rational minimal
supports, under f < 2v on their original cells. -/
theorem rational_minimal_lm_redundant (h : X.IsMinimalRationalCore)
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)
    (hv : ∀ v : V, ∃ e b, X.endpoint e b = v)
    (hdense : (Fintype.card F : ℤ) < 2 * (Fintype.card V : ℤ)) :
    ∃ f : F, (X.restrictFaces {g | g ≠ f}).PathRel (X.start (X.boundary f 0))
      (X.start (X.boundary f 0)) (X.faceWord f) [] := by
  classical
  let Z := X.normalize
  have hm := X.minimal_core_normalize h
  have hdual := X.minimal_core_dualConnected h he
  have hd := X.minimal_core_closed h he
  have hχ := Z.minimal_core_chi_le_two hm (fun e => he e) X.normalize_every_vertex_has_edge
  have hv' := X.normalized_card_ge (fun v => by obtain ⟨e,b,hb⟩ := hv v; exact ⟨(e,b),hb⟩)
  have hdense' : (Fintype.card F : ℤ) < 2 * (Fintype.card X.NormalVertex : ℤ) := by omega
  rcases Z.lm_closed_small_excess hd hχ hdense' with H | H
  · exact False.elim (X.minimal_core_not_chi_one_degree_two h H.2 hdual H.1)
  · have : Nonempty F := hdual.1
    obtain ⟨f,hf⟩ := Z.redundant_face_chi_two
      (Z.graphConnected_of_dual (fun e => he e) X.normalize_every_vertex_has_edge (X.normalize_dualConnected hdual))
      (fun e => he e) H.1 hd H.2
    exact ⟨f,X.normalize_redundancy_descends f hf⟩

end Normalize
end TriComplex
end RandomThresholds
