import RandomThresholds.TopologySupportEquiv

/-! The exact selective density hypothesis needed by the deterministic
closed-core reductions: only genuine dual-connected, closed pure
supports of normalized Euler characteristic at most two are tested. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]

noncomputable local instance (P : Set F) : Fintype P := Fintype.ofFinite _
noncomputable local instance (P : Set F) : Fintype (X.SupportEdge P) := Fintype.ofFinite _
noncomputable local instance (P : Set F) : Fintype (X.SupportVertex P) := Fintype.ofFinite _

/-- Sharp density premise, literally on normalized vertex count, with
only the closed low-Euler dual-connected pure supports tested. -/
def SelectiveDensity (flag : Bool) : Prop :=
  ∀ P : Set F, (X.supportComplex P).DualConnected →
    (∀ e : X.SupportEdge P, 2 ≤ (X.supportComplex P).degree e) →
    (X.supportComplex P).normalizedChi ≤ 2 →
    if flag then
      (Nat.card (X.SupportEdge P) : ℤ) ≤ 3 * ((Nat.card (X.supportComplex P).NormalVertex : ℤ)-1)
    else
      (Nat.card P : ℤ) < 2 * (Nat.card (X.supportComplex P).NormalVertex : ℤ)

/-- The selective density implication transports under exact pure
support cellular relabelings. -/
theorem selective_support_transport {V' E' F' : Type} (Y : TriComplex V' E' F')
    [Fintype V'] [Fintype E'] [Fintype F'] [DecidableEq V'] [DecidableEq E'] [DecidableEq F']
    (flag : Bool) (h : X.SelectiveDensity flag) (Q : Set F') (P : Set F)
    [Fintype Q] [Fintype (Y.SupportEdge Q)]
    (g : (Y.supportComplex Q).SupportCellEquiv (X.supportComplex P))
    (hdual : (Y.supportComplex Q).DualConnected)
    (hclosed : ∀ e, 2 ≤ (Y.supportComplex Q).degree e)
    (hχ : (Y.supportComplex Q).normalizedChi ≤ 2) :
    if flag then
      (Nat.card (Y.SupportEdge Q) : ℤ) ≤ 3 * ((Nat.card (Y.supportComplex Q).NormalVertex : ℤ)-1)
    else
      (Nat.card Q : ℤ) < 2 * (Nat.card (Y.supportComplex Q).NormalVertex : ℤ) := by
  have H := h P (g.dualConnected hdual) (fun e => by
    have H := g.degree_eq (g.edge.symm e)
    rw [g.edge.apply_symm_apply] at H
    rw [H]
    exact hclosed _) (normalizedChi_equiv g ▸ hχ)
  rw [Nat.card_congr g.edge,Nat.card_congr g.face,Nat.card_congr g.normalEquiv]
  exact H

noncomputable local instance (P : Set F) (Q : Set P) : Fintype Q := Fintype.ofFinite _
noncomputable local instance (P : Set F) (Q : Set P) :
    Fintype ((X.restrictFaces P).SupportEdge Q) := Fintype.ofFinite _
noncomputable local instance (P : Set F) (Q : Set P) :
    Fintype ((X.restrictFaces P).SupportVertex Q) := Fintype.ofFinite _

theorem selectiveDensity_restrictFaces (flag : Bool) (h : X.SelectiveDensity flag) (P : Set F) :
    (X.restrictFaces P).SelectiveDensity flag := by
  classical
  intro Q hdual hclosed hχ
  exact X.selective_support_transport (X.restrictFaces P) flag h Q (faceImage P Q)
    (X.restrictSupportRelabel P Q) hdual hclosed hχ

namespace FreePair
variable {X} (p : X.FreePair)
noncomputable local instance : Fintype p.EKeep := Fintype.ofFinite _
noncomputable local instance : Fintype p.FKeep := Fintype.ofFinite _
noncomputable local instance (Q : Set p.FKeep) : Fintype Q := Fintype.ofFinite _
noncomputable local instance (Q : Set p.FKeep) : Fintype (p.collapse.SupportEdge Q) := Fintype.ofFinite _
noncomputable local instance (Q : Set p.FKeep) : Fintype (p.collapse.SupportVertex Q) := Fintype.ofFinite _

theorem collapse_selectiveDensity (flag : Bool) (h : X.SelectiveDensity flag) :
    p.collapse.SelectiveDensity flag := by
  classical
  intro Q hdual hclosed hχ
  exact X.selective_support_transport p.collapse flag h Q (faceImage {f | f ≠ p.face} Q)
    (FreePair.collapseSupportRelabel X p Q) hdual hclosed hχ

end FreePair
section NormalizedMinimal
variable [Fintype X.NormalVertex] [DecidableEq X.NormalVertex]
/-- Sharp flag closed-core redundancy on actual normalized rational
minimal supports, under e <= 3(v-1) on their original cells. -/
theorem rational_minimal_flag_redundant_normalized (h : X.IsMinimalRationalCore)
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)
    (_hv : ∀ v : V, ∃ e b, X.endpoint e b = v)
    (hdense : (Fintype.card E : ℤ) ≤ 3 * ((Fintype.card X.NormalVertex : ℤ)-1)) :
    ∃ f : F, (X.restrictFaces {g | g ≠ f}).PathRel (X.start (X.boundary f 0))
      (X.start (X.boundary f 0)) (X.faceWord f) [] := by
  classical
  let Z := X.normalize
  have hm := X.minimal_core_normalize h
  have hdual := X.minimal_core_dualConnected h he
  have hd := X.minimal_core_closed h he
  have hχ := Z.minimal_core_chi_le_two hm (fun e => he e) X.normalize_every_vertex_has_edge
  have hcl := Z.closed_density hd
  have hi := Z.euler_incidence_identity
  have hχ2 : Z.chi = 2 := by
    by_contra hn
    have hle : Z.chi ≤ 1 := by omega
    obtain ⟨h1,_,hdeg⟩ := Z.closed_equality hd hle hdense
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
theorem rational_minimal_lm_redundant_normalized (h : X.IsMinimalRationalCore)
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)
    (_hv : ∀ v : V, ∃ e b, X.endpoint e b = v)
    (hdense : (Fintype.card F : ℤ) < 2 * (Fintype.card X.NormalVertex : ℤ)) :
    ∃ f : F, (X.restrictFaces {g | g ≠ f}).PathRel (X.start (X.boundary f 0))
      (X.start (X.boundary f 0)) (X.faceWord f) [] := by
  classical
  let Z := X.normalize
  have hm := X.minimal_core_normalize h
  have hdual := X.minimal_core_dualConnected h he
  have hd := X.minimal_core_closed h he
  have hχ := Z.minimal_core_chi_le_two hm (fun e => he e) X.normalize_every_vertex_has_edge
  rcases Z.lm_closed_small_excess hd hχ hdense with H | H
  · exact False.elim (X.minimal_core_not_chi_one_degree_two h H.2 hdual H.1)
  · have : Nonempty F := hdual.1
    obtain ⟨f,hf⟩ := Z.redundant_face_chi_two
      (Z.graphConnected_of_dual (fun e => he e) X.normalize_every_vertex_has_edge (X.normalize_dualConnected hdual))
      (fun e => he e) H.1 hd H.2
    exact ⟨f,X.normalize_redundancy_descends f hf⟩

end NormalizedMinimal

/-- Every actual rational two-cycle has a redundant face under the exact
selective normalized closed-support density premise. -/
theorem selective_rational_cycle_redundancy (flag : Bool) (hdensity : X.SelectiveDensity flag)
    (h : (X.boundary2 (K:=ℚ)).ker ≠ ⊥) :
    ∃ f : F, (X.restrictFaces {g | g ≠ f}).PathRel (X.start (X.boundary f 0))
      (X.start (X.boundary f 0)) (X.faceWord f) [] := by
  classical
  obtain ⟨x,hx,hm⟩ := X.exists_minimal_support_cycle h
  let P : Set F := {f | x.1 f ≠ 0}
  let Z := X.supportComplex P
  let : Fintype Z.NormalVertex := Fintype.ofSurjective (Quotient.mk Z.linkSetoid) Quotient.mk_surjective
  have he := X.support_every_edge P
  have hv := X.support_every_vertex P
  have hcore := X.minimal_support_is_core x hx hm
  have hd := Z.minimal_core_closed hcore he
  have hdual := Z.minimal_core_dualConnected hcore he
  have hχ := Z.normalize.minimal_core_chi_le_two (Z.minimal_core_normalize hcore)
    (fun e => he e) Z.normalize_every_vertex_has_edge
  have hd' := hdensity P hdual hd (by rw [normalizedChi_eq_chi]; exact hχ)
  cases flag
  · have Hd : (Fintype.card P : ℤ) < 2 * (Fintype.card Z.NormalVertex : ℤ) := by
      simpa only [Bool.false_eq_true,ite_false,Nat.card_eq_fintype_card] using hd'
    obtain ⟨f,hf⟩ := Z.rational_minimal_lm_redundant_normalized hcore he hv Hd
    exact ⟨f.1,X.support_redundancy_descends P f hf⟩
  · have Hd : (Fintype.card (X.SupportEdge P) : ℤ) ≤ 3 * ((Fintype.card Z.NormalVertex : ℤ)-1) := by
      simpa only [ite_true,Nat.card_eq_fintype_card] using hd'
    obtain ⟨f,hf⟩ := Z.rational_minimal_flag_redundant_normalized hcore he hv Hd
    exact ⟨f.1,X.support_redundancy_descends P f hf⟩

theorem selective_rational_spine (flag : Bool) (h : X.SelectiveDensity flag) :
    ∃ P : Set F, X.DefiningFaceSet P ∧ ((X.restrictFaces P).boundary2 (K:=ℚ)).ker = ⊥ := by
  classical
  apply X.rational_spine_of_redundancy
  intro P hz
  exact (X.restrictFaces P).selective_rational_cycle_redundancy flag
    (X.selectiveDensity_restrictFaces flag h P) hz

structure SelectiveTerminalCollapseResult (flag : Bool) where
  Edges : Type
  Faces : Type
  [finiteEdges : Fintype Edges]
  [finiteFaces : Fintype Faces]
  [decEdges : DecidableEq Edges]
  [decFaces : DecidableEq Faces]
  terminal : TriComplex V Edges Faces
  inclusion : terminal.CellMap X
  vertex_id : inclusion.vertex = id
  edge_injective : Function.Injective inclusion.edge
  face_injective : Function.Injective inclusion.face
  no_free : ∀ e, terminal.degree e ≠ 1
  rational_free : (terminal.boundary2 (K:=ℚ)).ker = ⊥
  density : terminal.SelectiveDensity flag
  pi1 : ∀ a : V, Nonempty (X.EdgeLoopClass a ≃* terminal.EdgeLoopClass a)

attribute [instance] SelectiveTerminalCollapseResult.finiteEdges SelectiveTerminalCollapseResult.finiteFaces
  SelectiveTerminalCollapseResult.decEdges SelectiveTerminalCollapseResult.decFaces

/-- Iterate actual free-edge/face collapses to terminal degree pattern,
preserving exact original cell identities and every actual loop group. -/
theorem selective_terminal_free_collapse (flag : Bool)
    (hfree : (X.boundary2 (K:=ℚ)).ker = ⊥) (hdense : X.SelectiveDensity flag) :
    Nonempty (X.SelectiveTerminalCollapseResult flag) := by
  classical
  have aux (n : ℕ) : ∀ {E' F' : Type} [Fintype E'] [Fintype F'] [DecidableEq E'] [DecidableEq F']
      (Y : TriComplex V E' F'), Fintype.card F' = n →
      (Y.boundary2 (K:=ℚ)).ker = ⊥ → Y.SelectiveDensity flag →
      Nonempty (Y.SelectiveTerminalCollapseResult flag) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro E' F' iE iF dE dF Y hn hfree hdense
      by_cases h : ∃ e : E', Y.degree e = 1
      · obtain ⟨e,he⟩ := h
        obtain ⟨f,hf⟩ := Finset.card_eq_one.mp he
        have hi : Y.incident e f := by
          have H : f ∈ Finset.univ.filter (fun g => Y.incident e g) := by rw [hf]; simp
          exact (Finset.mem_filter.mp H).2
        obtain ⟨i,hi⟩ := Y.freeSide_of_incident_degree_one e f hi he
        let p : Y.FreePair := ⟨f,i,hi⟩
        let : Fintype p.EKeep := Fintype.ofFinite _
        let : Fintype p.FKeep := Fintype.ofFinite _
        have hlt : Fintype.card p.FKeep < n := by
          have H : Fintype.card p.FKeep < Fintype.card F' :=
            Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
              (fun h => by obtain ⟨g,hg⟩ := h p.face; exact g.2 hg)
          omega
        have hfree' := p.collapse_rational_H2_free hfree
        have hdense' : p.collapse.SelectiveDensity flag :=
          p.collapse_selectiveDensity flag hdense
        obtain ⟨R⟩ := ih _ hlt p.collapse rfl hfree' hdense'
        let g : R.terminal.CellMap Y := {
          vertex := R.inclusion.vertex
          edge := fun e => (R.inclusion.edge e).1
          face := fun f => (R.inclusion.face f).1
          endpoint_comm := R.inclusion.endpoint_comm
          boundary_comm := by
            intro f i
            exact congrArg (fun d : Dart p.EKeep => (d.1.1,d.2)) (R.inclusion.boundary_comm f i) }
        exact ⟨{
          Edges := R.Edges
          Faces := R.Faces
          terminal := R.terminal
          inclusion := g
          vertex_id := R.vertex_id
          edge_injective := fun _ _ H => R.edge_injective (Subtype.ext H)
          face_injective := fun _ _ H => R.face_injective (Subtype.ext H)
          no_free := R.no_free
          rational_free := R.rational_free
          density := R.density
          pi1 := fun a => ⟨(p.collapseLoopEquiv a).trans (Classical.choice (R.pi1 a))⟩ }⟩
      · exact ⟨{
          Edges := E'
          Faces := F'
          terminal := Y
          inclusion := {
            vertex := id
            edge := id
            face := id
            endpoint_comm := fun _ _ => rfl
            boundary_comm := fun _ _ => rfl }
          vertex_id := rfl
          edge_injective := fun _ _ h => h
          face_injective := fun _ _ h => h
          no_free := fun e he => h ⟨e,he⟩
          rational_free := hfree
          density := hdense
          pi1 := fun a => ⟨MulEquiv.refl _⟩ }⟩
  exact aux _ X rfl hfree hdense


/-- Complete rational and free collapse spine using only the exact
normalized low-Euler closed-core density premise from the random model. -/
theorem selective_terminal_spine (flag : Bool) (h : X.SelectiveDensity flag) :
    ∃ P : Set F, X.DefiningFaceSet P ∧
      Nonempty ((X.restrictFaces P).SelectiveTerminalCollapseResult flag) := by
  classical
  obtain ⟨P,hP,hfree⟩ := X.selective_rational_spine flag h
  exact ⟨P,hP,(X.restrictFaces P).selective_terminal_free_collapse flag hfree
    (X.selectiveDensity_restrictFaces flag h P)⟩

end TriComplex
end RandomThresholds
