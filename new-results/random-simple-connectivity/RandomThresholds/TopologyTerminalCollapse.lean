import RandomThresholds.TopologyTerminalCore

/-! Actual free pair collapse preserves rational H2-freeness and the two
density conditions on every pure face support. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]

namespace FreePair
variable {X} (p : X.FreePair)
noncomputable local instance : Fintype p.EKeep := Fintype.ofFinite _
noncomputable local instance : Fintype p.FKeep := Fintype.ofFinite _
noncomputable local instance (P : Set F) : Fintype P := Fintype.ofFinite _
noncomputable local instance (P : Set F) : Fintype (X.SupportEdge P) := Fintype.ofFinite _
noncomputable local instance (P : Set F) : Fintype (X.SupportVertex P) := Fintype.ofFinite _
noncomputable local instance (P : Set p.FKeep) : Fintype P := Fintype.ofFinite _
noncomputable local instance (P : Set p.FKeep) : Fintype (p.collapse.SupportEdge P) := Fintype.ofFinite _
noncomputable local instance (P : Set p.FKeep) : Fintype (p.collapse.SupportVertex P) := Fintype.ofFinite _

theorem collapse_faceChain (f : p.FKeep) (e : p.EKeep) :
    p.collapse.faceChain (K:=ℚ) f e = X.faceChain (K:=ℚ) f.1 e.1 := by
  classical
  rw [faceChain,faceChain,Finset.sum_apply,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rcases h : X.boundary f.1 i with ⟨k,b⟩
  cases b <;> simp [collapse,keptBoundary,dartChain,Pi.single_apply,h,Subtype.ext_iff]

theorem collapse_boundary2_extend (x : p.FKeep → ℚ) (e : p.EKeep) :
    X.boundary2 (K:=ℚ) (extendSupport {f | f ≠ p.face} x) e.1 =
      p.collapse.boundary2 (K:=ℚ) x e := by
  classical
  change (∑ f : F, extendSupport {f | f ≠ p.face} x f • X.faceChain f) e.1 =
    (∑ f : p.FKeep, x f • p.collapse.faceChain f) e
  rw [Finset.sum_apply,Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul,p.collapse_faceChain]
  calc
    _ = ∑ f ∈ Finset.univ.filter (fun f => f ≠ p.face),
      extendSupport {f | f ≠ p.face} x f * X.faceChain (K:=ℚ) f e.1 := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro f hf hn
      have h : f = p.face := by simpa using hn
      simp [extendSupport,h]
    _ = _ := by
      symm
      apply Finset.sum_bij (fun f _ => f.1)
      · intro f _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,f.2⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro b hb; exact ⟨⟨b,(Finset.mem_filter.mp hb).2⟩,Finset.mem_univ _,rfl⟩
      · intro f _
        simp [extendSupport]

/-- Elementary free collapse preserves vanishing of the rational
two-cycle kernel by genuine zero extension. -/
theorem collapse_rational_H2_free (hz : (X.boundary2 (K:=ℚ)).ker = ⊥) :
    (p.collapse.boundary2 (K:=ℚ)).ker = ⊥ := by
  classical
  apply le_antisymm ?_ bot_le
  intro x hx
  have H : X.boundary2 (K:=ℚ) (extendSupport {f | f ≠ p.face} x) = 0 := by
    funext e
    by_cases h : e = p.removedEdge
    · subst e
      change (∑ f : F, extendSupport {f | f ≠ p.face} x f • X.faceChain f) p.removedEdge = 0
      rw [Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro f _
      by_cases hf : f = p.face
      · simp [extendSupport,hf]
      · have hi : ¬ X.incident p.removedEdge f := by
          rintro ⟨i,hi⟩
          exact hf (p.free f i hi)
        simp only [Pi.smul_apply,(X.faceChain_apply_eq_zero_iff f p.removedEdge).mpr hi,smul_zero]
    · rw [p.collapse_boundary2_extend x ⟨e,h⟩]
      exact congrFun (LinearMap.mem_ker.mp hx) ⟨e,h⟩
  have H' : extendSupport {f | f ≠ p.face} x ∈ (X.boundary2 (K:=ℚ)).ker :=
    LinearMap.mem_ker.mpr H
  rw [hz] at H'
  change x = 0
  funext f
  have h := congrFun (show extendSupport {f | f ≠ p.face} x = 0 from H') f.1
  simpa [extendSupport,f.2] using h

/-- Pure support edges of a collapsed face family and its original image
have exactly the same identities. The removed edge cannot appear. -/
def collapse_supportEdgeEquiv (P : Set p.FKeep) :
    p.collapse.SupportEdge P ≃ X.SupportEdge (faceImage {f | f ≠ p.face} P) where
  toFun e := ⟨e.1.1,by
    obtain ⟨f,hf,i,hi⟩ := e.2
    exact ⟨f.1,⟨f,hf,rfl⟩,i,congrArg Subtype.val hi⟩⟩
  invFun e := by
    have h : e.1 ≠ p.removedEdge := by
      intro h
      obtain ⟨f,⟨g,hg,rfl⟩,i,hi⟩ := e.2
      exact g.2 (p.free g.1 i (hi.trans h))
    refine ⟨⟨e.1,h⟩,?_⟩
    obtain ⟨f,⟨g,hg,rfl⟩,i,hi⟩ := e.2
    exact ⟨g,hg,i,Subtype.ext hi⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def collapse_supportVertexEquiv (P : Set p.FKeep) :
    p.collapse.SupportVertex P ≃ X.SupportVertex (faceImage {f | f ≠ p.face} P) where
  toFun v := ⟨v.1,by obtain ⟨e,b,h⟩ := v.2; exact ⟨p.collapse_supportEdgeEquiv P e,b,h⟩⟩
  invFun v := ⟨v.1,by obtain ⟨e,b,h⟩ := v.2; exact ⟨(p.collapse_supportEdgeEquiv P).symm e,b,h⟩⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem collapse_flag_density
    (hdense : ∀ P : Set F, P.Nonempty →
      (Fintype.card (X.SupportEdge P) : ℤ) ≤ 3 * ((Fintype.card (X.SupportVertex P) : ℤ)-1)) :
    ∀ P : Set p.FKeep, P.Nonempty →
      (Fintype.card (p.collapse.SupportEdge P) : ℤ) ≤ 3 * ((Fintype.card (p.collapse.SupportVertex P) : ℤ)-1) := by
  classical
  intro P hp
  rw [Fintype.card_congr (p.collapse_supportEdgeEquiv P),Fintype.card_congr (p.collapse_supportVertexEquiv P)]
  exact hdense _ (faceImage_nonempty {f | f ≠ p.face} P hp)

theorem collapse_lm_density
    (hdense : ∀ P : Set F, P.Nonempty →
      (Fintype.card P : ℤ) < 2 * (Fintype.card (X.SupportVertex P) : ℤ)) :
    ∀ P : Set p.FKeep, P.Nonempty →
      (Fintype.card P : ℤ) < 2 * (Fintype.card (p.collapse.SupportVertex P) : ℤ) := by
  classical
  intro P hp
  rw [Fintype.card_congr (faceImageEquiv {f | f ≠ p.face} P),
    Fintype.card_congr (p.collapse_supportVertexEquiv P)]
  exact hdense _ (faceImage_nonempty {f | f ≠ p.face} P hp)

end FreePair
section Terminal
noncomputable local instance (P : Set F) : Fintype P := Fintype.ofFinite _
noncomputable local instance (P : Set F) : Fintype (X.SupportEdge P) := Fintype.ofFinite _
noncomputable local instance (P : Set F) : Fintype (X.SupportVertex P) := Fintype.ofFinite _

/-- The two pure-support density assumptions. true = flag; false = LM. -/
def SpineDensity (flag : Bool) : Prop :=
  if flag then
    ∀ P : Set F, P.Nonempty →
      (Fintype.card (X.SupportEdge P) : ℤ) ≤ 3 * ((Fintype.card (X.SupportVertex P) : ℤ)-1)
  else
    ∀ P : Set F, P.Nonempty →
      (Fintype.card P : ℤ) < 2 * (Fintype.card (X.SupportVertex P) : ℤ)

structure TerminalCollapseResult (flag : Bool) where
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
  density : terminal.SpineDensity flag
  pi1 : ∀ a : V, Nonempty (X.EdgeLoopClass a ≃* terminal.EdgeLoopClass a)

attribute [instance] TerminalCollapseResult.finiteEdges TerminalCollapseResult.finiteFaces
  TerminalCollapseResult.decEdges TerminalCollapseResult.decFaces

noncomputable def FreePair.collapseCellMap (p : X.FreePair) : p.collapse.CellMap X where
  vertex := id
  edge := Subtype.val
  face := Subtype.val
  endpoint_comm _ _ := rfl
  boundary_comm _ _ := rfl

/-- Iterate actual free-edge/face collapses to terminal degree pattern,
preserving exact original cell identities and every actual loop group. -/
theorem terminal_free_collapse (flag : Bool)
    (hfree : (X.boundary2 (K:=ℚ)).ker = ⊥) (hdense : X.SpineDensity flag) :
    Nonempty (X.TerminalCollapseResult flag) := by
  classical
  have aux (n : ℕ) : ∀ {E' F' : Type} [Fintype E'] [Fintype F'] [DecidableEq E'] [DecidableEq F']
      (Y : TriComplex V E' F'), Fintype.card F' = n →
      (Y.boundary2 (K:=ℚ)).ker = ⊥ → Y.SpineDensity flag →
      Nonempty (Y.TerminalCollapseResult flag) := by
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
        have hdense' : p.collapse.SpineDensity flag := by
          cases flag
          · exact p.collapse_lm_density hdense
          · exact p.collapse_flag_density hdense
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

noncomputable local instance (P : Set F) (Q : Set P) : Fintype Q := Fintype.ofFinite _
noncomputable local instance (P : Set F) (Q : Set P) :
    Fintype ((X.restrictFaces P).SupportEdge Q) := Fintype.ofFinite _
noncomputable local instance (P : Set F) (Q : Set P) :
    Fintype ((X.restrictFaces P).SupportVertex Q) := Fintype.ofFinite _

/-- Density passes to every actual face restriction. -/
theorem restrictFaces_spineDensity (flag : Bool) (P : Set F) (h : X.SpineDensity flag) :
    (X.restrictFaces P).SpineDensity flag := by
  classical
  cases flag
  · change ∀ Q : Set P, Q.Nonempty →
      (Fintype.card Q : ℤ) < 2 * (Fintype.card ((X.restrictFaces P).SupportVertex Q) : ℤ)
    intro Q hQ
    rw [Fintype.card_congr (faceImageEquiv P Q),Fintype.card_congr (X.supportVertexImageEquiv P Q)]
    exact h _ (faceImage_nonempty P Q hQ)
  · change ∀ Q : Set P, Q.Nonempty →
      (Fintype.card ((X.restrictFaces P).SupportEdge Q) : ℤ) ≤
       3 * ((Fintype.card ((X.restrictFaces P).SupportVertex Q) : ℤ)-1)
    intro Q hQ
    rw [Fintype.card_congr (X.supportEdgeImageEquiv P Q),Fintype.card_congr (X.supportVertexImageEquiv P Q)]
    exact h _ (faceImage_nonempty P Q hQ)

/-- Combined rational cycle deletion and actual free-pair collapse for
either model, preserving basepoint and original attaching relations. -/
theorem terminal_spine (flag : Bool) (h : X.SpineDensity flag) :
    ∃ P : Set F, X.DefiningFaceSet P ∧ Nonempty ((X.restrictFaces P).TerminalCollapseResult flag) := by
  classical
  have H : ∃ P : Set F, X.DefiningFaceSet P ∧ ((X.restrictFaces P).boundary2 (K:=ℚ)).ker = ⊥ := by
    cases flag
    · exact X.lm_rational_spine h
    · exact X.flag_rational_spine h
  obtain ⟨P,hP,hfree⟩ := H
  exact ⟨P,hP,(X.restrictFaces P).terminal_free_collapse flag hfree (X.restrictFaces_spineDensity flag P h)⟩

end Terminal
end TriComplex
end RandomThresholds
