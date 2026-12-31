import RandomThresholds.TopologySheetEncoding

/-! Actual nontrivial quotient fibers as reconstructive marks, not
unrecorded vertex identifications. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- A mark is an actual role in a non-singleton quotient fiber. -/
abbrev GlueMark (p : A → B) := {a : A // ∃ b : A, b ≠ a ∧ p b = p a}

theorem glueMark_card_le (p : A → B) (hp : Function.Surjective p) :
    Nat.card (GlueMark p) + 2 * Fintype.card B ≤ 2 * Fintype.card A := by
  classical
  let T (b : B) := {a : A // p a = b}
  let : ∀ b, Fintype (T b) := fun _ => Fintype.ofFinite _
  let U (b : B) := {a : GlueMark p // p a.1 = b}
  let : ∀ b, Fintype (U b) := fun _ => Fintype.ofFinite _
  let : Fintype (GlueMark p) := Fintype.ofFinite _
  have H (b : B) : Fintype.card (U b) + 2 ≤ 2*Fintype.card (T b) := by
    have hpos : 0 < Fintype.card (T b) := by
      obtain ⟨a,ha⟩ := hp b
      exact Fintype.card_pos_iff.mpr ⟨⟨a,ha⟩⟩
    have hle : Fintype.card (U b) ≤ Fintype.card (T b) :=
      Fintype.card_le_of_injective (fun a : U b => (⟨a.1.1,a.2⟩ : T b))
        (fun _ _ H => Subtype.ext (Subtype.ext (congrArg (fun t : T b => t.1) H)))
    by_cases hone : Fintype.card (T b) = 1
    · have hsub : Subsingleton (T b) := Fintype.card_le_one_iff_subsingleton.mp hone.le
      have hempty : IsEmpty (U b) := ⟨fun a =>
        let ⟨d,hd,he⟩ := a.1.2
        hd (congrArg Subtype.val (hsub.allEq (⟨d,he.trans a.2⟩ : T b) ⟨a.1.1,a.2⟩))⟩
      have hzero : Fintype.card (U b) = 0 := Fintype.card_eq_zero
      omega
    · omega
  have Hsum := Finset.sum_le_sum (s := (Finset.univ : Finset B)) (fun b _ => H b)
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at Hsum
  have hT := TriComplex.card_fibers p
  have hU := TriComplex.card_fibers (fun a : GlueMark p => p a.1)
  change ∑ b : B, Fintype.card (T b) = Fintype.card A at hT
  change ∑ b : B, Fintype.card (U b) = Fintype.card (GlueMark p) at hU
  rw [hT,hU] at Hsum
  simpa [Nat.card_eq_fintype_card,Nat.mul_comm] using Hsum

/-- The quotient fiber relation, with no identifications among unmarked
roles. It is determined exactly by the equivalence on the marks. -/
def glueFiberSetoid (p : A → B) : Setoid A where
  r a b := p a = p b
  iseqv := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩

theorem glueFiber_marked_only (p : A → B) (a b : A) :
    (glueFiberSetoid p).r a b ↔ a = b ∨
      (∃ (ha : ∃ c : A, c ≠ a ∧ p c = p a)
         (hb : ∃ c : A, c ≠ b ∧ p c = p b),
        p (⟨a,ha⟩ : GlueMark p).1 = p (⟨b,hb⟩ : GlueMark p).1) := by
  constructor
  · intro h
    by_cases he : a = b
    · exact Or.inl he
    · exact Or.inr ⟨⟨b,Ne.symm he,h.symm⟩,⟨a,he,h⟩,h⟩
  · rintro (rfl | ⟨_,_,h⟩)
    · rfl
    · exact h

/-- Gluing the actual marked equivalences recovers the target labels
up to a canonical bijection. -/
noncomputable def glueFiberEquiv (p : A → B) (hp : Function.Surjective p) :
    Quotient (glueFiberSetoid p) ≃ B :=
  Equiv.ofBijective (Quotient.lift p (fun _ _ h => h))
    ⟨fun a b h => by
        revert h
        refine Quotient.inductionOn₂ a b ?_
        intro a b h
        exact Quotient.sound h,
      fun b => ⟨Quotient.mk _ (Classical.choose (hp b)), Classical.choose_spec (hp b)⟩⟩

variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
noncomputable local instance : Fintype X.SplitEdge := Fintype.ofFinite _
noncomputable local instance : Fintype X.Cut.NormalVertex := by
  classical
  exact Fintype.ofSurjective (Quotient.mk X.Cut.linkSetoid) Quotient.mk_surjective
noncomputable local instance : Fintype X.NormalVertex := by
  classical
  exact Fintype.ofSurjective (Quotient.mk X.linkSetoid) Quotient.mk_surjective

/-- The original edge identity is recovered from the original side
copies (if every original edge actually occurs in some face). -/
theorem splitProjection_surjective (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e) :
    Function.Surjective X.splitProjection := by
  intro e
  obtain ⟨f,i,hi⟩ := he e
  exact ⟨X.splitSide f i,(X.splitProjection_side f i).trans hi⟩

/-- At most four marked edge roles per unit branch surplus. -/
theorem split_edge_glue_marks_bound
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e) (hp : ∀ e : E, 1 ≤ X.degree e) :
    Nat.card (GlueMark X.splitProjection) ≤ 4*X.branchSurplus := by
  classical
  have H := glueMark_card_le X.splitProjection (X.splitProjection_surjective he)
  have h := X.split_edge_count hp
  simp only [← Nat.card_eq_fintype_card] at H
  omega

/-- At most eight marked normalized vertex roles per unit branch
surplus. These marks encode the entire additional vertex splitting. -/
theorem split_vertex_glue_marks_bound
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e) (hp : ∀ e : E, 1 ≤ X.degree e) :
    Nat.card (GlueMark (X.branchCut_projection.normalMap)) ≤ 8*X.branchSurplus := by
  classical
  have H := glueMark_card_le (X.branchCut_projection.normalMap) (X.branchCut_normalMap_surjective he)
  have h := X.normalized_split_count hp
  simp only [← Nat.card_eq_fintype_card] at H
  change Nat.card (GlueMark X.branchCut_projection.normalMap) + 2*Nat.card X.NormalVertex ≤ 2*Nat.card X.Cut.NormalVertex at H
  omega

/-- Original-label normalization itself records at most twice the
number of additional normalized vertex roles. -/
theorem original_vertex_glue_marks_bound
    (hv : ∀ v : V, ∃ d : Dart E, X.start d = v) :
    Nat.card (GlueMark X.normalProjection) + 2*Nat.card V ≤ 2*Nat.card X.NormalVertex := by
  classical
  have H := glueMark_card_le X.normalProjection (X.normalProjection_surjective hv)
  simpa only [← Nat.card_eq_fintype_card] using H

/-- Reconstruct the triangular cell complex using only two quotient
relations on the vertices and oriented edge labels, and the existing
face side lists. The conditions say these records define regular
triangular faces. -/
structure GlueData {A B H : Type} (Z : TriComplex A B H) where
  vertices : Setoid A
  edges : Setoid B
  endpoint_respects : ∀ e e' : B, edges.r e e' → ∀ b, vertices.r (Z.endpoint e b) (Z.endpoint e' b)
  no_loop : ∀ e : B, ¬ vertices.r (Z.endpoint e false) (Z.endpoint e true)
  face_edge_inj : ∀ (f : H) (i j : Fin 3), edges.r (Z.boundary f i).1 (Z.boundary f j).1 → i = j
  face_corner_inj : ∀ (f : H) (i j : Fin 3), vertices.r (Z.start (Z.boundary f i)) (Z.start (Z.boundary f j)) → i = j

namespace GlueData
variable {A B H : Type} {Z : TriComplex A B H} (d : GlueData Z)

def glue : TriComplex (Quotient d.vertices) (Quotient d.edges) H where
  endpoint e b := Quotient.lift (fun e => Quotient.mk _ (Z.endpoint e b))
    (fun _ _ h => Quotient.sound (d.endpoint_respects _ _ h b)) e
  endpoint_ne e := by
    induction e using Quotient.inductionOn with
    | _ e => exact fun H => d.no_loop e (Quotient.exact H)
  boundary f i := (Quotient.mk _ (Z.boundary f i).1,(Z.boundary f i).2)
  cyclic f i := congrArg (Quotient.mk d.vertices) (Z.cyclic f i)
  edge_inj f i j h := d.face_edge_inj f i j (Quotient.exact h)
  corner_inj f i j h := d.face_corner_inj f i j (Quotient.exact h)

end GlueData

namespace CellMap
variable {A B H A' B' H' : Type} {Z : TriComplex A B H} {Y : TriComplex A' B' H'}
    (g : Z.CellMap Y)

/-- Actual cell projection supplies the two quotient records. No other
incidence data is needed for reconstruction. -/
def gluingRecords : GlueData Z where
  vertices := glueFiberSetoid g.vertex
  edges := glueFiberSetoid g.edge
  endpoint_respects e e' he b := by
    change g.vertex (Z.endpoint e b) = g.vertex (Z.endpoint e' b)
    rw [← g.endpoint_comm,← g.endpoint_comm]
    exact congrArg (fun d => Y.endpoint d b) he
  no_loop e h := by
    change g.vertex (Z.endpoint e false) = g.vertex (Z.endpoint e true) at h
    rw [← g.endpoint_comm,← g.endpoint_comm] at h
    exact Y.endpoint_ne _ h
  face_edge_inj f i j h := by
    apply Y.edge_inj (g.face f)
    change (Y.boundary (g.face f) i).1 = (Y.boundary (g.face f) j).1
    rw [g.boundary_comm,g.boundary_comm]
    exact h
  face_corner_inj f i j h := by
    apply Y.corner_inj (g.face f)
    change Y.start (Y.boundary (g.face f) i) = Y.start (Y.boundary (g.face f) j)
    rw [g.boundary_comm,g.boundary_comm]
    exact (g.start_comm _).trans (h.trans (g.start_comm _).symm)

/-- Recover every actual cell and its oriented incidence by gluing the
recorded vertex/edge fibers. In particular unmarked roles are singleton
fibers and require no extra identification data. -/
noncomputable def gluingRecovers
    (hv : Function.Surjective g.vertex) (he : Function.Surjective g.edge)
    (hf : Function.Bijective g.face) : g.gluingRecords.glue.SupportCellEquiv Y where
  vertex := glueFiberEquiv g.vertex hv
  edge := glueFiberEquiv g.edge he
  face := Equiv.ofBijective g.face hf
  endpoint_comm e b := by
    induction e using Quotient.inductionOn with
    | _ e => exact g.endpoint_comm e b
  boundary_comm f i := g.boundary_comm f i

end CellMap

/-- Genuine projection of the cut normalized sheet cells to the
original normalized support (before undoing the original label split). -/
noncomputable def normalizedCutProjection : X.Cut.normalize.CellMap X.normalize where
  vertex := X.branchCut_projection.normalMap
  edge := X.splitProjection
  face := id
  endpoint_comm _ _ := rfl
  boundary_comm f i := (X.branchCut_projection.boundary_comm f i)

theorem actual_cut_reconstruction (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e) :
    Nonempty (X.normalizedCutProjection.gluingRecords.glue.SupportCellEquiv X.normalize) :=
  ⟨X.normalizedCutProjection.gluingRecovers (X.branchCut_normalMap_surjective he)
    (X.splitProjection_surjective he) ⟨Function.injective_id,Function.surjective_id⟩⟩

end TriComplex
end RandomThresholds
