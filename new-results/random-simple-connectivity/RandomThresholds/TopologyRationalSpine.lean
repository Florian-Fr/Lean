import RandomThresholds.TopologyRationalSupport

/-! Iterate actual redundant face deletion until the rational two-cycle
kernel vanishes, preserving the full genuine based fundamental group. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]

noncomputable local instance (P : Set F) : Fintype P := Fintype.ofFinite _
noncomputable local instance (P : Set F) : Fintype (X.SupportVertex P) := Fintype.ofFinite _
noncomputable local instance (P : Set F) : Fintype (X.SupportEdge P) := Fintype.ofFinite _
noncomputable local instance (P : Set F) (Q : Set P) : Fintype Q := Fintype.ofFinite _
noncomputable local instance (P : Set F) (Q : Set P) :
    Fintype ((X.restrictFaces P).SupportVertex Q) := Fintype.ofFinite _
noncomputable local instance (P : Set F) (Q : Set P) :
    Fintype ((X.restrictFaces P).SupportEdge Q) := Fintype.ofFinite _

/-- A face family has every omitted original relator already trivial. -/
def DefiningFaceSet (P : Set F) : Prop :=
  ∀ f : F, f ∉ P → (X.restrictFaces P).PathRel (X.start (X.boundary f 0))
    (X.start (X.boundary f 0)) (X.faceWord f) []

theorem restrict_remove_face_rel (P : Set F) (f : P) {a b : V} {u v : List (Dart E)}
    (h : ((X.restrictFaces P).restrictFaces {g | g ≠ f}).PathRel a b u v) :
    (X.restrictFaces (P \ {f.1})).PathRel a b u v := by
  induction h with
  | refl h => exact .refl (walk_transport (X:=((X.restrictFaces P).restrictFaces {g | g ≠ f})) (X.restrictFaces (P \ {f.1})) rfl h)
  | spur d => exact .spur d
  | triangle g =>
    exact PathRel.triangle (X:=X.restrictFaces (P \ {f.1})) ⟨g.1.1,g.1.2,fun h => g.2 (Subtype.ext h)⟩
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'
  | append _ _ ih ih' => exact .append ih ih'

theorem defining_remove (P : Set F) (hP : X.DefiningFaceSet P) (f : P)
    (h : ((X.restrictFaces P).restrictFaces {g | g ≠ f}).PathRel (X.start (X.boundary f.1 0))
      (X.start (X.boundary f.1 0)) (X.faceWord f.1) []) :
    X.DefiningFaceSet (P \ {f.1}) := by
  intro g hg
  by_cases hgp : g ∈ P
  · have hg' : g = f.1 := by
      by_contra hn
      exact hg ⟨hgp,hn⟩
    subst g
    exact X.restrict_remove_face_rel P f h
  · have H := hP g hgp
    have H' := ((X.restrictFaces P).delete_one_face_pathRel f h).mpr H
    exact X.restrict_remove_face_rel P f H'

/-- General finite iteration of actual rational-core redundancy. -/
theorem rational_spine_of_redundancy
    (hred : ∀ P : Set F, ((X.restrictFaces P).boundary2 (K:=ℚ)).ker ≠ ⊥ →
      ∃ f : P, ((X.restrictFaces P).restrictFaces {g | g ≠ f}).PathRel
        (X.start (X.boundary f.1 0)) (X.start (X.boundary f.1 0)) (X.faceWord f.1) []) :
    ∃ P : Set F, X.DefiningFaceSet P ∧ ((X.restrictFaces P).boundary2 (K:=ℚ)).ker = ⊥ := by
  classical
  let S (n : ℕ) : Prop := ∃ P : Set F, X.DefiningFaceSet P ∧ Fintype.card P = n
  have hnonempty : ∃ n, S n := ⟨_,Set.univ,by simp [DefiningFaceSet],rfl⟩
  obtain ⟨P,hP,hcard⟩ := Nat.find_spec hnonempty
  refine ⟨P,hP,?_⟩
  by_contra hn
  obtain ⟨f,hf⟩ := hred P hn
  have hP' := X.defining_remove P hP f hf
  have hmin := Nat.find_min' hnonempty (show S (Fintype.card (↑(P \ {f.1} : Set F))) from ⟨_,hP',@Fintype.card_congr (↑(P \ {f.1} : Set F)) (↑(P \ {f.1} : Set F)) (instFintypeElem_1 (P \ {f.1})) _ (Equiv.refl _)⟩)
  have H : Fintype.card (↑(P \ {f.1} : Set F)) < Fintype.card P := by
    let φ : {g : F // g ∈ P \ {f.1}} → P := fun g => ⟨g.1,g.2.1⟩
    have hi : Function.Injective φ := fun a b h => Subtype.ext (congrArg (fun q : P => q.1) h)
    have hns : ¬ Function.Surjective φ := by
      intro h
      obtain ⟨g,hg⟩ := h f
      exact g.2.2 (congrArg Subtype.val hg)
    exact Fintype.card_lt_of_injective_not_surjective φ hi hns
  rw [← hcard] at hmin
  omega

/-- A pure support in a face restriction is identical in all actual
cell identities to its image pure support in the original complex. -/
def faceImage (P : Set F) (Q : Set P) : Set F := Subtype.val '' Q

theorem faceImage_nonempty (P : Set F) (Q : Set P) (h : Q.Nonempty) :
    (faceImage P Q).Nonempty := h.image _

def faceImageEquiv (P : Set F) (Q : Set P) : Q ≃ faceImage P Q where
  toFun q := ⟨q.1.1,q.1,q.2,rfl⟩
  invFun f := ⟨⟨f.1,by obtain ⟨q,hq,h⟩ := f.2; exact h ▸ q.2⟩,
    by obtain ⟨q,hq,h⟩ := f.2; exact (Subtype.ext h : q = ⟨f.1, _⟩) ▸ hq⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem support_edge_image_iff (P : Set F) (Q : Set P) (e : E) :
    (∃ f ∈ Q, (X.restrictFaces P).incident e f) ↔ ∃ f ∈ faceImage P Q, X.incident e f := by
  constructor
  · rintro ⟨f,hf,h⟩
    exact ⟨f.1,⟨f,hf,rfl⟩,h⟩
  · rintro ⟨f,⟨g,hg,rfl⟩,h⟩
    exact ⟨g,hg,h⟩

def supportEdgeImageEquiv (P : Set F) (Q : Set P) :
    (X.restrictFaces P).SupportEdge Q ≃ X.SupportEdge (faceImage P Q) where
  toFun e := ⟨e.1,(X.support_edge_image_iff P Q e.1).mp e.2⟩
  invFun e := ⟨e.1,(X.support_edge_image_iff P Q e.1).mpr e.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def supportVertexImageEquiv (P : Set F) (Q : Set P) :
    (X.restrictFaces P).SupportVertex Q ≃ X.SupportVertex (faceImage P Q) where
  toFun v := ⟨v.1,by obtain ⟨e,b,h⟩ := v.2; exact ⟨X.supportEdgeImageEquiv P Q e,b,h⟩⟩
  invFun v := ⟨v.1,by obtain ⟨e,b,h⟩ := v.2; exact ⟨(X.supportEdgeImageEquiv P Q).symm e,b,h⟩⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- The complete actual flag rational spine reduction. -/
theorem flag_rational_spine
    (hdense : ∀ P : Set F, P.Nonempty →
      (Fintype.card (X.SupportEdge P) : ℤ) ≤ 3 * ((Fintype.card (X.SupportVertex P) : ℤ)-1)) :
    ∃ P : Set F, X.DefiningFaceSet P ∧ ((X.restrictFaces P).boundary2 (K:=ℚ)).ker = ⊥ := by
  classical
  apply X.rational_spine_of_redundancy
  intro P h
  apply (X.restrictFaces P).flag_rational_cycle_redundancy _ h
  intro Q hQ
  have he := Fintype.card_congr (X.supportEdgeImageEquiv P Q)
  have hv := Fintype.card_congr (X.supportVertexImageEquiv P Q)
  rw [he,hv]
  exact hdense (faceImage P Q) (faceImage_nonempty P Q hQ)

/-- The complete actual LM rational spine reduction. -/
theorem lm_rational_spine
    (hdense : ∀ P : Set F, P.Nonempty →
      (Fintype.card P : ℤ) < 2 * (Fintype.card (X.SupportVertex P) : ℤ)) :
    ∃ P : Set F, X.DefiningFaceSet P ∧ ((X.restrictFaces P).boundary2 (K:=ℚ)).ker = ⊥ := by
  classical
  apply X.rational_spine_of_redundancy
  intro P h
  apply (X.restrictFaces P).lm_rational_cycle_redundancy _ h
  intro Q hQ
  have hf := Fintype.card_congr (faceImageEquiv P Q)
  have hv := Fintype.card_congr (X.supportVertexImageEquiv P Q)
  rw [hf,hv]
  exact hdense (faceImage P Q) (faceImage_nonempty P Q hQ)

end TriComplex
end RandomThresholds
