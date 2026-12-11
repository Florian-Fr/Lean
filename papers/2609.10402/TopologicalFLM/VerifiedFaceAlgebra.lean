module

public import TopologicalFLM.FaceBasisComparison
public import TopologicalFLM.CohomologyUnit

@[expose] public section
namespace TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
open TopComb
open FieldMatrix
variable {F : Type} [Field F] [DecidableEq F]

/-- One uniform computation returns the representative columns and every table up to degree D. -/
def tables (F : Type) [Field F] [DecidableEq F] (x : Raw × ℕ) :=
  let fs := normalize x.1
  let n := x.2+1
  (enum n (basisFaces (F := F) fs),enum n (fun a => enum n (productTable F fs a)))

section Cost
variable [Fintype F] [Wire F]
theorem tables_poly (h : Faithful F) : Poly (tables F) := by
  have fs : Poly (fun x : Raw × ℕ => normalize x.1) := normalize_poly.comp left
  exact (poly_enum right.inc (basisFaces_poly ⟨[]⟩ label_faithful h (fs.comp left) right)).pair
    (poly_enum right.inc (poly_enum (right.inc.comp left)
      (productTable_poly ⟨[]⟩ label_faithful h (fs.comp left.fst) left.snd right)))
end Cost

/-- The program also has polynomial bit cost without fixing an encoding of the field in advance. -/
@[instance_reducible] noncomputable def finiteWire (F : Type) [Fintype F] : Wire F := ⟨fun a => enc (Fintype.equivFin F a).val⟩
theorem finiteWire_faithful (F : Type) [Fintype F] : @Faithful F (finiteWire F) := by
  intro a b hab
  exact (Fintype.equivFin F).injective (Fin.ext (nat_faithful hab))

theorem finite_field_face_program (F : Type) [Field F] [DecidableEq F] [Fintype F] :
    letI : Wire F := finiteWire F
    Poly (tables F) := by
  let : Wire F := finiteWire F
  exact tables_poly (finiteWire_faithful F)

theorem tables_basis {V : Type} [DecidableEq V] {K : AbstractSimplicialComplex V}
    {e : V → Label} (he : Function.Injective e) {ls : Raw} (hl : Lists K e ls) (D : ℕ) (i : Fin (D+1)) :
    let fs := normalize ls
    let v := entry [] (tables F (ls,D)).1 i.val
    let b : Columns F := incoming (lower fs i) (level fs i)
    space (faceWidth fs i) v ≤ Z F fs i ∧ B F fs i ≤ Z F fs i ∧
      qspan (faceWidth fs i) b v = Hspace F fs i ∧ LinearIndependent F (qcol (faceWidth fs i) b v) := by
  dsimp only [tables];rw [entry_enum]
  exact ⟨reps_cycles ..,boundaries_cycles (normalized_presentation he hl) _,basisFaces_spec ..⟩

theorem tables_product {V : Type} [DecidableEq V] {K : AbstractSimplicialComplex V}
    {e : V → Label} (he : Function.Injective e) {ls : Raw} (hl : Lists K e ls) (D : ℕ) (a b : Fin (D+1))
    (i : Fin (rank F (normalize ls) a)) (j : Fin (rank F (normalize ls) b)) :
    let fs := normalize ls
    let xy := entry [] (entry [] (tables F (ls,D)).2 a.val) b.val
    let c := entry [] (entry [] xy i.val) j.val
    let v := (basisFaces fs a).get i
    let w := (basisFaces fs b).get j
    (B F fs (a.val+b.val)).mkQ (combine (faceWidth fs (a.val+b.val)) (basisFaces fs (a.val+b.val)) (read _ c)) =
      (B F fs (a.val+b.val)).mkQ (read _ (cupVector fs a b v w)) := by
  dsimp only [tables];rw [entry_enum,entry_enum]
  exact table_correct (normalized_presentation he hl) a b i j

/-- The remaining input concerns the realization of the complex and its singular cup product. -/
def SingularComparison (F : Type) [Field F] :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {J : AbstractSimplicialComplex V}
    (e : V → Label) (_ : Function.Injective e) (xs : Raw) (hl : Lists J e xs) (hs : Simple xs)
    (u : HF F J.Realization 0), (coho u).Unital →
      Nonempty (Comparison xs (coho u) (presentation_of_lists hl hs))

noncomputable def faceRing [Fintype F] [Wire F] (h : Faithful F) (hc : SingularComparison F) : FaceRing F where
  toLinearKit := linearKit h
  reads e he xs hl hs u hu D := by
    change Nonempty (Reads (coho u) (faceOps F (decodeFaces (encodeFaces xs))) D)
    rw [decode_encode]
    exact (hc e he xs hl hs u hu).map (fun c => readsOfComparison xs c D)

theorem theorem29_algebra_of_comparison [Fintype F] [Wire F] (h : Faithful F)
    (hc : SingularComparison F) (r : ℕ) (hr : 1 ≤ r) :
    Faithful (Output F) ∧ ∃ p k, ∀ {V : Type} [Fintype V] [DecidableEq V] {K : AbstractSimplicialComplex V},
    2 ≤ Fintype.card V → ∀ (e : V → Label), Function.Injective e → ∀ fs, Presents K fs →
      ∃ z : Output F, Executes p (coeff r) k (ringInput e fs) z ∧
      CorrectRing (linearKit h) (canonicalUnit F K.Realization) r z ∧
      Realizes (coho (canonicalUnit F K.Realization)) r z ∧
      Maximum (LengthAt (coho (canonicalUnit F K.Realization)) ((coho (canonicalUnit F K.Realization)).space r 1)) z.2.2 ∧
      (Full (coho (canonicalUnit F K.Realization)) r → Whole (coho (canonicalUnit F K.Realization)) z ∧
        Maximum (LengthAt (coho (canonicalUnit F K.Realization)) (fun _ => ⊤)) z.2.2) :=
  algebra_from_facets_canonical (faceRing h hc) r hr

end TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
