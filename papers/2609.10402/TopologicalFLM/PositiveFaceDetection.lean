module

public import TopologicalFLM.CellularBetti
public import TopologicalFLM.InputVertexOrder
public import TopologicalFLM.DegreeZeroComparison
public import TopologicalFLM.FacetAlgebraComparison

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
open TopComb

open CategoryTheory FieldMatrix
variable {F : Type} [Field F] [DecidableEq F]

/-- A nonzero singular class in a positive degree of positive Betti number is detected
by evaluation on affine faces, up to coboundary. Only globally ordered presentations enter. -/
def PositiveDetection (F : Type) [Field F] [DecidableEq F] : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] {K : AbstractSimplicialComplex V}
    {fs : Facets V} (P : OrderedPresentation fs K) (d : ℕ), 0 < d → 0 < rank F fs d →
      Function.Injective (singularToFaces (F := F) fs P.presentation P.carried d)

theorem affine_bijective_of_zero_betti {V : Type} [LinearOrder V] {K : AbstractSimplicialComplex V}
    {fs : Facets V} (P : OrderedPresentation fs K) (d : ℕ) (hd : rank F fs d = 0) :
    Function.Bijective (singularToFaces (F := F) fs P.presentation P.carried d) := by
  have : Subsingleton (Vec F (rank F fs d)) := by rw [hd];infer_instance
  have := (coordinatesEquiv (F := F) fs d).symm.injective.subsingleton
  have sur : Function.Surjective (singularToFaces (F := F) fs P.presentation P.carried d) :=
    fun _ => ⟨0,Subsingleton.elim ..⟩
  exact ⟨(affine_injective_iff_surjective P d).mpr sur,sur⟩

theorem affine_of_positive_detection {V : Type} [Fintype V] [LinearOrder V] {K : AbstractSimplicialComplex V}
    {fs : Facets V} (detect : PositiveDetection F) (P : OrderedPresentation fs K) (d : ℕ) :
    Function.Bijective (singularToFaces (F := F) fs P.presentation P.carried d) := by
  cases d with
  | zero => exact singularToFaces_zero_bijective fs P.presentation P.carried P.full
  | succ n =>
    rcases Nat.eq_zero_or_pos (rank F fs (n+1)) with hz | hp
    · exact affine_bijective_of_zero_betti P _ hz
    have hinj := detect P (n+1) (by omega) hp
    exact ⟨hinj,(affine_injective_iff_surjective P _).mp hinj⟩

private theorem reads_ordered {V : Type} [Fintype V] [LinearOrder V] {K : AbstractSimplicialComplex V}
    {ws : Facets V} (P : OrderedPresentation ws K) (detect : PositiveDetection F) (D : ℕ) :
    Nonempty (Reads (coho (canonicalUnit F K.Realization)) (faceOps F ws) D) :=
  ⟨readsOfComparison ws (comparisonOfBijective ws P.presentation P.carried
    (affine_of_positive_detection detect P)) D⟩

def faceRingOfPositive [Fintype F] [Wire F] (faith : Faithful F) (detect : PositiveDetection F) : FaceRing F where
  toLinearKit := linearKit faith
  reads {V} _ dec {K} e he xs hl hs u hu D := by
    change Nonempty (Reads (coho u) (faceOps F (decodeFaces (encodeFaces xs))) D)
    rw [decode_encode]
    obtain ⟨ws,rfl,full⟩ := hl
    obtain ⟨ord,P⟩ := inputVertexOrder e he ws full hs
    rw [unital_eq_canonical u hu,ops_map e he]
    let : LinearOrder V := ord
    have hd : dec = ord.toDecidableEq := Subsingleton.elim _ _
    rw [hd]
    exact @reads_ordered F _ _ V _ ord K ws P detect D

/-- Positive-degree affine detection implies the full facet-input algebra and cup-length theorem. -/
theorem theorem29_algebra_of_positive_detection [Fintype F] [Wire F] (faith : Faithful F)
    (detect : PositiveDetection F) (r : ℕ) (hr : 1 ≤ r) :
    Faithful (Output F) ∧ ∃ p k, ∀ {V : Type} [Fintype V] [DecidableEq V] {K : AbstractSimplicialComplex V},
    2 ≤ Fintype.card V → ∀ (e : V → Label), Function.Injective e → ∀ fs, Presents K fs →
      ∃ z : Output F, Executes p (coeff r) k (ringInput e fs) z ∧
      CorrectRing (linearKit faith) (canonicalUnit F K.Realization) r z ∧
      Realizes (coho (canonicalUnit F K.Realization)) r z ∧
      Maximum (LengthAt (coho (canonicalUnit F K.Realization)) ((coho (canonicalUnit F K.Realization)).space r 1)) z.2.2 ∧
      (Full (coho (canonicalUnit F K.Realization)) r → Whole (coho (canonicalUnit F K.Realization)) z ∧
        Maximum (LengthAt (coho (canonicalUnit F K.Realization)) (fun _ => ⊤)) z.2.2) :=
  algebra_from_facets_canonical (faceRingOfPositive faith detect) r hr

end TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
