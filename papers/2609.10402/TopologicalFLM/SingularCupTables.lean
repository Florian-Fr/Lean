module

public import TopologicalFLM.SingularFaceIsomorphism
public import TopologicalFLM.BettiProgram

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
open TopComb

open FieldMatrix CategoryTheory
variable {F : Type} [Field F]

/-- In the indicated bases, the entries returned for a pair of basis vectors
are exactly the coordinates of their cup product. -/
def RepresentsCupProducts (T : Table F) (D : ℕ) (width : ℕ → ℕ)
    (table : ℕ → ℕ → List (List (List F))) : Prop :=
  ∃ E : ∀ d, Vec F (width d) ≃ₗ[F] T.M d,
    ∀ (a b : Fin (D+1)) (i : Fin (width a)) (j : Fin (width b)),
      E (a.val+b.val) (read _ (entry [] (entry [] (table a b) i.val) j.val)) =
        T.mul (a.val+b.val) a b (E a (Pi.single i 1)) (E b (Pi.single j 1))

variable [DecidableEq F]

private theorem coords_single {V : Type} [DecidableEq V] (s : Facets V) (d : ℕ) (i : Fin (rank F s d)) :
    coordinatesEquiv s d (Pi.single i 1) =
      classOf s d _ (basisFaces_closed (F := F) s d _ (List.get_mem (basisFaces s d) i)) := by
  apply Subtype.ext
  rw [coordinates_value]
  apply congrArg (B F s d).mkQ
  unfold combine
  rw [Finset.sum_eq_single i]
  · simp [column]
  · intro j _ hne
    simp [Pi.single_eq_of_ne hne]
  · simp

private theorem ordered_products {V : Type} [Fintype V] [LinearOrder V] {K : AbstractSimplicialComplex V}
    {s : Facets V} (P : OrderedPresentation s K) (D : ℕ) :
    RepresentsCupProducts (coho (canonicalUnit F K.Realization)) D (rank F s) (productTable F s) := by
  let c := singularFaceComparison F P
  refine ⟨fun d => (coordinatesEquiv s d).trans (c.equiv d),fun a b i j => ?_⟩
  simp only [LinearEquiv.trans_apply,coords_single]
  let x := (basisFaces (F := F) s a).get i
  let y := (basisFaces (F := F) s b).get j
  have hx := basisFaces_closed (F := F) s a x (List.get_mem _ i)
  have hy := basisFaces_closed (F := F) s b y (List.get_mem _ j)
  apply Eq.trans _ (c.product a b x y hx hy)
  apply congrArg (c.equiv (a.val+b.val))
  apply Subtype.ext
  rw [coordinates_value]
  exact table_correct P.presentation a b i j

private theorem productTable_map {U V : Type} [DecidableEq U] [DecidableEq V]
    (e : U → V) (he : Function.Injective e) (s : Facets U) (a b : ℕ) :
    productTable F (labeled e s) a b = productTable F s a b := by
  simp only [productTable,basisFaces_map e he,productCoords,faceWidth,level_map,lower_map,
    incoming_map e he,cupVector_map e he]
  simp only [labeled,List.length_map]

private theorem labeled_products {V : Type} [Fintype V] [LinearOrder V] {K : AbstractSimplicialComplex V}
    {s : Facets V} (P : OrderedPresentation s K) (e : V → Label) (he : Function.Injective e) (D : ℕ) :
    RepresentsCupProducts (coho (canonicalUnit F K.Realization)) D (rank F (labeled e s)) (productTable F (labeled e s)) := by
  rw [show rank F (labeled e s) = rank F s from funext fun d => congrArg List.length (basisFaces_map e he s d),
    show productTable F (labeled e s) = productTable F s from funext fun a => funext fun b => productTable_map e he s a b]
  exact ordered_products P D

/-- The columns and product coordinates printed by the full-face program describe the
actual singular cup product, for every valid input ordering and injective labeling. -/
theorem allTables_singular_products {V : Type} [Fintype V] [DecidableEq V] {K : AbstractSimplicialComplex V}
    {e : V → Label} (he : Function.Injective e) {xs : Raw} (hl : Lists K e xs) :
    let z := allTables F xs
    RepresentsCupProducts (coho (canonicalUnit F K.Realization)) z.1
      (fun d => (entry [] z.2.1 d).length) (fun a b => entry [] (entry [] z.2.2 a) b) := by
  let s := normalize xs
  let D := dimension s
  obtain ⟨ws,eq,full⟩ := hl.normalize he
  obtain ⟨ord,P⟩ := inputVertexOrder e he ws full (show Simple (labeled e ws) from by rw [eq];exact simple_norm xs)
  have result : RepresentsCupProducts (coho (canonicalUnit F K.Realization)) D (rank F s) (productTable F s) := by
    dsimp only [s]
    rw [← eq]
    exact @labeled_products F _ _ V _ ord K ws P e he D
  have widths : (fun d => (entry [] (enum (D+1) (basisFaces (F := F) s)) d).length) = rank F s := by
    funext d
    by_cases hd : d < D+1
    · exact congrArg List.length (entry_enum [] (D+1) (basisFaces (F := F) s) ⟨d,hd⟩)
    · have beyond : dimension s < d := by change D < d;omega
      rw [(above_dimension (F := F) s d beyond).2.1]
      simp [entry,List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt hd :
        (enum (D+1) (basisFaces (F := F) s)).length ≤ d)]
  change RepresentsCupProducts _ D _ _
  dsimp only [allTables,tables]
  rw [widths]
  obtain ⟨E,hE⟩ := result
  refine ⟨E,fun a b i j => ?_⟩
  change E _ (read _ (entry [] (entry [] (entry [] (entry [] (enum (D+1) (fun a => enum (D+1) (productTable F s a))) a.val) b.val) i.val) j.val)) = _
  rw [entry_enum,entry_enum]
  exact hE a b i j

/-- One polynomial-time bit program prints the full cohomology algebra for each fixed finite field. -/
theorem allTables_bit_program [Fintype F] :
    letI : Wire F := finiteWire F
    BitPoly (allTables F) := by
  let : Wire F := finiteWire F
  exact (poly_iff_bits _).mp (allTables_poly (finiteWire_faithful F))

end TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
