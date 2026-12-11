module

public import TopologicalFLM.VerifiedFaceAlgebra
public import TopologicalFLM.RelabelFaceAlgebra
public import TopologicalFLM.SingularFaceProducts

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
open TopComb
open FieldMatrix
variable {F : Type} [Field F] [DecidableEq F]

/-- Additive simplicial-to-singular comparison, expressed using the canonical restriction.
The face words cover the complex once and induce compatible orders on all shared faces. -/
def AffineIsomorphism (F : Type) [Field F] : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (K : AbstractSimplicialComplex V) (ws : Facets V)
    (h : Presentation ws) (carried : ∀ w ∈ ws, w.toFinset ∈ K),
    (∀ a, a ∈ faces ws ↔ a ∈ K) → (ws.map List.toFinset).Nodup →
    (∀ w ∈ ws, w.Nodup) → ∀ d, Function.Bijective (singularToFaces (F := F) ws h carried d)

omit [DecidableEq F] in
theorem unital_eq_canonical {X : Type} [TopologicalSpace X] (u : HF F X 0) (hu : (coho u).Unital) :
    u = canonicalUnit F X :=
  ((canonicalUnit_unital F X).2 0 u).symm.trans (hu.1 0 (canonicalUnit F X))

private theorem reads_from_order {V : Type} [Fintype V] [LinearOrder V]
    (givenIso : AffineIsomorphism F) {K : AbstractSimplicialComplex V}
    (e : V → Label) (he : Function.Injective e) (ws : Facets V) (hfull : ∀ a, a ∈ faces ws ↔ a ∈ K)
    (simple : Simple (labeled e ws)) (u : HF F K.Realization 0) (hu : (coho u).Unital) (D : ℕ) :
    Nonempty (Reads (coho u) (faceOps F (labeled e ws)) D) := by
  rw [unital_eq_canonical u hu,ops_map e he]
  have hl : Lists K e (labeled e ws) := ⟨ws,rfl,hfull⟩
  have pres := presentation_unlabel he ws (presentation_of_lists hl simple)
  obtain ⟨uniq,vs,_,ho⟩ := simple
  have carried (w : List V) (hw : w ∈ ws) : w.toFinset ∈ K := by
    have hn := (ho _ (List.mem_map_of_mem hw)).1
    have hne : w.toFinset ≠ ∅ := fun h => hn (by simp [(List.toFinset_eq_empty_iff w).mp h])
    apply (hfull _).mp
    exact Finset.mem_erase.mpr ⟨hne,List.mem_toFinset.mpr (List.mem_map_of_mem hw)⟩
  have unique : (ws.map List.toFinset).Nodup := by
    have eq : (labeled e ws).map List.toFinset = (ws.map List.toFinset).map (Finset.image e) := by
      simp only [labeled,List.map_map];apply List.map_congr_left;intro w _;ext x;simp
    rw [eq] at uniq;exact List.Nodup.of_map _ uniq
  have noRep (w : List V) (hw : w ∈ ws) : w.Nodup := List.Nodup.of_map _ (ho _ (List.mem_map_of_mem hw)).2.1
  exact ⟨readsOfComparison ws (comparisonOfBijective ws pres carried (givenIso K ws pres carried hfull unique noRep)) D⟩

set_option maxHeartbeats 800000 in
def faceRingOfAffine [Fintype F] [Wire F] (h : Faithful F) (givenIso : AffineIsomorphism F) : FaceRing F where
  toLinearKit := linearKit h
  reads {V} _ dec {K} e he xs hl hs u hu D := by
    change Nonempty (Reads (coho u) (faceOps F (decodeFaces (encodeFaces xs))) D)
    rw [decode_encode]
    obtain ⟨ws,rfl,hfull⟩ := hl
    let ord := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
    let : LinearOrder V := ord
    have hd : ord.toDecidableEq = dec := Subsingleton.elim _ _
    apply reads_from_order givenIso e he ws _ hs u hu D
    change ∀ a, a ∈ @faces V ord.toDecidableEq ws ↔ a ∈ K
    rw [hd];exact hfull

/-- The only remaining mathematical hypothesis for Theorem 29(2) is degreewise bijectivity
of restriction to the ordered affine simplices of a full face presentation. -/
theorem theorem29_algebra_of_affine_bijective [Fintype F] [Wire F] (h : Faithful F)
    (givenIso : AffineIsomorphism F) (r : ℕ) (hr : 1 ≤ r) :
    Faithful (Output F) ∧ ∃ p k, ∀ {V : Type} [Fintype V] [DecidableEq V] {K : AbstractSimplicialComplex V},
    2 ≤ Fintype.card V → ∀ (e : V → Label), Function.Injective e → ∀ fs, Presents K fs →
      ∃ z : Output F, Executes p (coeff r) k (ringInput e fs) z ∧
      CorrectRing (linearKit h) (canonicalUnit F K.Realization) r z ∧
      Realizes (coho (canonicalUnit F K.Realization)) r z ∧
      Maximum (LengthAt (coho (canonicalUnit F K.Realization)) ((coho (canonicalUnit F K.Realization)).space r 1)) z.2.2 ∧
      (Full (coho (canonicalUnit F K.Realization)) r → Whole (coho (canonicalUnit F K.Realization)) z ∧
        Maximum (LengthAt (coho (canonicalUnit F K.Realization)) (fun _ => ⊤)) z.2.2) :=
  algebra_from_facets_canonical (faceRingOfAffine h givenIso) r hr

end TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
