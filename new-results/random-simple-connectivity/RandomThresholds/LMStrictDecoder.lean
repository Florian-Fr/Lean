import RandomThresholds.LMStrictAtlasWitness
import RandomThresholds.OrdinaryLiteralCatalogue
import RandomThresholds.LocalGlobalMergerAtlasEntropy
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds

/-- Every decoded raw triple of cardinality three is a genuine LM coordinate;
other possible malformed catalogue candidates are discarded. -/
def lmAtlasCoordinates {n : ℕ} (U : Finset (Finset (Fin n))) : Finset (LMTestCoord n) :=
  univ.filter (fun t => t.val∈U)

theorem lmAtlasCoordinates_exact {n : ℕ} (T : Finset (LMTestCoord n)) :
    lmAtlasCoordinates (T.image Subtype.val)=T := by
  ext t
  simp only [lmAtlasCoordinates,mem_filter,mem_univ,true_and,mem_image]
  constructor
  · rintro ⟨u,hu,he⟩
    exact (Subtype.ext he : u=t) ▸ hu
  · intro ht
    exact ⟨t,ht,rfl⟩

def lmStrictDecode (n cap q W H : ℕ)
    (a : BoundedOrdinaryMergerAtlas 2000000 cap q W H) (l : Fin W→Fin n) :
    Finset (LMTestCoord n) := lmAtlasCoordinates (boundedOrdinaryMergerTriangles a l)

theorem lm_strict_bounded_supplier {n M cap : ℕ} (Y : Set (Finset (Fin n)))
    {F : Finset (Finset (Fin n))} {T : Finset (LMTestCoord n)}
    (h : LMTopEligible Y M (fun _=>0) F T) (hq : F.card≤cap) (hH : T.card-2*(F.card-1)≤cap^3) :
    ∃ (a : BoundedOrdinaryMergerAtlas 2000000 cap F.card (T.biUnion Subtype.val).card (T.card-2*(F.card-1)))
      (l : Fin (T.biUnion Subtype.val).card→Fin n),
      lmStrictDecode n cap _ _ _ a l=T ∧ univ.image l=T.biUnion Subtype.val := by
  obtain ⟨I,hI,test,U,E,hpos,hW,hm,hsize,hextra,hLost,hErase,hTests,hTest,hExtra,hRange,hmiss,hall⟩ :=
    lm_strict_literal_atlas Y h
  letI : Fintype I := hI
  letI : DecidableEq I := Classical.decEq _
  let V := T.biUnion Subtype.val
  let q := F.card
  let H := T.card-2*(q-1)
  let D := mergerRoleBudget 2000000 q H
  have hv : V=(univ.image test∪E).biUnion id := by
    rw [hTests]
    exact lmTestCoords_labels T
  have hrep : U.vertexCount test+3*E.card-V.card≤D := by
    change U.vertexCount test+3*E.card≤q+D at hsize
    change q≤V.card at hW
    omega
  obtain ⟨a,l,hl,hdec⟩ := ordinary_literal_bounded_atlas test U E hTest hExtra V hv hRange q D hm hextra hsize hrep hErase
  let code : BoundedOrdinaryMergerAtlas 2000000 cap q V.card H := ⟨⟨a,hpos⟩,hq,hH⟩
  refine ⟨code,l,?_,hl⟩
  change lmAtlasCoordinates (boundedOrdinaryTriangles a l)=T
  rw [hdec,hTests,lmAtlasCoordinates_exact]

end RandomThresholds
