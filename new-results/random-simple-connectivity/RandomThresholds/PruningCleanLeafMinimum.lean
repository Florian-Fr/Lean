import RandomThresholds.PruningMinimumNull

/-! One actual clean leaf already contradicts minimum face support:
add its genuine triangular cap, erase one old disk face, then
collapse its old neighbour along their private internal side.
This direct local proof does not require choosing a rational
orientation chain for the leaf sphere. -/
namespace RandomThresholds.Pruning
open Finset TriComplex
noncomputable section
set_option linter.unusedSectionVars false
variable {V E F : Type} (X : TriComplex V E F)
variable [DecidableEq E] [DecidableEq F]
variable (S : FaceState X.incident)

structure CleanLeafPair where
  patch : CappedPatch X
  face_inj : Function.Injective patch.g.face
  edgesOld : ∀ e, patch.g.edge e∈S.edges
  facesOld : ∀ f, f≠patch.cap → patch.g.face f∈S.faces
  neighbour : patch.F'
  neighbour_ne_cap : neighbour≠patch.cap
  neighbour_ne_pivot : neighbour≠patch.pivot
  shared : E
  shared_neighbour : X.incident shared (patch.g.face neighbour)
  privateEdge : ∀ f∈S.faces, X.incident shared f →
    f=patch.g.face patch.pivot ∨ f=patch.g.face neighbour
  cap_not_incident : ¬X.incident shared (patch.g.face patch.cap)

variable {X S}
namespace CleanLeafPair
variable (P : CleanLeafPair X S)
abbrev oldPivot := P.patch.g.face P.patch.pivot
abbrev cap := P.patch.g.face P.patch.cap
abbrev oldNeighbour := P.patch.g.face P.neighbour

theorem pivot_mem : P.oldPivot∈S.faces :=
  P.facesOld _ P.patch.different.symm

theorem neighbour_mem : P.oldNeighbour∈S.faces := P.facesOld _ P.neighbour_ne_cap

def swapped : FaceState X.incident where
  edges := S.edges
  faces := insert P.cap (S.faces.erase P.oldPivot)
  closed f hf e he := by
    rcases mem_insert.mp hf with rfl|hf
    · obtain ⟨i,hi⟩ := he
      have hp := P.patch.g.boundary_comm P.patch.cap i
      have heq : e=P.patch.g.edge (P.patch.Z.boundary P.patch.cap i).1 := by
        rw [← hi,hp]
      exact heq.symm ▸ P.edgesOld _
    · exact S.closed f (mem_erase.mp hf).2 e he

theorem swapped_card : P.swapped.faces.card≤S.faces.card := by
  change (insert P.cap (S.faces.erase P.oldPivot)).card≤_
  have h := card_insert_le P.cap (S.faces.erase P.oldPivot)
  rw [card_erase_of_mem P.pivot_mem] at h
  have hp : 0<S.faces.card := card_pos.mpr ⟨_,P.pivot_mem⟩
  omega

theorem swap : StateSwap X S P.swapped where
  sameEdges := rfl
  oldNull := by
    intro f
    by_cases hf : f.1=P.oldPivot
    · have H := P.patch.swapFace_null_new X (S:=S) (T:=P.swapped) rfl P.patch.pivot P.edgesOld
        (fun g hg => by
          by_cases hc : g=P.patch.cap
          · exact mem_insert.mpr (Or.inl (congrArg P.patch.g.face hc))
          · exact mem_insert.mpr (Or.inr (mem_erase.mpr
              ⟨fun he => hg (P.face_inj he),P.facesOld _ hc⟩))) P.pivot_mem
      have he : (⟨P.oldPivot,P.pivot_mem⟩ : StateFace X S) = f := Subtype.ext hf.symm
      rw [he] at H
      exact H
    · let g : StateFace X P.swapped := ⟨f.1,mem_insert.mpr (Or.inr (mem_erase.mpr ⟨hf,f.2⟩))⟩
      exact PathRel.triangle (X:=faceSwapComplex X (S:=S) (T:=P.swapped) rfl) g
  newNull := by
    intro f
    by_cases hf : f.1=P.cap
    · have H := P.patch.swapFace_null_old X (S:=S) (T:=P.swapped) rfl P.patch.cap P.edgesOld P.facesOld
        (mem_insert_self _ _)
      have he : (⟨P.cap,mem_insert_self _ _⟩ : StateFace X P.swapped) = f := Subtype.ext hf.symm
      rw [he] at H
      exact H
    · have h := (mem_insert.mp f.2).resolve_left hf
      exact PathRel.triangle (X:=stateComplex X S) ⟨f.1,(mem_erase.mp h).2⟩

theorem swapped_neighbour_mem : P.oldNeighbour∈P.swapped.faces :=
  mem_insert_of_mem (mem_erase.mpr ⟨fun h => P.neighbour_ne_pivot (P.face_inj h),P.neighbour_mem⟩)

def collapseNeighbour : FreeStep P.swapped where
  remove := {P.oldNeighbour}
  pivot := fun _ => P.shared
  sub f hf := (mem_singleton.mp hf).symm ▸ P.swapped_neighbour_mem
  incident f hf := (mem_singleton.mp hf).symm ▸ P.shared_neighbour
  unique := by
    intro f hf g hg hinc
    have hF := mem_singleton.mp hf
    rcases mem_insert.mp hg with hcap|hg
    · change X.incident P.shared g at hinc
      rw [hcap] at hinc
      exact (P.cap_not_incident hinc).elim
    · rcases P.privateEdge g (mem_erase.mp hg).2 hinc with hP|hN
      · exact ((mem_erase.mp hg).1 hP).elim
      · exact hN.trans hF.symm

def reduced := P.collapseNeighbour.reduced

def history : StateHistory X S P.reduced 1 :=
  .swap P.swap (.free P.collapseNeighbour (.nil _))

theorem reduced_card_lt : P.reduced.faces.card<S.faces.card := by
  change (P.swapped.faces \ {P.oldNeighbour}).card<S.faces.card
  rw [sdiff_singleton_eq_erase]
  exact (card_erase_lt_of_mem P.swapped_neighbour_mem).trans_le P.swapped_card

theorem reduced_keep {w : List (Dart E)} (he : ∀ d∈w,d.1∈S.edges)
    (hu : ∀ d∈w,d.1≠P.shared) :
    ∀ d∈w,d.1∈P.reduced.edges := by
  intro d hd
  change d.1∈S.edges \ ({P.oldNeighbour} : Finset F).image (fun _ => P.shared)
  rw [image_singleton,mem_sdiff,mem_singleton]
  exact ⟨he d hd,hu d hd⟩

end CleanLeafPair

theorem MinimumNullState.no_clean_leaf_pair {a : V} {w : List (Dart E)}
    (N : MinimumNullState X a w) (P : CleanLeafPair X N.state)
    (hu : ∀ d∈w,d.1≠P.shared) : False := by
  have he : ∀ d∈w,d.1∈N.state.edges := by
    obtain ⟨q,hq,hmap⟩ := N.null
    intro d hd
    rw [← hmap] at hd
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hd
    exact e.1.2
  exact (Nat.not_le_of_gt P.reduced_card_lt) (N.no_shrinking_history X P.history (P.reduced_keep he hu))

#print axioms CleanLeafPair.history
#print axioms MinimumNullState.no_clean_leaf_pair
end
end Pruning
end RandomThresholds
