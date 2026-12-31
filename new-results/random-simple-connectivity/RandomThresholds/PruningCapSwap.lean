import RandomThresholds.PruningChains
import RandomThresholds.PruningFreeStep
import RandomThresholds.PruningBranchRelators

/-! Actual finite-face state cap exchange. The cap label is neither assumed
new nor assumed distinct: both follow from independent old rational
boundary columns and disjoint nontrivial oriented disk chains.
The geometric origin of each oriented disk-chain equality is explicit. -/
namespace RandomThresholds.Pruning

open scoped BigOperators

variable {E F : Type*} [DecidableEq F] {inc : E → F → Prop}
variable (S : FaceState inc)

abbrev OldFace := {f : F // f ∈ S.faces}

/-- The rational two-cycle space of a finite state, with its actual face
indices and rational edge-boundary columns. -/
noncomputable def stateBoundaryMap (B : F → E → ℚ) :
    (OldFace S →₀ ℚ) →ₗ[ℚ] (E → ℚ) :=
  faceBoundaryMap (fun f : OldFace S => B f.1)

/-- Each retained old disk is an oriented chain whose boundary equals its
genuine triangular cap, with private pivot and nonzero coefficients. -/
structure CapSwap (B : F → E → ℚ) where
  P : Finset (OldFace S)
  D : OldFace S → Finset (OldFace S)
  c : OldFace S → OldFace S → ℚ
  cap : OldFace S → F
  disjoint : (P : Set (OldFace S)).PairwiseDisjoint D
  pivot : ∀ i ∈ P, i ∈ D i
  nonzero : ∀ i ∈ P, ∀ j ∈ D i, c i j ≠ 0
  nontrivial : ∀ i ∈ P, 2 ≤ (D i).card
  capBoundary : ∀ i ∈ P, B (cap i) = patchBoundary (fun f : OldFace S => B f.1) (D i) (c i)
  capEdges : ∀ i ∈ P, ∀ e, inc e (cap i) → e ∈ S.edges

variable {S} {B : F → E → ℚ} (C : CapSwap S B)

theorem CapSwap.cap_injOn (hB : LinearIndependent ℚ (fun f : OldFace S => B f.1)) :
    Set.InjOn C.cap (C.P : Set (OldFace S)) := by
  intro i hi j hj he
  by_contra hij
  have hdis := C.disjoint hi hj hij
  have hn := disjoint_patch_boundary_ne (fun f : OldFace S => B f.1) hB
    (C.D i) (C.D j) (C.c i) (C.c j) hdis i (C.pivot i hi)
    (C.nonzero i hi i (C.pivot i hi)) 1
  apply hn
  rw [← C.capBoundary i hi, ← C.capBoundary j hj, he, one_smul]

/-- The cap cannot already be an old face: its expression as a nontrivial
oriented disk chain would give a nonzero rational 2-cycle. -/
theorem CapSwap.cap_not_old (hB : LinearIndependent ℚ (fun f : OldFace S => B f.1))
    (i : OldFace S) (hi : i ∈ C.P) : C.cap i ∉ S.faces := by
  classical
  intro hcap
  let g : OldFace S := ⟨C.cap i,hcap⟩
  have hother : ∃ f ∈ C.D i, f ≠ g := by
    by_cases hg : g ∈ C.D i
    · exact exists_other_row (C.D i) (C.nontrivial i hi) hg
    · exact ⟨i,C.pivot i hi,fun h => hg (h ▸ C.pivot i hi)⟩
  obtain ⟨f,hf,hfg⟩ := hother
  rw [linearIndependent_iff'] at hB
  let w : OldFace S → ℚ := fun j =>
    (if j ∈ C.D i then C.c i j else 0) - if j = g then 1 else 0
  have hz : ∑ j, w j • B j.1 = 0 := by
    simp only [w,sub_smul,Finset.sum_sub_distrib]
    have h₁ : ∑ j : OldFace S, (if j ∈ C.D i then C.c i j else 0) • B j.1 =
        patchBoundary (fun f : OldFace S => B f.1) (C.D i) (C.c i) := by
      simp [patchBoundary]
      have hsub : C.D i ⊆ S.faces.attach := fun j _ => Finset.mem_attach _ _
      rw [Finset.inter_eq_right.mpr hsub]
    have h₂ : ∑ j : OldFace S, (if j = g then (1:ℚ) else 0) • B j.1 = B g.1 := by
      simp
    rw [h₁,h₂,← C.capBoundary i hi]
    exact sub_self _
  have hfzero := hB Finset.univ w hz f (Finset.mem_univ f)
  exact C.nonzero i hi f hf (by simpa [w,hf,hfg] using hfzero)

/-- Reindex the actual old faces, replacing a pivot label by its new cap. -/
def CapSwap.newIndex (f : OldFace S) : F :=
  if f ∈ C.P then C.cap f else f.1

noncomputable def CapSwap.newFaces : Finset F := Finset.univ.image C.newIndex

/-- The resulting actual finite state retains the entire old graph and
precisely the reindexed face labels. -/
noncomputable def CapSwap.newState : FaceState inc where
  edges := S.edges
  faces := C.newFaces
  closed := by
    intro f hf e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    by_cases hi : i ∈ C.P
    · exact C.capEdges i hi e (by simpa [CapSwap.newIndex,hi] using he)
    · exact S.closed i.1 i.2 e (by simpa [CapSwap.newIndex,hi] using he)

theorem CapSwap.newIndex_injective (hB : LinearIndependent ℚ (fun f : OldFace S => B f.1)) :
    Function.Injective C.newIndex := by
  intro i j h
  by_cases hi : i ∈ C.P <;> by_cases hj : j ∈ C.P
  · exact C.cap_injOn hB hi hj (by simpa [CapSwap.newIndex,hi,hj] using h)
  · have hh : C.cap i = j.1 := by simpa [CapSwap.newIndex,hi,hj] using h
    exact False.elim (C.cap_not_old hB i hi (hh.symm ▸ j.2))
  · have hh : i.1 = C.cap j := by simpa [CapSwap.newIndex,hi,hj] using h
    exact False.elim (C.cap_not_old hB j hj (hh ▸ i.2))
  · exact Subtype.ext (by simpa [CapSwap.newIndex,hi,hj] using h)

/-- Every actual new face has a unique original index. -/
noncomputable def CapSwap.indexEquiv (hB : LinearIndependent ℚ (fun f : OldFace S => B f.1)) :
    OldFace S ≃ OldFace C.newState :=
  Equiv.ofBijective (fun i => ⟨C.newIndex i,Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩)
    ⟨fun i j h => C.newIndex_injective hB (congrArg Subtype.val h),
     fun f => by
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp f.2
      exact ⟨i,Subtype.ext hi⟩⟩

theorem CapSwap.newState_card (hB : LinearIndependent ℚ (fun f : OldFace S => B f.1)) :
    C.newState.faces.card = S.faces.card := by
  change C.newFaces.card = S.faces.card
  unfold CapSwap.newFaces
  rw [Finset.card_image_of_injective _ (C.newIndex_injective hB),Finset.card_univ]
  simp

/-- The actual reindexed boundary columns of the new finite state are
independent. No unused old index is discarded or duplicated. -/
theorem CapSwap.newState_linearIndependent
    (hB : LinearIndependent ℚ (fun f : OldFace S => B f.1)) :
    LinearIndependent ℚ (fun f : OldFace C.newState => B f.1) := by
  have h := cappedBoundaries_linearIndependent
    (fun f : OldFace S => B f.1) C.P C.D C.c hB C.disjoint
    (fun i hi => ⟨C.pivot i hi,C.nonzero i hi i (C.pivot i hi)⟩)
  apply (linearIndependent_equiv (C.indexEquiv hB)).mp
  have heq : (fun f : OldFace C.newState => B f.1) ∘ C.indexEquiv hB =
      cappedBoundaries (fun f : OldFace S => B f.1) C.P C.D C.c := by
    funext i
    change B (C.newIndex i) = _
    by_cases hi : i ∈ C.P
    · simpa [CapSwap.newIndex,cappedBoundaries,hi] using C.capBoundary i hi
    · simp [CapSwap.newIndex,cappedBoundaries,hi]
  rwa [heq]

/-- The actual rational second boundary kernel remains zero after the
cap exchange. This is the two-dimensional chain-space condition. -/
theorem CapSwap.newState_ker_bot
    (hB : LinearMap.ker (stateBoundaryMap S B) = ⊥) :
    LinearMap.ker (stateBoundaryMap C.newState B) = ⊥ := by
  apply (faceBoundaryMap_ker_bot_iff _).mpr
  exact C.newState_linearIndependent ((faceBoundaryMap_ker_bot_iff _).mp hB)

/-- The actual pivot and cap label sets. -/
def CapSwap.pivotLabels : Finset F := C.P.image Subtype.val

def CapSwap.capLabels : Finset F := C.P.image C.cap

theorem CapSwap.newFaces_eq :
    C.newFaces = (S.faces \ C.pivotLabels) ∪ C.capLabels := by
  classical
  ext f
  constructor
  · intro hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    by_cases hi : i ∈ C.P
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨i,hi,by simp [CapSwap.newIndex,hi]⟩
    · apply Finset.mem_union_left
      simp only [CapSwap.newIndex,hi,ite_false]
      refine Finset.mem_sdiff.mpr ⟨i.2,?_⟩
      intro he
      obtain ⟨j,hj,hje⟩ := Finset.mem_image.mp he
      exact hi (Subtype.ext hje ▸ hj)
  · intro hf
    rcases Finset.mem_union.mp hf with hf|hf
    · obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hf
      let i : OldFace S := ⟨f,hm⟩
      have hi : i ∉ C.P := fun hi => hn (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ i,by simp [CapSwap.newIndex,hi,i]⟩
    · obtain ⟨i,hi,hif⟩ := Finset.mem_image.mp hf
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ i,by simp [CapSwap.newIndex,hi,hif]⟩

/-- Within each old disk, exactly its chosen pivot is missing after the
cap exchange: no other pivot can lie in it, and the new cap labels lie
outside the entire old face set. -/
theorem CapSwap.disk_remaining
    (hB : LinearIndependent ℚ (fun f : OldFace S => B f.1))
    (i : OldFace S) (hi : i ∈ C.P) :
    ((C.D i).image Subtype.val) ∩ C.newState.faces =
      ((C.D i).image Subtype.val).erase i.1 := by
  classical
  ext f
  constructor
  · intro hf
    obtain ⟨hd,hnew⟩ := Finset.mem_inter.mp hf
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hd
    change j.1 ∈ C.newFaces at hnew
    rw [C.newFaces_eq] at hnew
    rcases Finset.mem_union.mp hnew with h|h
    · refine Finset.mem_erase.mpr ⟨?_,Finset.mem_image.mpr ⟨j,hj,rfl⟩⟩
      intro heq
      exact (Finset.mem_sdiff.mp h).2 (Finset.mem_image.mpr ⟨i,hi,heq.symm⟩)
    · obtain ⟨k,hk,hke⟩ := Finset.mem_image.mp h
      exact False.elim (C.cap_not_old hB k hk (hke.symm ▸ j.2))
  · intro hf
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hf
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hm
    refine Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨j,hj,rfl⟩,?_⟩
    change j.1 ∈ C.newFaces
    rw [C.newFaces_eq]
    apply Finset.mem_union_left
    refine Finset.mem_sdiff.mpr ⟨j.2,?_⟩
    intro hp
    obtain ⟨k,hk,hke⟩ := Finset.mem_image.mp hp
    have he : k = j := Subtype.ext hke
    subst k
    have hji : j ≠ i := fun h => hne (congrArg Subtype.val h)
    exact Finset.disjoint_left.mp (C.disjoint hi hk hji.symm) hj (C.pivot j hk)

/-- If a nontrivial disk has at least three old faces, its remaining
disk faces after the cap exchange have cardinality at least two. -/
theorem CapSwap.disk_remaining_card
    (hB : LinearIndependent ℚ (fun f : OldFace S => B f.1))
    (i : OldFace S) (hi : i ∈ C.P)
    (hthree : 3 ≤ (C.D i).card) :
    2 ≤ (((C.D i).image Subtype.val) ∩ C.newState.faces).card := by
  rw [C.disk_remaining hB i hi, Finset.card_erase_of_mem
    (Finset.mem_image.mpr ⟨i,C.pivot i hi,rfl⟩),
    Finset.card_image_of_injective _ Subtype.val_injective]
  omega

#print axioms CapSwap.cap_injOn
#print axioms CapSwap.cap_not_old
#print axioms CapSwap.indexEquiv
#print axioms CapSwap.newState_card
#print axioms CapSwap.newState_linearIndependent
#print axioms CapSwap.newState_ker_bot
#print axioms CapSwap.newFaces_eq
#print axioms CapSwap.disk_remaining_card

end RandomThresholds.Pruning
