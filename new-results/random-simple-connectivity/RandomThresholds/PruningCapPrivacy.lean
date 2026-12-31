import RandomThresholds.PruningGeometricPhase

/-! Actual interior-edge privacy survives simultaneous cap exchange. A
new cap edge must occur in its own old oriented disk (nonzero boundary
coefficient), so disjoint clean disks prevent foreign caps from using
an old private interior edge. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning
open TriComplex SimpleGraph
variable {V E F : Type} [DecidableEq E] [DecidableEq F] [DecidableEq V] [Fintype E] [Fintype F]
variable (X : TriComplex V E F) {S : FaceState X.incident}
variable (C : CapSwap S (X.faceChain (K := ℚ)))

theorem CapSwap.cap_edge_has_disk_face (i : OldFace S) (hi : i ∈ C.P)
    (e : E) (he : X.incident e (C.cap i)) :
    ∃ j ∈ C.D i, X.incident e j.1 := by
  classical
  by_contra hn
  push Not at hn
  have hz : X.faceChain (K := ℚ) (C.cap i) e = 0 := by
    rw [C.capBoundary i hi,patchBoundary]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_eq_zero fun j hj => by
      rw [(X.faceChain_apply_eq_zero_iff (K := ℚ) j.1 e).mpr (hn j hj),mul_zero]
  exact ((X.faceChain_apply_eq_zero_iff (K := ℚ) (C.cap i) e).mp hz) he

/-- Old geometrically clean interior edges occur only in the same disk
in the original state, and not in that disk's cap. -/
structure OldDiskPrivacy where
  privateOld : ∀ i ∈ C.P,
    ∀ f g : {f : F // f ∈ (C.D i).image Subtype.val},
    f ≠ g → ∀ e, (∀ t, X.incident e t.1 ↔ t = f ∨ t = g) →
    ∀ t ∈ S.faces, X.incident e t → t ∈ (C.D i).image Subtype.val
  notOwnCap : ∀ i ∈ C.P,
    ∀ f g : {f : F // f ∈ (C.D i).image Subtype.val},
    f ≠ g → ∀ e, (∀ t, X.incident e t.1 ↔ t = f ∨ t = g) →
    ¬ X.incident e (C.cap i)

variable (P : OldDiskPrivacy X C)

include P
theorem OldDiskPrivacy.newPrivate
    (i : OldFace S) (hi : i ∈ C.P)
    (f g : {f : F // f ∈ (C.D i).image Subtype.val})
    (hne : f ≠ g) (e : E) (hex : ∀ t, X.incident e t.1 ↔ t = f ∨ t = g)
    (t : F) (ht : t ∈ C.newState.faces) (hit : X.incident e t) :
    t ∈ (C.D i).image Subtype.val := by
  change t ∈ C.newFaces at ht
  rw [C.newFaces_eq] at ht
  rcases Finset.mem_union.mp ht with h|h
  · exact P.privateOld i hi f g hne e hex t (Finset.mem_sdiff.mp h).1 hit
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    by_cases heq : j = i
    · subst j
      exact False.elim (P.notOwnCap i hi f g hne e hex hit)
    · obtain ⟨k,hk,hik⟩ := C.cap_edge_has_disk_face X j hj e hit
      have hin := P.privateOld i hi f g hne e hex k.1 k.2 hik
      obtain ⟨k',hk',he⟩ := Finset.mem_image.mp hin
      have he' : k' = k := Subtype.ext he
      subst k'
      exact False.elim (Finset.disjoint_left.mp (C.disjoint hi hj (Ne.symm heq)) hk' hk)

/-- The post-swap private-edge condition is a theorem of old clean
interior privacy and connectedness, not an extra condition on new caps. -/
theorem OldDiskPrivacy.cleanDualData (hc : ∀ i ∈ C.P,
    (exclusiveDual (fun e (f : {f : F // f ∈ (C.D i).image Subtype.val}) => X.incident e f.1)).Connected) :
    CleanDiskDualData X C := ⟨hc,P.newPrivate X C⟩

#print axioms CapSwap.cap_edge_has_disk_face
#print axioms OldDiskPrivacy.cleanDualData
end RandomThresholds.Pruning
