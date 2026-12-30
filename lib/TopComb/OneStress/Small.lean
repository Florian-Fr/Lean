module

public import TopComb.OneStress.Core

/-!
# The minimal vertex count

On n + 3 vertices all pairs are edges. Each missing face A is one
side of a partition. The facets omit one vertex on each side.
-/

@[expose] public section

noncomputable section

open TopComb.FaceRing TopComb.GTheorem TopComb.GNumbers TopComb.TriangulatedSurfaces
open PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex Finset Module
open scoped Classical

namespace TopComb.OneStress

variable {ι k : Type*} [Field k] [CharP k 2] [DecidableEq ι] [Fintype ι]
  {K L : PreAbstractSimplicialComplex ι} {n : ℕ}

variable {A B F : Finset ι} {a b x y : ι}

/-- A join of the boundaries of simplices of dimensions at least two. -/
def BoundaryJoin (K : PreAbstractSimplicialComplex ι) (n : ℕ) : Prop :=
  ∃ A B : Finset ι, Disjoint A B ∧ A ∪ B = verts K ∧
    3 ≤ A.card ∧ 3 ≤ B.card ∧ A.card + B.card = n+3 ∧
    ∀ T, T ∈ K ↔ T.Nonempty ∧ T ⊆ verts K ∧ ¬ A ⊆ T ∧ ¬ B ⊆ T

namespace Prime

variable (H : Prime k K n) (hm : (verts K).card = n+3)
include H hm

theorem complete (hx : x ∈ verts K) (hy : y ∈ verts K) : {y,x} ∈ K := by
  by_cases he : y = x
  · subst y; simpa using (vertex.mp hx)
  have hall : verts (K.link {x}) = (verts K).erase x := by
    refine eq_of_subset_of_card_le (fun z hz => ?_) ?_
    · obtain ⟨a,b,_⟩ := at_link.mp hz
      exact mem_erase.mpr ⟨b,a⟩
    rw [card_erase_of_mem hx,hm,vert_count]
    exact H.degree_lower x hx
  exact (at_link.mp (hall.symm ▸ (mem_erase.mpr ⟨he,hy⟩ : y ∈ (verts K).erase x))).2.2

omit [CharP k 2] in
theorem mixed (hs : A ⊆ verts K) (hp : 2 ≤ A.card)
    (hA : Leray.IsMissingFace (augFaces K) A) (ha : a ∈ A)
    (hb : b ∈ verts K \ A) : ((verts K).erase a).erase b ∈ K := by
  have ne : (A.erase a).Nonempty :=
    card_pos.mp (by rw [card_erase_of_mem ha]; omega)
  have ht : A.erase a ∈ K := (mem_augFaces_of_nonempty ne).mp (hA.2 _ (erase_ssubset ha))
  have hn := (mem_sdiff.mp hb).2
  have hba := ne_of_mem_of_not_mem ha hn
  refine H.fill ht (by rw [card_erase_of_mem (hs ha), hm]; omega) ?_
    (mem_erase.mpr ⟨hba.symm, (mem_sdiff.mp hb).1⟩) (mt mem_of_mem_erase hn)
  intro T hf hsub
  refine subset_erase.mpr ⟨subverts hf, fun he => hA.1 (.inr (face_of hf ?_ ⟨a,ha⟩))⟩
  simpa [insert_erase ha] using insert_subset he hsub

omit [CharP k 2] in
theorem other_missing (hs : A ⊆ verts K) (hp : 2 ≤ A.card)
    (hA : Leray.IsMissingFace (augFaces K) A) (hb : b ∈ verts K \ A) :
    verts K \ A ∉ K := by
  intro hB
  obtain ⟨F,hF,hsub,hc⟩ := H.sphere.isGorensteinStar.isPure.exists_coface hB
  have hsF := subverts hF
  obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp (show (verts K \ F).card = 2 by
    rw [card_sdiff_of_subset hsF, hm, hc]; omega)
  have outside' (z : ι) (hz : z ∈ ({x,y} : Finset ι)) : z ∈ A ∧ z ∉ F := by
    rw [← he,mem_sdiff] at hz
    exact ⟨Classical.byContradiction fun h => hz.2 (hsub (mem_sdiff.mpr ⟨hz.1,h⟩)),hz.2⟩
  obtain ⟨hx,hx'⟩ := outside' x (by simp)
  obtain ⟨hy,hy'⟩ := outside' y (by simp)
  have hb' := hsub hb
  have hbA := (mem_sdiff.mp hb).2
  have hxb := ne_of_mem_of_not_mem hx hbA
  have hyb := ne_of_mem_of_not_mem hy hbA
  apply H.no_three (R := F.erase b) (x := x) (y := y) (z := b)
    (by rw [card_erase_of_mem hb',hc]; omega)
    (mt mem_of_mem_erase hx') (mt mem_of_mem_erase hy') (notMem_erase _ _)
    hxy hxb hyb
  · rw [show insert x (F.erase b) = ((verts K).erase y).erase b by
      ext z
      have ht : z ∈ verts K ↔ z ∈ F ∨ z = x ∨ z = y := by
        have hc' := Finset.ext_iff.mp he z
        simp only [mem_sdiff, mem_insert, mem_singleton] at hc'
        grind
      simp only [mem_insert, mem_erase]; grind]
    exact H.mixed hm hs hp hA hy hb
  · rw [show insert y (F.erase b) = ((verts K).erase x).erase b by
      ext z
      have ht : z ∈ verts K ↔ z ∈ F ∨ z = x ∨ z = y := by
        have hc' := Finset.ext_iff.mp he z
        simp only [mem_sdiff, mem_insert, mem_singleton] at hc'
        grind
      simp only [mem_insert, mem_erase]; grind]
    exact H.mixed hm hs hp hA hx hb
  · rwa [insert_erase hb']

end Prime

end TopComb.OneStress
