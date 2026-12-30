module

public import TopComb.NSWConstruction.Diagonals
public import TopComb.NSWSpheres.Sphere

/-!
# Relating the two diagonal triangulations to the shelling

An interior ridge adjoining a cell of the first kind can be indexed from
that cell or from its active neighbor. Reindexing it identifies the two
descriptions of the sphere in Theorem 1.1 of arXiv:2305.03186.
-/

@[expose] public section

open Finset TopComb.NSWSpheres TopComb.NSWSpheres.Tile
open scoped Classical

namespace TopComb.NSWConstruction

variable {d : ℕ} {n k : ℤ} {c : Cell d → Prop} {x : Cell d} {i : Fin d} {b : Bool}
    {σ : Finset (V d)}

/-- Facets from the two joins at diagonal cells and the coned connecting path. -/
def piece (n : ℤ) (c : Cell d → Prop) (σ : Finset (V d)) :=
  ∃ k x, Block n k x ∧ ∃ v ∈ omitted n k x c, σ = (insert (ap k) (cube x)).erase v

theorem erase_endpoint :
    (insert (ap k) (cube x)).erase (endpt x i b) = (side x i b k).face := by
  rw [side_face, ridge, erase_insert_of_ne (by simp [ap, endpt, pt])]

theorem piece_of_valid (F : Tile d) (h : F.Valid n c) : piece n c F.face := by
  rcases F with ⟨x, _ | ⟨i, b, k⟩⟩
  · change Flat n c x at h
    obtain ⟨k,hb,hf⟩ := h
    refine ⟨k,x,hb,ap k,delete_ap.mpr (mt (second_iff hb).mp hf),?_⟩
    exact (erase_insert (not_ap_cube (k := k) (x := x))).symm
  · change (side x i b k).Valid n c at h
    obtain ⟨hx,hy⟩ := side_valid.mp h
    change piece n c (side x i b k).face
    by_cases hb : Block n k (shift x i b)
    · refine ⟨k,_,hb,endpt (shift x i b) i (!b),(delete_endpoint hb).mpr ?_,?_⟩
      · rw [shift_back]
        exact iff_of_false (mt (second_iff hb).mp hy) (not_not.mpr hx.toBlock)
      · rw [erase_endpoint, side_face, side_face, ridge_shift]
    · exact ⟨k,x,hx.toBlock,endpt x i b,(delete_endpoint hx.toBlock).mpr
        (iff_of_true hx.onBand hb), erase_endpoint.symm⟩

theorem piece_valid (h : piece n c σ) : ∃ F : Tile d, F.Valid n c ∧ σ = F.face := by
  obtain ⟨k,x,hx,v,hv,rfl⟩ := h
  by_cases he : v = ap k
  · subst v
    have hf := mt (second_iff hx).mpr (delete_ap.mp hv)
    exact ⟨plain x, plain_valid.mpr ⟨k,hx,hf⟩, erase_insert not_ap_cube⟩
  have hm : v ∈ cube x := by
    unfold omitted at hv
    split at hv
    · exact (mem_filter.mp hv).1
    · exact (mem_sdiff.mp ((mem_insert.mp hv).resolve_left he)).1
  obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_image.mp hm
  change endpt x i b ∈ omitted n k x c at hv
  have he' := (delete_endpoint hx).mp hv
  by_cases hb : Block n k (shift x i b)
  · have hs := mt he'.mp (not_not.mpr hb)
    refine ⟨side (shift x i b) i (!b) k, side_valid.mpr ⟨across hx hs hb,?_⟩,?_⟩
    · rw [shift_back]
      exact mt (second_iff hx).mpr hs
    · change (insert (ap k) (cube x)).erase (endpt x i b) = _
      rw [erase_endpoint, side_face, side_face, ridge_shift]
  · exact ⟨side x i b k, side_valid.mpr
      ⟨(second_iff hx).mp (he'.mpr hb), fun h => hb h.toBlock⟩, erase_endpoint⟩

/-- Union of the triangulated pieces with the cone over the outer boundary. -/
def construction (n : ℤ) (c : Cell d → Prop) : PreAbstractSimplicialComplex (V d) where
  faces := {T | T.Nonempty ∧ ∃ σ, (piece n c σ ∨ ∃ F, Cap n F ∧ σ = F.face) ∧ T ⊆ σ}
  isRelLowerSet_faces := by
    rintro T ⟨hne, σ, hσ, hs⟩
    exact ⟨hne, fun _ h g => ⟨g, σ, hσ, h.trans hs⟩⟩

theorem construction_eq (n : ℤ) (c : Cell d → Prop) : construction n c = sphere n c := by
  apply PreAbstractSimplicialComplex.ext
  ext T
  constructor
  · rintro ⟨ht,σ,hσ,hs⟩
    rcases hσ with hp | ⟨F,hf,rfl⟩
    · obtain ⟨F,hf,rfl⟩ := piece_valid hp
      exact ⟨ht,F,.inl hf,hs⟩
    · exact ⟨ht,F,.inr hf,hs⟩
  · rintro ⟨ht,F,hf,hs⟩
    exact ⟨ht,F.face,hf.imp (piece_of_valid F) (fun h => ⟨F,h,rfl⟩),hs⟩

/-- Yang, Theorem 1.1, in the diagonal-deletion description of §2.2.
The number of path vertices is `n + 2`. -/
theorem shellable_sphere (hn : 0 < n) (hd : 2 ≤ d) (c : Cell d → Prop) :
    (construction n c).IsShellable (2*d-1) ∧
    (construction n c).IsCombinatorialSphere (2*d-1) := by
  rw [construction_eq]
  exact NSWSpheres.shellable_sphere hn hd c

end TopComb.NSWConstruction
