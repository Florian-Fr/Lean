module

public import TopComb.RelativeSqueezed.Separated

/-!
# Truncating the vertex interval
-/

@[expose] public section

noncomputable section

open Finset TopComb.ManyNeighborly PreAbstractSimplicialComplex TopComb.StellarMoves
open PaperLib.PreAbstractSimplicialComplex

namespace TopComb.RelativeSqueezed

variable {n k : ℕ} {X Y Z T : Finset ℕ} {I J : Finset (Finset ℕ)}

variable {a : ℕ} {L : Finset (Finset ℕ)}

/-- Uniform translation of a configuration. -/
def shift (a : ℕ) (X : Finset ℕ) := X.image (· + a)

/-- Index set of facets with first vertex at least `a+1`. -/
def slice (a : ℕ) (I : Finset (Finset ℕ)) := I.filter fun X => ∀ x ∈ X, a ≤ x

/-- Translate the indicated slice to start at one. -/
def trim (a : ℕ) (I : Finset (Finset ℕ)) :=
  (slice a I).image fun X => X.image (· - a)

theorem shift_next (a : ℕ) (X : Finset ℕ) : shift (a+1) X = up (shift a X) := by
  simp [shift,up,image_image,Function.comp_def,Nat.succ_eq_add_one,Nat.add_assoc]

theorem shift_up (a : ℕ) (X : Finset ℕ) : shift a (up X) = up (shift a X) := by
  simp [shift,up,image_image,Function.comp_def,Nat.succ_add]

theorem shift_facet (a : ℕ) (X : Finset ℕ) : shift a (facet X) = facet (shift a X) := by
  have hu (Y Z : Finset ℕ) : shift a (Y ∪ Z) = shift a Y ∪ shift a Z := image_union _ _
  simp only [facet,tile,hu,shift_up]

theorem shift_tag : Tag n k (shift a X) ↔ Tag (n-a) k X := by
  induction a generalizing n with
  | zero => simp [shift]
  | succ a ih =>
    rw [shift_next,← Nat.sub_sub, Nat.sub_right_comm, ← ih]
    constructor
    · intro h
      have hp := tag_down h
      refine ⟨hp.card,hp.spaced,fun i hi => ?_⟩
      have := h.lt _ (mem_up.mpr hi)
      omega
    intro h
    refine ⟨card_up.trans h.card,h.spaced.shift,fun i hi => ?_⟩
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    have := h.lt _ hv
    omega

theorem shift_below : Below (shift a X) (shift a Y) ↔ Below X Y := by
  induction a with
  | zero => simp [shift]
  | succ a ih => rw [shift_next,shift_next,below_shift,ih]

theorem mem_trim : X ∈ trim a I ↔ shift a X ∈ I := by
  constructor
  · intro h
    obtain ⟨Z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨hz,hb⟩ := mem_filter.mp hz
    have he : shift a (Z.image (· - a)) = Z := by
      rw [shift,image_image]
      exact (image_congr (g := id) (fun i hi => Nat.sub_add_cancel (hb i hi))).trans image_id
    rwa [he]
  intro h
  refine mem_image.mpr ⟨shift a X,mem_filter.mpr ⟨h,?_⟩,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    omega
  simp [shift,image_image,Function.comp_def]

theorem Lower.trimmed (hi : Lower n k I) (a : ℕ) : Lower (n-a) k (trim a I) := by
  refine ⟨fun _ h => shift_tag.mp (hi.tag _ (mem_trim.mp h)),?_⟩
  intro X Y hx hy hl
  exact mem_trim.mpr (hi.down (mem_trim.mp hx) (shift_tag.mpr hy) (shift_below.mpr hl))

theorem Cut.trimmed (hi : Cut n k I L) (a : ℕ) : Cut (n-a) k (trim a I) (trim a L) := by
  refine ⟨hi.outer.trimmed _,hi.inner.trimmed _,fun X hx => ?_⟩
  rw [mem_trim,shift_up]
  exact hi.push _ (mem_trim.mp hx)

theorem slice_map (a : ℕ) (I : Finset (Finset ℕ)) :
    (body (trim a I)).map (· + a) = body (slice a I) := by
  apply SetLike.ext
  intro T
  rw [PreAbstractSimplicialComplex.mem_map_iff,mem_body]
  constructor
  · rintro ⟨U,hu,rfl⟩
    obtain ⟨he,X,hx,hs⟩ := mem_body.mp hu
    refine ⟨he.image _,shift a X,mem_filter.mpr ⟨mem_trim.mp hx,?_⟩,?_⟩
    · intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      omega
    rw [← shift_facet]
    exact image_mono _ hs
  rintro ⟨he,X,hx,hs⟩
  let Y := X.image (· - a)
  have hh : Y ∈ trim a I := mem_image_of_mem _ hx
  have heq : shift a Y = X := by
    unfold Y
    rw [shift,image_image]
    exact (image_congr (g := id) (fun i hi =>
      Nat.sub_add_cancel ((mem_filter.mp hx).2 i hi))).trans image_id
  rw [← heq,← shift_facet,shift] at hs
  obtain ⟨U,hu,he'⟩ := subset_image_iff.mp hs
  exact ⟨U,mem_body.mpr ⟨image_nonempty.mp (he'.symm ▸ he),Y,hh,hu⟩,he'⟩

end TopComb.RelativeSqueezed
