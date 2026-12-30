module

public import TopComb.ThinBands.Slide

/-!
# Continuity through the central level

Branch labels need not extend continuously across the exceptional height.
For a closed set, its preimage is a finite union of closed sets indexed
by the two families of branches and the central fiber.
-/

@[expose] public section

noncomputable section

open Set TopComb.GraphDiagrams TauCeti AlgebraicTopology CategoryTheory
open scoped ContinuousMap Classical

universe u

namespace TopComb.ThinBands

variable {X : Type u} [TopologicalSpace X] {f : X → ℝ}
variable {a b c : ℝ}

namespace Split

variable (S : Split f a b c)

/-- The part of the preimage of a closed set described by a branch family. -/
def pieces {I : Set ℝ} (D : Branches f I) (J : Set ℝ) (s : Set X) :
    Set (unitInterval × Slab f a b) :=
  ⋃ i : D.Tag, {p | f p.2.val ∈ J} ∩ {p | D.curve i (f p.2.val) = p.2.val} ∩
    {p | D.curve i (move c p.1 (f p.2.val)) ∈ s}

theorem slide_preimage (s : Set X) :
    S.slide ⁻¹' s =
      {p | f p.2.val = c ∧ p.2.val ∈ s} ∪
        pieces (c := c) S.left (Iic c) s ∪ pieces (c := c) S.right (Ici c) s := by
  ext p
  constructor
  · intro h
    change S.slide p ∈ s at h
    rcases lt_trichotomy (f p.2.val) c with hl | he | hr
    · obtain ⟨i,hi⟩ := S.left.cover p.2.val ⟨p.2.property.1,hl⟩
      rw [S.slide_left p hl.le i hi] at h
      exact .inl (.inr (mem_iUnion.mpr ⟨i,⟨hl.le,hi⟩,h⟩))
    · rw [S.slide_eq p he] at h
      exact .inl (.inl ⟨he,h⟩)
    obtain ⟨i,hi⟩ := S.right.cover p.2.val ⟨hr,p.2.property.2⟩
    rw [S.slide_right p hr.le i hi] at h
    exact .inr (mem_iUnion.mpr ⟨i,⟨hr.le,hi⟩,h⟩)
  · intro h
    change S.slide p ∈ s
    rcases h with (⟨he,hx⟩ | hl) | hr
    · rw [S.slide_eq p he]
      exact hx
    · obtain ⟨i,⟨hi,hx⟩,hs⟩ := mem_iUnion.mp hl
      rw [S.slide_left p hi i hx]
      exact hs
    obtain ⟨i,⟨hi,hx⟩,hs⟩ := mem_iUnion.mp hr
    rw [S.slide_right p hi i hx]
    exact hs

variable [T2Space X]

theorem closed_pieces (hf : Continuous f) {I J : Set ℝ} (D : Branches f I) (hJ : IsClosed J)
    {s : Set X} (hs : IsClosed s) :
    IsClosed (pieces (a := a) (b := b) (c := c) D J s) := by
  have := D.finite
  have hv : Continuous (fun p : unitInterval × Slab f a b => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have h := hf.comp hv
  have hm : Continuous (fun p : unitInterval × Slab f a b => move c p.1 (f p.2.val)) := by
    unfold move
    fun_prop
  refine isClosed_iUnion_of_finite fun i => ?_
  exact ((hJ.preimage h).inter (isClosed_eq ((D.continuous i).comp h) hv)).inter
    (hs.preimage ((D.continuous i).comp hm))

theorem continuous_slide : Continuous S.slide := by
  apply continuous_iff_isClosed.mpr
  intro s hs
  have hv : Continuous (fun p : unitInterval × Slab f a b => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  rw [S.slide_preimage]
  exact (((isClosed_eq (S.height.comp hv) continuous_const).inter (hs.preimage hv)).union
    (closed_pieces S.height S.left isClosed_Iic hs)).union
      (closed_pieces S.height S.right isClosed_Ici hs)

end Split

end TopComb.ThinBands
