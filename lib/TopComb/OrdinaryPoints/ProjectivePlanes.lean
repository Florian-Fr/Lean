module

public import Mathlib.Combinatorics.Configuration
public import TopComb.OrdinaryPoints.PointConfigurations

/-!
# Finite projective planes are not realizable over ordered fields

The points of a finite projective plane cannot be placed in a plane over an ordered field, for
example in `ℝ²`, in such a way that the points of each line of the projective plane are on a common
straight line, unless all points are on one line: otherwise there would be a straight line through
exactly two of the points.

* `TopComb.collinear_range_of_projectivePlane`: if the points of each line are collinear, then all
  points are collinear.
* `TopComb.not_injective_of_projectivePlane`: points and lines of a finite projective plane cannot
  be represented by different points and different straight lines with the same incidences.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  p. 44.
-/

@[expose] public section

open Configuration Module

namespace TopComb

variable {K V P : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] [AddTorsor V P] {𝓟 𝓛 : Type*} [Membership 𝓟 𝓛] [ProjectivePlane 𝓟 𝓛] [Finite 𝓟]
  [Finite 𝓛]

/-- **Finite projective planes in a plane over an ordered field.** If the points of a finite
projective plane are different points of a plane, and the points of each line of the projective
plane are collinear, then all points are collinear. -/
theorem collinear_range_of_projectivePlane {f : 𝓟 → P} (hf : f.Injective)
    (hcop : Coplanar K (Set.range f)) (h : ∀ l : 𝓛, Collinear K (f '' {p | p ∈ l})) :
    Collinear K (Set.range f) := by
  by_contra hcon
  have h1 := kelly_moser (Set.finite_range f) hcop hcon
  have hne : (Set.range f).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h0
    exact hcon (h0 ▸ collinear_empty K P)
  have h2 : 0 < (Set.range f).ncard := (Set.ncard_pos (Set.finite_range f)).2 hne
  obtain ⟨L, hL, hL2⟩ := Set.nonempty_of_ncard_ne_zero (by omega : {L : AffineSubspace K P |
    finrank K L.direction = 1 ∧ ((L : Set P) ∩ Set.range f).ncard = 2}.ncard ≠ 0)
  obtain ⟨x, y, hxy, hs⟩ := Set.ncard_eq_two.1 hL2
  obtain ⟨hxL, p, rfl⟩ : x ∈ (L : Set P) ∩ Set.range f := hs ▸ Set.mem_insert _ _
  obtain ⟨hyL, q, rfl⟩ : y ∈ (L : Set P) ∩ Set.range f := hs ▸ Set.mem_insert_of_mem _ rfl
  have hpq : p ≠ q := fun h => hxy (congrArg f h)
  obtain ⟨hp, hq⟩ := HasLines.mkLine_ax (L := 𝓛) hpq
  set l : 𝓛 := HasLines.mkLine hpq
  have h3 : 2 < {p : 𝓟 | p ∈ l}.ncard := ProjectivePlane.two_lt_pointCount 𝓟 l
  obtain ⟨r, hr, hr'⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (t := {p : 𝓟 | p ∈ l}) (s := {p, q}) (by rwa [Set.ncard_pair hpq]) (Set.toFinite _)
  have h4 : f r ∈ line[K, f p, f q] := (h l).mem_affineSpan_of_mem_of_ne
    (Set.mem_image_of_mem f hp) (Set.mem_image_of_mem f hq) (Set.mem_image_of_mem f hr) hxy
  have h5 : f r ∈ (L : Set P) ∩ Set.range f :=
    ⟨affineSpan_pair_le_of_mem_of_mem hxL hyL h4, Set.mem_range_self r⟩
  rw [hs] at h5
  refine hr' ?_
  rcases h5 with h5 | h5
  · exact .inl (hf h5)
  · exact .inr (hf h5)

/-- The points and the lines of a finite projective plane cannot be represented by different points
and different straight lines of a plane over an ordered field such that the incidences are
preserved. -/
theorem not_injective_of_projectivePlane {f : 𝓟 → P} (hf : f.Injective)
    (hcop : Coplanar K (Set.range f)) {g : 𝓛 → AffineSubspace K P}
    (hg : ∀ l, finrank K (g l).direction = 1) (h : ∀ p l, p ∈ l → f p ∈ g l) :
    ¬ g.Injective := by
  intro hinj
  have h0 (l : 𝓛) : Collinear K (g l : Set P) := by
    have : FiniteDimensional K (vectorSpan K (g l : Set P)) :=
      Module.finite_of_finrank_pos (by rw [← AffineSubspace.direction_eq_vectorSpan, hg]; simp)
    rw [collinear_iff_finrank_le_one, ← AffineSubspace.direction_eq_vectorSpan, hg]
  have h1 : Collinear K (Set.range f) :=
    collinear_range_of_projectivePlane (𝓛 := 𝓛) hf hcop fun l => (h0 l).subset <| by
      rintro _ ⟨p, hp, rfl⟩
      exact h p l hp
  have h2 (l : 𝓛) : g l = affineSpan K (Set.range f) := by
    obtain ⟨p, hp, q, hq, hpq⟩ := (Set.one_lt_ncard (Set.toFinite {p : 𝓟 | p ∈ l})).1
      (one_lt_two.trans (ProjectivePlane.two_lt_pointCount 𝓟 l))
    have hne : f p ≠ f q := fun h => hpq (hf h)
    rw [← h1.affineSpan_eq_of_ne (Set.mem_range_self p) (Set.mem_range_self q) hne,
      (h0 l).affineSpan_eq_of_ne (h p l hp) (h q l hq) hne, AffineSubspace.affineSpan_coe]
  obtain ⟨-, p, -, l, m, -, -, -, hl, hm, -⟩ := ProjectivePlane.exists_config (P := 𝓟) (L := 𝓛)
  exact hl (hinj ((h2 m).trans (h2 l).symm) ▸ hm)

end TopComb
