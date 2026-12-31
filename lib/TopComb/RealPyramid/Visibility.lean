module

public import TopComb.RealPyramid.Cells

/-!
# Visibility of all real bars on a finite sample

An isomorphism preserves membership in each specific bar, even when
several bars have identical endpoints. Constancy on the cells ensures
that no occurrence is lost in the sampled barcode.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory TopComb.PersistenceModules TopComb.ZigzagDistance
open TopComb.Pyramid TopComb.ThinBands
open scoped Classical

universe u

namespace TopComb.RealPyramid

variable {C : Set ℝ} {n i j : ℕ} (S : Sampling C n)

variable {k : Type u} [Field k] (V : ℝ ⥤ ModuleCat.{u} k) [IsPointwiseFinite V]

/-- Constancy from each threshold up to the next one, excluding the latter. -/
def Constructible :=
  ∀ ⦃s t : ℝ⦄ (h : s ≤ t), Disjoint (Ioc s t) (changes S) → IsIso (V.map (homOfLE h))

theorem same_bar {r t : ℝ} (h : r ≤ t) (e : IsIso (V.map (homOfLE h))) (z : BarIndex V) :
    r ∈ barcode V z ↔ t ∈ barcode V z := by
  let D := intervalDecomposition V
  have hb : Function.Bijective (structureMap V h) :=
    ConcreteCategory.bijective_of_isIso (V.map (homOfLE h))
  constructor
  · intro hr
    by_contra ht
    apply D.gen_ne_zero hr
    apply hb.1
    rw [map_zero,D.structureMap_gen h hr,D.gen_of_notMem ht]
  intro ht
  obtain ⟨x,hx⟩ := hb.2 (D.gen t z)
  apply D.mem_of_coord_ne_zero (x := x)
  rw [← D.coord_structureMap h ht,hx,D.coord_gen_self ht]
  exact one_ne_zero

theorem agrees (h : Constructible S V) {r t : ℝ} (e : Agree S r t) (z : BarIndex V) :
    r ∈ barcode V z ↔ t ∈ barcode V z := by
  rcases le_total r t with g|g
  · exact same_bar V g (h g (e.gap S)) z
  have he : Agree S t r := fun i hi => (e i hi).symm
  exact (same_bar V g (h g (he.gap S)) z).symm

/-- Each real occurrence restricts to a nonempty interval. -/
theorem seen (h : Constructible S V) (z : BarIndex V) :
    (Sample.time S.s ⁻¹' barcode V z : Set (Sample n)).Nonempty := by
  obtain ⟨r,hr⟩ := barcode_nonempty V z
  obtain ⟨x,hx⟩ := cell S r
  exact ⟨x,(agrees S V h hx z).mp hr⟩

/-- Membership at the samples uniquely determines the real support,
including both endpoint decorations. -/
theorem recover (h : Constructible S V) (z : BarIndex V) (x : Bar) (hx : x.Interior n)
    (hbar : Sample.time S.s ⁻¹' barcode V z = support x n) :
    barcode V z = lifetime S x := by
  obtain ⟨ha,hb⟩ := valid_ends hx
  ext t
  obtain ⟨j,hj⟩ := cell S t
  rw [agrees S V h hj z,← mem_preimage, hbar,← lifetime_at S hx]
  simp only [lifetime,mem_Ico,lt_iff_not_ge,hj _ ha,hj _ hb]

end TopComb.RealPyramid
