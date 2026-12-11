module

public import TopComb.MW.Main.LMLRibbonCap

@[expose] public section

/-!
# Comparing small ribbons with prescribed base blocks

After matching the whole first base ball, the marked blocks over it are the
same compact subsets in both charts. Regular-neighborhood comparison preserves
each of these subsets, the whole shrunken ribbon and the common zero section.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Filter Topology TauCeti UKCollar
local notation "V" => fun n : ℕ => Fin n → ℝ

variable {k p : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S R R' : Set E}

/-- The entire part of a parametrized ribbon over a chosen subset of the base sphere. -/
def ribbonBlock (r : PLEquiv (diskRim k p) R) (A : Set (V (k+1))) : Set E :=
  {y | ∃ z : diskRim k p, z.val.1 ∈ A ∧ y = (r.toHomeomorph z : E)}

theorem ribbonBlock_subset (r : PLEquiv (diskRim k p) R) (A : Set (V (k+1))) : ribbonBlock r A ⊆ R := by
  rintro _ ⟨z,_,rfl⟩
  exact (r.toHomeomorph z).2

theorem ribbonBlock_apply (r : PLEquiv (diskRim k p) R) (A : Set (V (k+1))) (z : diskRim k p) :
    (r.toHomeomorph z : E) ∈ ribbonBlock r A ↔ z.val.1 ∈ A := by
  refine ⟨?_,fun h => ⟨z,h,rfl⟩⟩
  rintro ⟨u,hu,eq⟩
  exact (r.toHomeomorph.injective (Subtype.ext eq)) ▸ hu

theorem ribbonBlock_compact [FiniteDimensional ℝ E] (r : PLEquiv (diskRim k p) R) {A : Set (V (k+1))}
    (hA : IsCompactPolyhedron A) (hs : A ⊆ CubeBd (k+1)) : IsCompactPolyhedron (ribbonBlock r A) := by
  have hs' : A ×ˢ Cube p ⊆ diskRim k p := Set.prod_mono_left hs
  let e := r.restrictPair hs' (r.image_subset _) (r.mapsPair_image _)
  have eq : {x | ∃ z : diskRim k p, z.val ∈ A ×ˢ Cube p ∧ x = (r.toHomeomorph z : E)} = ribbonBlock r A := by
    ext x
    exact ⟨fun ⟨z,hz,he⟩ => ⟨z,hz.1,he⟩,fun ⟨z,hz,he⟩ => ⟨z,⟨hz,z.2.2⟩,he⟩⟩
  rw [← eq]
  exact e.isCompactPolyhedron (isCompactPolyhedron_prod hA (isCell_closedBall p).isCompactPolyhedron)

variable [FiniteDimensional ℝ E]

/-- For any finite family of compact marks over the main base ball, align all these
blocks while carrying the whole small-radius ribbon to its counterpart. -/
theorem RibbonBaseCut.eventually_match_blocks (B : RibbonBaseCut k) (hk : 0 < k) (hp : 3 ≤ p)
    (hS : IsPLSphere (k+p) S) (r : PLEquiv (diskRim k p) R) (s : PLEquiv (diskRim k p) R')
    (hr : R ⊆ S) (hs : R' ⊆ S) {ι : Type*} [Finite ι] (marks : ι → Set (V (k+1)))
    (hV : ∀ i, IsCompactPolyhedron (marks i)) (hm : ∀ i, marks i ⊆ B.main) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ F : PLEquiv S S,
      F.MapsPair (ribbonRadius r t) (ribbonRadius s t) ∧
      (∀ i, F.MapsPair (ribbonBlock r (marks i)) (ribbonBlock s (marks i))) ∧
      ∀ x : CubeBd (k+1), let z := zeroOfRim x p
        (F.toHomeomorph ⟨r.toHomeomorph z,hr (r.toHomeomorph z).2⟩ : E) = s.toHomeomorph z := by
  obtain ⟨e,emain,ezero⟩ := B.exists_match_thick hk hp hS r s hr hs
  let sub := e.image_subset R
  let q := r.trans (e.restrictPair hr sub (e.mapsPair_image R))
  have qe (z) : (q.toHomeomorph z : E) = e.toHomeomorph ⟨r.toHomeomorph z,hr (r.toHomeomorph z).2⟩ :=
    PLEquiv.restrictPair_apply e hr sub (e.mapsPair_image R) (r.toHomeomorph z)
  have qzero (x : CubeBd (k+1)) : (q.toHomeomorph (zeroOfRim x p) : E) = s.toHomeomorph (zeroOfRim x p) :=
    (qe _).trans (ezero x)
  have rad (t : ℝ) : e.MapsPair (ribbonRadius r t) (ribbonRadius q t) := by
    intro x
    constructor
    · rintro ⟨z,hz,ht⟩
      have he := e.toHomeomorph.injective (Subtype.ext ((qe z).symm.trans hz))
      exact ⟨z,congrArg Subtype.val he,ht⟩
    · rintro ⟨z,hz,ht⟩
      exact ⟨z,(qe z).trans (congrArg (fun y : S => (e.toHomeomorph y : E)) (Subtype.ext hz)),ht⟩
  have mark (i : ι) : e.MapsPair (ribbonBlock r (marks i)) (ribbonBlock s (marks i)) := by
    intro x
    constructor
    · rintro ⟨z,hz,he⟩
      have eq := e.toHomeomorph.injective (Subtype.ext (he.trans (emain z (hm i hz)).symm))
      exact ⟨z,hz,congrArg Subtype.val eq⟩
    · rintro ⟨z,hz,he⟩
      exact ⟨z,hz,(congrArg (fun y : S => (e.toHomeomorph y : E)) (Subtype.ext he)).trans (emain z (hm i hz))⟩
  have hc := eventually_ribbonRadius_equiv (by omega) hS.isPLManifold q s sub hs
    (ribbonRadius_zero_eq q s qzero) (fun i => ribbonBlock s (marks i))
    (fun i => ribbonBlock_compact s (hV i) ((hm i).trans B.main_sub))
    (fun i => (ribbonBlock_subset s (marks i)).trans hs)
  filter_upwards [hc] with t ⟨g,hg,hfix,hmark⟩
  refine ⟨e.trans g,(rad t).trans hg,fun i => (mark i).trans (hmark i),fun x => ?_⟩
  let z := zeroOfRim x p
  let y := e.toHomeomorph ⟨r.toHomeomorph z,hr (r.toHomeomorph z).2⟩
  have hy : y.val ∈ ribbonRadius q 0 := ⟨z,qe z,by change ‖(0:V p)‖ ≤ 0; simp⟩
  exact (hfix y hy).trans (ezero x)

end TopComb.MW.LinearFrame.LML
