module

public import TopComb.MW.LML.BlockFacetRestriction
public import TopComb.Unknot.LMLHudsonGauge
public import TopComb.PLMfd.NbhdCompareFix

@[expose] public section

/-! # Ambient comparison of small north facets after their pole sections agree

The comparison takes place in the entire product ball. It preserves the marked base
blocks, corner and rim, and fixes both zero and pole sections pointwise. The strict and
closed inequalities compare the edges as well as the small facets themselves.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Geometry Filter Topology TauCeti UKCollar

local notation "V" => fun n : ℕ => Fin n → ℝ
local notation "W" => fun k m : ℕ => V (k+1) × V m

variable {k m : ℕ}

def northPole (m : ℕ) : V (m+1) := Fin.snoc (0 : V m) 1

def poleHeight (z : W k (m+1)) : ℝ := max ‖Fin.init z.2‖ (1 - z.2 (Fin.last m))

/-- The compact subfacet with a smaller transverse radius, considered as a subset of
the corner of the original rim. -/
def poleCapLevel (k m : ℕ) (r : ℝ) : Set (W k (m+1)) :=
  (CubeBd (k+1) ×ˢ CubeBd (m+1)) ∩ {z | poleHeight z ≤ r}

def poleCapEdge (k m : ℕ) (r : ℝ) : Set (W k (m+1)) :=
  (CubeBd (k+1) ×ˢ CubeBd (m+1)) ∩ {z | poleHeight z = r}

private theorem poleHeight_pl : TauCeti.IsPLOn (poleHeight (k := k) (m := m)) univ := by
  let U : W k (m+1) →ₗ[ℝ] V m := {
    toFun := fun z => Fin.init z.2
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let L := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m+1) => ℝ) (Fin.last m)).comp
    (ContinuousLinearMap.snd ℝ (V (k+1)) (V (m+1)))
  exact isPLOn_max ((isPLOn_norm univ).comp (isPLOn_continuousAffineMap
    U.toContinuousLinearMap.toContinuousAffineMap _) (mapsTo_univ _ _))
    (isPLOn_add (isPLOn_const' 1 _) (isPLOn_neg (isPLOn_continuousAffineMap L.toContinuousAffineMap _)))

private theorem poleHeight_zero (z : diskRim k (m+1)) : poleHeight z.val = 0 ↔ z.val.2 = northPole m := by
  have ty := ((mem_cube_split_last _).1 z.2.2).2
  change max ‖Fin.init z.val.2‖ (1-z.val.2 (Fin.last m)) = 0 ↔ _
  constructor
  · intro h
    have hy : Fin.init z.val.2 = 0 := norm_le_zero_iff.1 ((le_max_left _ _).trans h.le)
    have ht : z.val.2 (Fin.last m) = 1 := by linarith [(le_max_right _ _).trans h.le,ty.2]
    calc z.val.2 = Fin.snoc (Fin.init z.val.2) (z.val.2 (Fin.last m)) := (Fin.snoc_init_self _).symm
         _ = _ := by rw [hy,ht];rfl
  · intro h
    rw [h,northPole,Fin.init_snoc,Fin.snoc_last,norm_zero,sub_self,max_self]

private theorem section_compact (w : V (m+1)) : IsCompactPolyhedron (CubeBd (k+1) ×ˢ {w}) := by
  have h : IsCompactPolyhedron ({w} : Set (V (m+1))) := by
    simpa using isCompactPolyhedron_convexHull_finset ({w} : Finset (V (m+1)))
  exact isCompactPolyhedron_prod (TopComb.MW.L4.isCompactPolyhedron_sphere _) h

/-- An ambient change aligns arbitrarily small north facets, including their edges.
The output change of the rim still has the original base triangulation. -/
theorem eventually_align_pole_caps (δ : BlockRim k (m+1))
    (pole : ∀ z : diskRim k (m+1), z.val.2 = northPole m → δ.val.toHomeomorph z = z) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ (H : PLEquiv (Cube (k+1) ×ˢ Cube (m+1)) (Cube (k+1) ×ˢ Cube (m+1)))
      (a : BlockRim k (m+1)), (∀ z : diskRim k (m+1),
        (a.val.toHomeomorph z : W k (m+1)) =
          H.toHomeomorph ⟨δ.val.toHomeomorph z,diskRim_subset (δ.val.toHomeomorph z).2⟩) ∧
      a.val.MapsPair (poleCapLevel k m r) (poleCapLevel k m r) ∧
      a.val.MapsPair (poleCapEdge k m r) (poleCapEdge k m r) ∧
      ∀ z : diskRim k (m+1), z.val.2 = northPole m → a.val.toHomeomorph z = z := by
  classical
  let P := Cube (k+1) ×ˢ Cube (m+1)
  let R := diskRim k (m+1)
  let Z := CubeBd (k+1) ×ˢ {northPole m}
  let D := (CubeBd (k+1) ×ˢ {(0 : V (m+1))}) ∪ Z
  let C := CubeBd (k+1) ×ˢ CubeBd (m+1)
  have hP := (cupProduct_ball (k := k) (q := m+1) (ca := 0)).isCompactPolyhedron'
  have hS := TopComb.MW.L4.isCompactPolyhedron_sphere (k+1)
  have hN := isCell_closedBall (m+1)
  have hR : IsCompactPolyhedron R := isCompactPolyhedron_prod hS hN.isCompactPolyhedron
  have hZ : IsCompactPolyhedron Z := section_compact _
  have hD : IsCompactPolyhedron D := (section_compact _).union hZ
  have hC : IsCompactPolyhedron C := isCompactPolyhedron_prod hS (TopComb.MW.L4.isCompactPolyhedron_sphere _)
  have z0 : (0 : V (m+1)) ∈ Cube (m+1) := mem_closedBall_self zero_le_one
  have zn : northPole m ∈ Cube (m+1) := snoc_mem_cube.2 ⟨mem_closedBall_self zero_le_one,by norm_num⟩
  have zsub : Z ⊆ R := fun z h => ⟨h.1,(show z.2 = northPole m from h.2).symm ▸ zn⟩
  have dsub : D ⊆ R := union_subset (fun z h => ⟨h.1,(show z.2 = 0 from h.2).symm ▸ z0⟩) zsub
  have dfix (z : R) (hz : z.val ∈ D) : δ.val.toHomeomorph z = z := by
    rcases hz with h | h
    · have eq : z = zeroOfRim ⟨z.val.1,z.2.1⟩ (m+1) := Subtype.ext (Prod.ext rfl h.2)
      rw [eq,δ.property.zero]
    · exact pole z h.2
  have pairs {A : Set (W k (m+1))} (fixed : ∀ z : R, z.val ∈ A → δ.val.toHomeomorph z = z) :
      δ.val.MapsPair A A := by
    intro z
    constructor
    · intro hz
      have eq := δ.val.toHomeomorph.injective (fixed _ hz)
      exact eq ▸ hz
    · intro hz
      rwa [fixed z hz]
  have dp := pairs dfix
  have zp := pairs (A := Z) (fun z h => pole z h.2)
  have zero (z : R) : poleHeight z.val = 0 ↔ z.val ∈ Z :=
    (poleHeight_zero z).trans ⟨fun h => ⟨z.2.1,h⟩, fun h => h.2⟩
  obtain ⟨ψ,χ,hψ,hχ,agree,h₁,h₂⟩ := TopComb.MW.LML.exists_parametrized_cutFunctions hP hZ hD hR
    (zsub.trans diskRim_subset) (dsub.trans diskRim_subset) diskRim_subset diskRim_subset
    δ.val (PLEquiv.refl _) (ρ := poleHeight) (poleHeight_pl.mono (subset_univ _))
    (fun x _ => (norm_nonneg _).trans (le_max_left _ _))
    (fun z => (zero z).trans (zp z).symm) zero dp (fun z hz => congrArg Subtype.val (dfix z ((dp z).1 hz)))
  obtain ⟨K,tri,blocks⟩ := δ.property.blocks
  have : Finite K.faces := tri.1.to_subtype
  let fam : (Bool ⊕ K.faces) → Set (W k (m+1)) := Sum.elim (fun b => if b then R else C)
    (fun σ => convexHull ℝ ((σ.val : Finset (V (k+1))) : Set (V (k+1))) ×ˢ Cube (m+1))
  have hFam (i) : IsCompactPolyhedron (fam i) := by
    rcases i with (_|_) | σ
    · exact hC
    · exact hR
    · exact isCompactPolyhedron_prod (isCompactPolyhedron_convexHull_finset _) hN.isCompactPolyhedron
  have subFam (i) : fam i ⊆ P := by
    rcases i with (_|_) | σ
    · exact fun _ h => ⟨sphere_subset_closedBall h.1,sphere_subset_closedBall h.2⟩
    · exact diskRim_subset
    · exact fun _ h => ⟨sphere_subset_closedBall (tri.2.le (K.convexHull_subset_space σ.2 h.1)),h.2⟩
  have hev := eventually_exists_sublevel_equiv_fix_agree hP hψ.1 hχ.1 hψ.2.1 hχ.2.1
    (fun x hx => (hψ.2.2 x hx).trans (hχ.2.2 x hx).symm) hFam subFam hD (dsub.trans diskRim_subset) agree
  filter_upwards [hev] with r hr
  obtain ⟨F,G,hF,hG,mF,mG,hGF,hFG,lev,mark,fix⟩ := hr
  let H : PLEquiv P P := PLEquiv.ofInverse F G hF hG mF mG hGF hFG
  have mh (i) : H.MapsPair (fam i) (fam i) := fun z => mark i _ z.2
  let H' := H.restrictPair diskRim_subset diskRim_subset (mh (.inl true))
  let a := δ.val.trans H'
  have formula (z : R) : (a.toHomeomorph z : W k (m+1)) = F (δ.val.toHomeomorph z) :=
    H.restrictPair_apply diskRim_subset diskRim_subset (mh (.inl true)) (δ.val.toHomeomorph z)
  have afix (z : R) (hz : z.val ∈ D) : a.toHomeomorph z = z := Subtype.ext
    ((formula z).trans (by rw [dfix z hz];exact (fix _ hz).1))
  have aMark (i) (h : δ.val.MapsPair (fam i) (fam i)) : a.MapsPair (fam i) (fam i) :=
    fun z => (show (a.toHomeomorph z).val ∈ fam i ↔ _ from (formula z) ▸ mark i _ (diskRim_subset (δ.val.toHomeomorph z).2)).trans (h z)
  have ac : a.MapsPair C C := aMark (.inl false) δ.property.side
  have ba : IsBlockRim a := ⟨fun x => afix _ (Or.inl ⟨x.2,rfl⟩),ac,K,tri,fun σ hσ => aMark (.inr ⟨σ,hσ⟩) (blocks σ hσ)⟩
  have hj (z : R) : (poleHeight z.val ≤ r ↔ poleHeight (a.toHomeomorph z).val ≤ r) ∧
      (poleHeight z.val < r ↔ poleHeight (a.toHomeomorph z).val < r) := by
    have hh := lev _ (diskRim_subset (δ.val.toHomeomorph z).2)
    rw [h₁ z,← formula z] at hh
    have hh' : χ (a.toHomeomorph z) = poleHeight (a.toHomeomorph z).val := h₂ _
    rwa [hh'] at hh
  refine ⟨H,⟨a,ba⟩,formula,fun z => (ac z).and (hj z).1.symm,fun z => ?_,fun z hz => afix _ (Or.inr ⟨z.2.1,hz⟩)⟩
  exact (ac z).and (by have h := hj z; change poleHeight (a.toHomeomorph z).val=r ↔ poleHeight z.val=r; grind)

end TopComb.MW.LinearFrame.LML
