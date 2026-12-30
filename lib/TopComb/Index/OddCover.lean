module

public import TopComb.Cohomology.PeriodicExtensions.TransferInvariants
public import TopComb.Index.Relations
public import TauCeti.Topology.Covering.Proper

/-!
# The Stiefel–Whitney height and coverings of odd degree

Let `p : E → B` be a covering map whose fibres all have `d` points. The transfer of singular chains
followed by `p` is the multiplication by `d`; so for odd `d` the map `p^*` is injective on
cohomology with coefficients in `𝔽₂` (`Height.pull_injective_of_odd_cover`; A. Hatcher, *Algebraic
Topology*, Section 3.G).

If `f : X → Y` is an equivariant local homeomorphism of free `ℤ/2`-spaces, `X` is compact, `Y` is
locally compact, and all fibres of `f` have `d` points, then the induced map of the orbit spaces is a
covering map with `d` points in each fibre (`Z2.isCoveringMap_orbitsMap`,
`Z2.card_fiber_orbitsMap`). For odd `d` the spaces `X` and `Y` have the same Stiefel–Whitney height
(`Z2.ht_eq_of_odd_cover`).
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology

namespace TopComb

namespace Height

/-- **The pullback to a covering of odd degree is injective on cohomology with coefficients in
`𝔽₂`.** -/
theorem pull_injective_of_odd_cover {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) (hp : IsCoveringMap p) {d : ℕ} (hd : Odd d)
    (hcard : ∀ b, Nat.card (p ⁻¹' {b}) = d) (n : ℕ) :
    Function.Injective (Postnikov.pull p Height.R n) := by
  have hfin : ∀ b, Finite ↥(p ⁻¹' {b}) := fun b =>
    Nat.finite_of_card_ne_zero (by rw [hcard b]; exact hd.pos.ne')
  let q : TopCat.of E ⟶ TopCat.of B := TopCat.ofHom p
  have hq : IsCoveringMap q := hp
  let t : (TopCat.toSSet.obj (TopCat.of B)).chainComplex Height.R ⟶
      (TopCat.toSSet.obj (TopCat.of E)).chainComplex Height.R :=
    hq.singularTransfer hfin Height.R
  let T := (PeriodicExtensions.dualCohomology (k := F) Height.R n).map t.op
  have h1 : t ≫ PeriodicExtensions.chains Height.R q = d • 𝟙 _ :=
    hq.singularTransfer_comp_chainComplexMap hfin Height.R hcard
  have h2 : (PeriodicExtensions.dualCohomology (k := F) Height.R n).map
      (t ≫ PeriodicExtensions.chains Height.R q).op = d • 𝟙 _ := by
    rw [h1, show (d • 𝟙 ((TopCat.toSSet.obj (TopCat.of B)).chainComplex Height.R)).op =
        d • (𝟙 ((TopCat.toSSet.obj (TopCat.of B)).chainComplex Height.R)).op from
          map_nsmul (opHom _ _) _ _, Functor.map_nsmul, op_id, CategoryTheory.Functor.map_id]
  have h3 : TopCat.singularCohomologyMap (R := Height.R) (k := F) (M := Height.R) q n ≫ T =
      d • 𝟙 _ :=
    ((PeriodicExtensions.dualCohomology (k := F) Height.R n).map_comp
      (PeriodicExtensions.chains Height.R q).op t.op).symm.trans h2
  have h4 : ∀ x, T (TopCat.singularCohomologyMap (R := Height.R) (k := F) (M := Height.R) q n x) =
      x := fun x => by
    have h := ConcreteCategory.congr_hom h3 x
    refine Eq.trans h (Eq.trans (b := d • x) rfl ?_)
    rw [← Nat.cast_smul_eq_nsmul F, ZMod.natCast_eq_one_iff_odd.2 hd, one_smul]
  exact Function.LeftInverse.injective h4

end Height

/-- If `g ∘ f` and `f` are local homeomorphisms and `f` is surjective, then `g` is a local
homeomorphism. -/
theorem isLocalHomeomorph_of_comp_surjective {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {f : X → Y} {g : Y → Z}
    (hgf : IsLocalHomeomorph (g ∘ f)) (hf : IsLocalHomeomorph f) (hs : Function.Surjective f) :
    IsLocalHomeomorph g := by
  rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ] at hgf hf ⊢
  have h := hgf.of_comp_right hf
  rwa [Set.image_univ, hs.range_eq] at h

namespace Z2

open Height Height.DoubleCover

variable {X Y : Type} [TopologicalSpace X] [MulAction ℤˣ X] [TopologicalSpace Y] [MulAction ℤˣ Y]

/-- The map of orbit spaces induced by an equivariant map. -/
def orbitsMap (f : EquivariantMap ℤˣ X Y) : C(Orbits X, Orbits Y) :=
  ⟨Quotient.map' f.toContinuousMap fun a b h => by
    obtain ⟨g, rfl⟩ := h
    exact ⟨g, (f.map_smul' g b).symm⟩,
    continuous_quot_lift _ ((orbitMap Y).continuous.comp f.toContinuousMap.continuous)⟩

theorem orbitsMap_orbitMap (f : EquivariantMap ℤˣ X Y) (x : X) :
    orbitsMap f (orbitMap X x) = orbitMap Y (f.toContinuousMap x) := rfl

variable [ContinuousConstSMul ℤˣ X] [IsCancelSMul ℤˣ X] [ContinuousConstSMul ℤˣ Y]
  [IsCancelSMul ℤˣ Y] [T2Space X] [T2Space Y]

/-- The fibres of the map of orbit spaces are in bijection with the fibres of the map. -/
def fiberOrbitsEquiv (f : EquivariantMap ℤˣ X Y) (y : Y) :
    f.toContinuousMap ⁻¹' {y} ≃ orbitsMap f ⁻¹' {orbitMap Y y} :=
  Equiv.ofBijective (fun x => ⟨orbitMap X x.1, congrArg (orbitMap Y) x.2⟩) <| by
    constructor
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ h
      obtain ⟨g, hg⟩ := (isQuotientCoveringMap_orbitMap (X := X)).apply_eq_iff_mem_orbit.1
        (congrArg Subtype.val h)
      have h1 : f.toContinuousMap (g • b) = g • f.toContinuousMap b := f.map_smul' g b
      have h2 : g • b = a := hg
      rw [h2, ha, hb] at h1
      obtain rfl := IsCancelSMul.eq_one_of_smul h1.symm
      exact Subtype.ext (h2.symm.trans (one_smul _ b))
    · rintro ⟨z, hz⟩
      obtain ⟨x, rfl⟩ := (isQuotientCoveringMap_orbitMap (X := X)).surjective z
      obtain ⟨g, hg⟩ := (isQuotientCoveringMap_orbitMap (X := Y)).apply_eq_iff_mem_orbit.1
        (show orbitMap Y (f.toContinuousMap x) = orbitMap Y y from hz)
      have hg' : g • y = f.toContinuousMap x := hg
      refine ⟨⟨g⁻¹ • x, ?_⟩, Subtype.ext (orbitMap_smul _ _)⟩
      change f.toContinuousMap (g⁻¹ • x) = y
      rw [show f.toContinuousMap (g⁻¹ • x) = g⁻¹ • f.toContinuousMap x from f.map_smul' _ x,
        ← hg', inv_smul_smul]

theorem card_fiber_orbitsMap (f : EquivariantMap ℤˣ X Y) {d : ℕ}
    (hcard : ∀ y, Nat.card (f.toContinuousMap ⁻¹' {y}) = d) (z : Orbits Y) :
    Nat.card (orbitsMap f ⁻¹' {z}) = d := by
  obtain ⟨y, rfl⟩ := (isQuotientCoveringMap_orbitMap (X := Y)).surjective z
  rw [← hcard y, Nat.card_congr (fiberOrbitsEquiv f y)]

/-- An equivariant local homeomorphism from a compact space induces a covering map of the orbit
spaces. -/
theorem isCoveringMap_orbitsMap [CompactSpace X] [LocallyCompactSpace Y] (f : EquivariantMap ℤˣ X Y)
    (hf : IsLocalHomeomorph f.toContinuousMap) : IsCoveringMap (orbitsMap f) := by
  have hX := isQuotientCoveringMap_orbitMap (X := X)
  have hY := isQuotientCoveringMap_orbitMap (X := Y)
  have h1 : IsLocalHomeomorph (orbitsMap f) := isLocalHomeomorph_of_comp_surjective
    (f := orbitMap X) (hY.isCoveringMap.isLocalHomeomorph.comp hf)
    hX.isCoveringMap.isLocalHomeomorph hX.surjective
  have : CompactSpace (Orbits X) := inferInstanceAs (CompactSpace (Quotient _))
  have : T2Space (Orbits X) := inferInstance
  have : T2Space (Orbits Y) := inferInstance
  exact h1.isCoveringMap_of_isProperMap (orbitsMap f).continuous.isProperMap

/-- **The height bound descends along coverings of odd degree.** -/
theorem HeightLE.of_odd_cover [CompactSpace X] [LocallyCompactSpace Y] (f : EquivariantMap ℤˣ X Y)
    (hf : IsLocalHomeomorph f.toContinuousMap) {d : ℕ} (hd : Odd d)
    (hcard : ∀ y, Nat.card (f.toContinuousMap ⁻¹' {y}) = d) {n : ℕ} (h : HeightLE X n) :
    HeightLE Y n := fun hY => by
  have hX := isQuotientCoveringMap_orbitMap (X := X)
  have h1 := h hX
  have pull := w₁_natural hX hY f.toContinuousMap (orbitsMap f) (fun _ => rfl)
    (fun e => f.map_smul' (-1) e)
  change Postnikov.pull (orbitsMap f) Height.R 1 (w₁ hY) = w₁ hX at pull
  rw [← pull, ← Geometry.height_map] at h1
  exact pull_injective_of_odd_cover (orbitsMap f) (isCoveringMap_orbitsMap f hf) hd
    (card_fiber_orbitsMap f hcard) (n + 1) (h1.trans (map_zero _).symm)

/-- **Free `ℤ/2`-spaces have the same height as their coverings of odd degree.** -/
theorem ht_eq_of_odd_cover [CompactSpace X] [LocallyCompactSpace Y] (f : EquivariantMap ℤˣ X Y)
    (hf : IsLocalHomeomorph f.toContinuousMap) {d : ℕ} (hd : Odd d)
    (hcard : ∀ y, Nat.card (f.toContinuousMap ⁻¹' {y}) = d) : ht X = ht Y := by
  refine le_antisymm (ht_le_of_equivariantMap f) (le_of_forall_natCast_le fun n hn => ?_)
  cases n with
  | zero =>
    obtain ⟨y⟩ := heightGE_zero_iff.1 (le_ht_iff.1 hn)
    have h : Nat.card (f.toContinuousMap ⁻¹' {y}) ≠ 0 := by rw [hcard y]; exact hd.pos.ne'
    obtain ⟨x, -⟩ := (Nat.card_ne_zero.1 h).1
    exact le_ht_iff.2 (heightGE_zero_iff.2 ⟨x⟩)
  | succ n =>
    by_contra hc
    have h1 : HeightLE X n := heightLE_iff_not_heightGE.2 fun h2 => hc (le_ht_iff.2 h2)
    exact (le_ht_iff.1 hn).not_heightLE (h1.of_odd_cover f hf hd hcard)

end Z2

end TopComb
