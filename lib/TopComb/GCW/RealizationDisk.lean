module

public import TopComb.GCW.RealizationHurewicz
public import TauCeti.Topology.Homotopy.Extension.Ball

/-!
# Realizing a relative difference against an arbitrary disk map

Start with a generalized loop realizing a specified homology class against a constant
map. Reverse the contraction of the disk to deform the constant map to the given one.
Extend the same boundary homotopy from the loop. Simultaneous transport preserves
the relative difference, so the map obtained has the prescribed boundary and class.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set TauCeti unitInterval

namespace TopComb.RelGCWComplex.PairDifference

variable {Y : Type} [TopologicalSpace Y] {n : ℕ}

/-- The cylinder of a pair, retaining only the product with the smaller space. -/
abbrev productPair (P : TopPair.{0}) : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of (I × P.fst)) {z | z.2 ∈ range P.map}

/-- The inclusion at time t. -/
def endAt (P : TopPair.{0}) (t : I) : P ⟶ productPair P :=
  TopPair.ofHom (TopCat.ofHom ⟨fun x ↦ (t, x), by fun_prop⟩)
    (TopCat.ofHom ⟨fun x ↦ ⟨(t, P.map x), x, rfl⟩, by fun_prop⟩) rfl

/-- The endpoint inclusions are homotopic through maps of pairs. -/
def endsHomotopy (P : TopPair.{0}) : TopPair.Homotopy (endAt P 0) (endAt P 1) where
  fst := {
    toFun := id
    continuous_toFun := continuous_id
    map_zero_left := fun _ ↦ rfl
    map_one_left := fun _ ↦ rfl }
  snd := {
    toFun := fun z ↦ ⟨(z.1, P.map z.2), z.2, rfl⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun _ ↦ rfl
    map_one_left := fun _ ↦ rfl }
  w := rfl

/-- Two homotopies with the same restriction to the subspace preserve the
difference on relative homology. -/
theorem transport (P : TopPair.{0}) (f g f' g' : P.fst ⟶ TopCat.of Y)
    (he : P.map ≫ f = P.map ≫ g) (he' : P.map ≫ f' = P.map ≫ g')
    (F : f.hom.Homotopy f'.hom) (H : g.hom.Homotopy g'.hom)
    (h : ∀ t (x : P.snd), F (t, P.map x) = H (t, P.map x)) (n : ℕ) :
    HomologicalComplex.homologyMap (chains ℤ P f g he) n =
      HomologicalComplex.homologyMap (chains ℤ P f' g' he') n := by
  let a : (productPair P).fst ⟶ TopCat.of Y := TopCat.ofHom F.toContinuousMap
  let b : (productPair P).fst ⟶ TopCat.of Y := TopCat.ofHom H.toContinuousMap
  have e : (productPair P).map ≫ a = (productPair P).map ≫ b := by
    ext z
    rcases z with ⟨⟨t, y⟩, x, hx⟩
    change P.map x = y at hx
    subst y
    exact h t x
  have e₀ := precomp_homology ℤ (endAt P 0) a b e f g he
    (by ext x; exact F.map_zero_left _) (by ext x; exact H.map_zero_left _) n
  have e₁ := precomp_homology ℤ (endAt P 1) a b e f' g' he'
    (by ext x; exact F.map_one_left _) (by ext x; exact H.map_one_left _) n
  rw [(endsHomotopy P).congr_singularHomologyMap] at e₀
  exact e₀.symm.trans e₁

/-- The boundary of the standard disk has the homotopy extension property. -/
theorem disk_hep (n : ℕ) :
    HasHomotopyExtensionProperty (range (TopCat.diskBoundaryInclusion.{0} n)) := by
  let e := diskHomeomorphClosedBall.{0} n
  have he : e.symm '' (Subtype.val ⁻¹' Metric.sphere (0 : Fin n → ℝ) 1) =
      range (TopCat.diskBoundaryInclusion.{0} n) := by
    ext z
    rw [← norm_diskHomeomorphClosedBall_eq_one_iff, ← mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨x, hx, rfl⟩
      change ((e (e.symm x)) : Fin n → ℝ) ∈ _
      rw [e.apply_symm_apply]
      exact hx
    · exact fun hz ↦ ⟨e z, hz, e.symm_apply_apply z⟩
  rw [← he]
  exact hasHomotopyExtensionProperty_sphere_closedBall.image e.symm

/-- Transport a pair of disk maps when deforming the second map. The first
map can be deformed simultaneously with identical boundary values. -/
theorem transport_disk (f g g' : TopCat.disk.{0} n ⟶ TopCat.of Y)
    (he : TopCat.diskBoundaryInclusion n ≫ f = TopCat.diskBoundaryInclusion n ≫ g)
    (H : g.hom.Homotopy g'.hom) :
    ∃ f' : TopCat.disk.{0} n ⟶ TopCat.of Y,
      ∃ he' : TopCat.diskBoundaryInclusion n ≫ f' = TopCat.diskBoundaryInclusion n ≫ g',
        diskValue f' g' he' = diskValue f g he := by
  let D := range (TopCat.diskBoundaryInclusion.{0} n)
  let h : C(I × D, Y) := ⟨fun z ↦ H (z.1, z.2.1),
    H.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  have h₀ : ∀ x : D, h (0, x) = f x.1 := by
    rintro ⟨_, x, rfl⟩
    exact (H.map_zero_left _).trans (ConcreteCategory.congr_hom he x).symm
  obtain ⟨L, hL, hL'⟩ := (disk_hep n).exists_extension f.hom h h₀
  let f' : TopCat.disk.{0} n ⟶ TopCat.of Y :=
    TopCat.ofHom ⟨fun x ↦ L (1, x), L.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let F : f.hom.Homotopy f'.hom :=
    { toContinuousMap := L
      map_zero_left := hL
      map_one_left := fun _ ↦ rfl }
  have e : TopCat.diskBoundaryInclusion n ≫ f' = TopCat.diskBoundaryInclusion n ≫ g' := by
    ext x
    exact (hL' 1 ⟨_, x, rfl⟩).trans (H.map_one_left _)
  have hd := transport (diskBoundaryPair n) f g f' g' he e F H
    (fun t x ↦ hL' t ⟨_, x, rfl⟩) n
  refine ⟨f', e, ?_⟩
  unfold diskValue
  rw [hd]

/-- For n at least two, every integral homology class of an (n−1)-connected
space occurs as the disk difference against a prescribed map, with the boundary fixed. -/
theorem exists_diskValue
    (hY : ∀ k < n + 2, ∀ y : Y, Subsingleton (HomotopyGroup (Fin k) Y y))
    (g : TopCat.disk.{0} (n + 2) ⟶ TopCat.of Y)
    (v : ((TopCat.toSSet.obj (TopCat.of Y)).homology (ModuleCat.of ℤ ℤ) (n + 2) : ModuleCat ℤ)) :
    ∃ f : TopCat.disk.{0} (n + 2) ⟶ TopCat.of Y,
      ∃ h : TopCat.diskBoundaryInclusion (n + 2) ≫ f =
        TopCat.diskBoundaryInclusion (n + 2) ≫ g, diskValue f g h = v := by
  let y : Y := g (diskCenter (n + 2))
  obtain ⟨f, hf, hv⟩ := exists_diskValue_point (y := y) (fun k hk ↦ hY k hk y) v
  have H : (point (TopCat.disk.{0} (n + 2)) y).hom.Homotopy g.hom :=
    (ContinuousMap.Homotopy.refl g.hom).comp (diskContraction (n + 2)).symm
  obtain ⟨f', he', hd⟩ := transport_disk f (point _ y) g hf H
  exact ⟨f', he', hd.trans hv⟩

end TopComb.RelGCWComplex.PairDifference
