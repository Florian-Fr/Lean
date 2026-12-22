module

public import TopComb.GCW.RealizationDisk
public import TopComb.GCW.DifferenceHomotopy

/-!
# Equivariant realization of arbitrary difference cochains

Work with a discrete group, free n-cells, n at least two and an (n−1)-connected
target. On each representative cell, realize the desired value using the disk
difference construction. Extend by translation and use the weak topology to glue.
The cellwise description of the difference identifies the resulting cochain on a
set of orbit representatives, hence on every ordinary cell.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology

namespace TopComb.RelGCWComplex

open PairDifference

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  {K : RelGCWComplex.{0, 0} G C D} {Y : Type} [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] {n : ℕ}

/-- The ordinary cell in the orbit of `j` at the identity coset. -/
def representativeCell (K : RelGCWComplex.{0, 0} G C D) (n : ℕ) (j : K.cell n) : K.OrdCell n :=
  ⟨j, ((1 : G) : G ⧸ K.isotropy n j)⟩

/-- An equivariant cochain is determined by its values on the identity cosets. -/
theorem cochain_ext_representatives {M : Rep ℤ G} {f g : (K.cellularChains ℤ).X n ⟶ M}
    (h : ∀ j, f.hom (K.cellularBasis ℤ n (K.representativeCell n j)) =
      g.hom (K.cellularBasis ℤ n (K.representativeCell n j))) : f = g := by
  refine Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _
    ((K.cellularBasis ℤ n).ext ?_))
  rintro ⟨j, q⟩
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
  have he : ((K.cellularChains ℤ).X n).ρ γ
      (K.cellularBasis ℤ n (K.representativeCell n j)) =
      K.cellularBasis ℤ n ⟨j, (γ : G ⧸ K.isotropy n j)⟩ := by
    rw [K.cellularChains_basis]
    change K.cellularBasis ℤ n ⟨j, ((γ * 1 : G) : G ⧸ K.isotropy n j)⟩ = _
    rw [mul_one]
  rw [← he, Representation.IntertwiningMap.toLinearMap_apply,
    Representation.IntertwiningMap.toLinearMap_apply, f.hom.isIntertwining,
    g.hom.isIntertwining, h]

namespace SkeletonGMap

/-- The restriction to the characteristic disk of a representative cell. -/
def onDisk (a : SkeletonGMap K (Y := Y) n) (j : K.cell n) :
    TopCat.disk.{0} n ⟶ TopCat.of Y :=
  letI := K.toRelCWComplex
  TauCeti.cellDiskHom (C := C) (K.representativeCell n j) ≫ a.top

omit [ContinuousSMul G Y] in
theorem onDisk_apply (a : SkeletonGMap K (Y := Y) n) (j : K.cell n) (x : TopCat.disk.{0} n)
    (hx : K.charMap n j (TauCeti.diskHomeomorphClosedBall n x) ∈ K.skeletonLT (n + 1)) :
    a.onDisk j x =
      a.toFun ⟨K.charMap n j (TauCeti.diskHomeomorphClosedBall n x), hx⟩ := by
  let := K.toRelCWComplex
  refine congrArg a.toFun (Subtype.ext ?_)
  exact (TauCeti.coe_cellDiskHom_apply (C := C) (K.representativeCell n j) x).trans
    (((K.cells n).ordMap_mk j 1 _).trans (one_smul G _))

omit [ContinuousSMul G Y] in
theorem EqOnBelow.onDisk {a b : SkeletonGMap K (Y := Y) n} (e : a.EqOnBelow b) (j : K.cell n) :
    TopCat.diskBoundaryInclusion n ≫ a.onDisk j =
      TopCat.diskBoundaryInclusion n ≫ b.onDisk j := by
  let := K.toRelCWComplex
  let φ := TauCeti.characteristicCellPairMap C (K.representativeCell n j)
  have h : (TauCeti.diskBoundaryPair n).map ≫ TopPair.Hom.fst φ =
      TopPair.Hom.snd φ ≫ (TauCeti.skeletonPair C n).map := (TopPair.Hom.w _).symm
  erw [TauCeti.characteristicCellPairMap_fst] at h
  unfold SkeletonGMap.onDisk
  erw [← Category.assoc, ← Category.assoc, h, Category.assoc, Category.assoc,
    map_comp_top_eq e]
  rfl

/-- The value of the difference cochain on a representative cell is the relative
disk difference on its characteristic map. -/
theorem differenceCochain_onDisk {a b : SkeletonGMap K (Y := Y) n} (e : a.EqOnBelow b)
    (j : K.cell n) :
    (K.differenceCochain ℤ a b e).hom (K.cellularBasis ℤ n (K.representativeCell n j)) =
      diskValue (a.onDisk j) (b.onDisk j) (e.onDisk j) := by
  let := K.toRelCWComplex
  let i := K.representativeCell n j
  have hp := precomp_homology ℤ (TauCeti.characteristicCellPairMap C i) a.top b.top
    (map_comp_top_eq e) (a.onDisk j) (b.onDisk j) (e.onDisk j)
    (by rw [TauCeti.characteristicCellPairMap_fst]; rfl)
    (by rw [TauCeti.characteristicCellPairMap_fst]; rfl) n
  have h := TauCeti.ι_cellularChainGroupIso_inv_eq_singularHomologyMap_characteristicCellPairMap
    C (ModuleCat.of ℤ ℤ) n i
  have key := congrArg (fun f ↦ f ≫ HomologicalComplex.homologyMap
    (chains ℤ _ _ _ (map_comp_top_eq e)) n) h
  erw [Category.assoc (TauCeti.singularHomologyDiskBoundaryPairIso _ _).inv, hp] at key
  have v := congrArg (fun f ↦ ModuleCat.Hom.hom f (1 : ℤ)) key
  change HomologicalComplex.homologyMap (K.diffRelChains ℤ a b e) n
    (TauCeti.cellularChainBasis C ℤ n i) = _
  rw [TauCeti.cellularChainBasis_apply]
  exact v

/-- Glue a family of prescribed maps on the representative disks of the free
n-cells. The boundary agreement is with the original map, which is kept below n. -/
theorem glue_disks [Nonempty Y] (a : SkeletonGMap K (Y := Y) n)
    (hfree : ∀ j, K.isotropy n j = ⊥)
    (f : K.cell n → (TopCat.disk.{0} n ⟶ TopCat.of Y))
    (hf : ∀ j, TopCat.diskBoundaryInclusion n ≫ f j =
      TopCat.diskBoundaryInclusion n ≫ a.onDisk j) :
    ∃ b : SkeletonGMap K (Y := Y) n, b.EqOnBelow a ∧ ∀ j, b.onDisk j = f j := by
  classical
  obtain ⟨y⟩ := ‹Nonempty Y›
  let c := K.cells n
  let g : Unit × X → Y := fun p ↦ if h : p.2 ∈ K.skeletonLT n then a.below ⟨p.2, h⟩ else y
  have eg : ∀ w x (hx : x ∈ K.skeletonLT n), g (w, x) = a.below ⟨x, hx⟩ :=
    fun _ _ hx ↦ dite_eq_left hx
  have hg : ContinuousOn g (univ ×ˢ K.skeletonLT n) :=
    continuousOn_iff_continuous_domRestrict.2 ((a.below.continuous.comp
      (f := fun p : ↥(univ ×ˢ K.skeletonLT n : Set (Unit × X)) ↦
        (⟨p.1.2, p.2.2⟩ : K.skeletonLT n))
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)).congr
      fun z ↦ (eg _ _ z.2.2).symm)
  have hgG : ∀ (γ : G) w, ∀ x ∈ K.skeletonLT n, g (w, γ • x) = γ • g (w, x) := by
    intro γ w x hx
    rw [eg _ _ (K.smul_mem_skeletonLT γ hx), eg _ _ hx]
    exact a.map_smul γ ⟨x, K.skeletonLT_subset_succ n hx⟩
  let e := TauCeti.diskHomeomorphClosedBall.{0} n
  let k : c.ι → C(Unit × CubeDisk n, Y) := fun j ↦
    (f j).hom.comp ⟨fun p ↦ e.symm p.2, e.symm.continuous.comp continuous_snd⟩
  have hfix : ∀ j, ∀ γ ∈ c.isotropy j, ∀ p, γ • k j p = k j p := by
    intro j γ hγ p
    change γ ∈ K.isotropy n j at hγ
    rw [hfree j, Subgroup.mem_bot] at hγ
    rw [hγ, one_smul]
  have hk : ∀ j w (x : CubeDisk n), ‖(x : Fin n → ℝ)‖ = 1 →
      k j (w, x) = g (w, c.charMap j x) := by
    intro j w x hx
    have hs : e.symm x ∈ range (TopCat.diskBoundaryInclusion n) := by
      rw [← TauCeti.norm_diskHomeomorphClosedBall_eq_one_iff, e.apply_symm_apply]
      exact hx
    obtain ⟨s, hs⟩ := hs
    have he : f j (e.symm x) = a.onDisk j (e.symm x) := by
      rw [← hs]
      exact ConcreteCategory.congr_hom (hf j) s
    rw [eg _ _ (c.charMap_mem_base j x hx)]
    refine he.trans ((a.onDisk_apply j _ (c.charMap_mem j _)).trans ?_)
    exact congrArg a.toFun (Subtype.ext (congrArg (K.charMap n j) (e.apply_symm_apply x)))
  obtain ⟨L, hL, hLG, hLA, hLk⟩ :=
    c.exists_extend_prod (W := Unit) (K.isClosed_skeletonLT _) g hg hgG k hfix hk
  let b : SkeletonGMap K (Y := Y) n :=
    ⟨⟨fun x ↦ L ((), x.1), hL.comp_continuous
      (continuous_const.prodMk continuous_subtype_val) fun x ↦ ⟨trivial, x.2⟩⟩,
      fun γ x ↦ hLG γ () x.1 x.2⟩
  refine ⟨b, fun x hx ↦ (hLA () x hx).trans (eg _ _ hx), fun j ↦ ?_⟩
  ext z
  have hz := hLk j () 1 (e z)
  rw [one_smul, one_smul] at hz
  exact (b.onDisk_apply j z (c.charMap_mem j _)).trans
    (hz.trans (congrArg (f j).hom (e.symm_apply_apply z)))

end SkeletonGMap

section Realization

variable [Nonempty Y] {m : ℕ}
  (hY : ∀ k < m + 2, ∀ y : Y, Subsingleton (HomotopyGroup (Fin k) Y y))
  (hfree : ∀ j, K.isotropy (m + 2) j = ⊥)

include hY hfree

/-- **Realization, varying the first map.** Modify a map on the free n-cells
to realize any equivariant n-cochain with integral homology coefficients. -/
theorem realize_difference_left (a : SkeletonGMap K (Y := Y) (m + 2))
    (c : (K.cellularChains ℤ).X (m + 2) ⟶ homologyRep G ℤ Y (m + 2)) :
    ∃ b : SkeletonGMap K (Y := Y) (m + 2), ∃ e : b.EqOnBelow a,
      K.differenceCochain ℤ b a e = c := by
  choose f h hf using fun j ↦ exists_diskValue hY (a.onDisk j)
    (c.hom (K.cellularBasis ℤ _ (K.representativeCell _ j)))
  obtain ⟨b, e, hb⟩ := a.glue_disks hfree f h
  refine ⟨b, e, cochain_ext_representatives fun j ↦ ?_⟩
  refine (SkeletonGMap.differenceCochain_onDisk e j).trans ?_
  have he := e.onDisk j
  exact (show diskValue (b.onDisk j) (a.onDisk j) he =
      diskValue (f j) (a.onDisk j) (h j) by
    have hbj := hb j
    revert he
    rw [hbj]
    exact fun _ ↦ rfl).trans (hf j)

/-- **Realization, varying the second map.** This is the order of subtraction
used in the extension argument. -/
theorem realize_difference_right (a : SkeletonGMap K (Y := Y) (m + 2))
    (c : (K.cellularChains ℤ).X (m + 2) ⟶ homologyRep G ℤ Y (m + 2)) :
    ∃ b : SkeletonGMap K (Y := Y) (m + 2), ∃ e : a.EqOnBelow b,
      K.differenceCochain ℤ a b e = c := by
  obtain ⟨b, e, hd⟩ := realize_difference_left hY hfree a (-c)
  have e' : a.EqOnBelow b := fun x hx ↦ (e x hx).symm
  have he := differenceCochain_add ℤ e' e (fun _ _ ↦ rfl)
  have h₀ := SkeletonGMap.BelowHomotopy.difference_refl ℤ a
  erw [SkeletonGMap.BelowHomotopy.difference_constant] at h₀
  rw [hd, h₀, ← sub_eq_add_neg] at he
  exact ⟨b, e', sub_eq_zero.mp he⟩

end Realization

end TopComb.RelGCWComplex
