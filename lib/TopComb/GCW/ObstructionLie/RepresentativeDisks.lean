module

public import TopComb.GCW.OrbitFree
public import TopComb.GCW.RealizationImage

/-!
# Characteristic disks of representative cells for a topological group

Let `K` be a relative `G`-complex, `N` a path-connected normal subgroup of `G` with discrete
quotient. The characteristic map of an equivariant cell, restricted to the disk over the unit
element of `G`, is a map of pairs `(Dⁿ, Sⁿ⁻¹) → (Xₙ, Xₙ₋₁)`. The classes of these disks generate
the cellular chain group `Hₙ(Xₙ, Xₙ₋₁)` as a module over the group ring of `G/N`, so an equivariant
cochain is determined by its values on them. If the `n`-cells are free, prescribed maps on the
representative disks, which agree on the boundary with a `G`-map of `Xₙ`, can be glued to a
`G`-map of `Xₙ`.

These facts replace, for groups of positive dimension, the ordinary cells of the underlying
CW complex that are available for a discrete group. T. tom Dieck, *Transformation Groups*,
II(3.11)–(3.13).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology TauCeti

namespace TopComb

namespace DiskFamily

/-- The standard disk with its boundary sphere as the family of disks over a point. -/
def ofDisk (n : ℕ) : diskBoundaryPair.{0} n ⟶ pair Unit n :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun x ↦ (diskHomeomorphClosedBall n x, ()),
      (diskHomeomorphClosedBall n).continuous.prodMk continuous_const⟩)
    (TopCat.ofHom ⟨fun s ↦ ⟨(diskHomeomorphClosedBall n (TopCat.diskBoundaryInclusion n s), ()),
      (norm_diskHomeomorphClosedBall_eq_one_iff _).2 ⟨s, rfl⟩⟩,
      (((diskHomeomorphClosedBall n).continuous.comp
        (TopCat.diskBoundaryInclusion n).hom.continuous).prodMk continuous_const).subtype_mk _⟩)
    rfl

/-- The disk as a family with one member is the disk with its boundary sphere. -/
instance (n : ℕ) : IsIso (ofDisk n) := by
  let e : TopCat.disk.{0} n ≅ TopCat.of (CubeDisk n × Unit) := TopCat.isoOfHomeo
    ((diskHomeomorphClosedBall.{0} n).trans (Homeomorph.prodPUnit _).symm)
  have : IsIso (TopPair.Hom.fst (ofDisk n)) := e.isIso_hom
  refine TopPair.isIso_of_isIso_fst_of_surjective_snd _ ?_
  rintro ⟨⟨x, u⟩, hx⟩
  obtain ⟨z, rfl⟩ := (diskHomeomorphClosedBall.{0} n).surjective x
  obtain ⟨s, rfl⟩ := (norm_diskHomeomorphClosedBall_eq_one_iff z).1 hx
  exact ⟨s, rfl⟩

/-- The generator over a point is a multiple of the class of the standard disk, so additive maps
which agree on the disk agree on the generator. -/
theorem eq_on_gen (n : ℕ) {A : Type*} [AddCommGroup A] (f g : group ℤ Unit n →+ A)
    (h : f (TopPair.singularHomologyMap (ofDisk n) (ModuleCat.of ℤ ℤ) n
        ((singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ ℤ) n).inv 1)) =
      g (TopPair.singularHomologyMap (ofDisk n) (ModuleCat.of ℤ ℤ) n
        ((singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ ℤ) n).inv 1))) :
    f (gen ℤ Unit n ()) = g (gen ℤ Unit n ()) := by
  obtain ⟨y, hy⟩ := (ConcreteCategory.bijective_of_isIso
    (TopPair.singularHomologyMap (ofDisk n) (ModuleCat.of ℤ ℤ) n)).2 (gen ℤ Unit n ())
  let i := singularHomologyDiskBoundaryPairIso.{0} (ModuleCat.of ℤ ℤ) n
  let q := i.inv ≫ TopPair.singularHomologyMap (ofDisk n) (ModuleCat.of ℤ ℤ) n
  let u : ℤ →+ group ℤ Unit n := q.hom.toAddMonoidHom
  have e : f.comp u = g.comp u := AddMonoidHom.ext_int h
  have hq : u (i.hom y) = gen ℤ Unit n () := by
    refine Eq.trans ?_ hy
    change (i.hom ≫ i.inv ≫ TopPair.singularHomologyMap (ofDisk n) (ModuleCat.of ℤ ℤ) n) y = _
    rw [Iso.hom_inv_id_assoc]
  rw [← hq]
  exact DFunLike.congr_fun e (i.hom y)

end DiskFamily

namespace RelGCWComplex

variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  (K : RelGCWComplex.{0, 0} G C D)

/-- The translate by `g` of the characteristic disk of a cell, on the standard disk. -/
def translatedDisk (n : ℕ) (j : K.cell n) (g : G) : diskBoundaryPair.{0} n ⟶ K.filteredPair n :=
  DiskFamily.ofDisk n ≫ K.componentDisk n j g

/-- The values of a translated characteristic disk. -/
theorem translatedDisk_fst (n : ℕ) (j : K.cell n) (g : G) (x : TopCat.disk.{0} n) :
    (TopPair.Hom.fst (K.translatedDisk n j g) x : K.skeletonLT (n + 1)).val =
      g • K.charMap n j (diskHomeomorphClosedBall n x) := by
  unfold translatedDisk
  rw [TopPair.Hom.fst_comp]
  exact K.componentDisk_fst n j g _

/-- Translates of translated characteristic disks. -/
theorem translatedDisk_shift (n : ℕ) (j : K.cell n) (g h : G) :
    K.translatedDisk n j h ≫ K.shiftPair n g = K.translatedDisk n j (g * h) := by
  unfold translatedDisk
  rw [Category.assoc, K.componentDisk_shift]

/-- The class of a disk `(Dⁿ, Sⁿ⁻¹) → (Xₙ, Xₙ₋₁)` in the cellular chain group. -/
def classOfDisk {n : ℕ} (φ : diskBoundaryPair.{0} n ⟶ K.filteredPair n) : K.skeletalModule ℤ n :=
  TopPair.singularHomologyMap φ (ModuleCat.of ℤ ℤ) n
    ((singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ ℤ) n).inv 1)

omit [IsTopologicalGroup G] in
/-- The translate of the class of a disk is the class of the translated disk. -/
theorem shift_classOfDisk {n : ℕ} (φ : diskBoundaryPair.{0} n ⟶ K.filteredPair n) (g : G) :
    TopPair.singularHomologyMap (K.shiftPair n g) (ModuleCat.of ℤ ℤ) n (K.classOfDisk φ) =
      K.classOfDisk (φ ≫ K.shiftPair n g) := by
  unfold classOfDisk
  rw [TopPair.singularHomologyMap_comp, ModuleCat.comp_apply]

variable (N : Subgroup G) [N.Normal] [DiscreteTopology (G ⧸ N)] [PathConnectedSpace N]

/-- Additive maps which agree on the class of a translated characteristic disk agree on the
corresponding basis vector. -/
theorem eq_on_componentBasis {n : ℕ} (j : K.cell n) (γ : G) {A : Type*} [AddCommGroup A]
    (f g : K.skeletalModule ℤ n →+ A)
    (h : f (K.classOfDisk (K.translatedDisk n j γ)) = g (K.classOfDisk (K.translatedDisk n j γ))) :
    f (K.componentBasis N ℤ n ⟨j, (γ : G ⧸ N)⟩) =
      g (K.componentBasis N ℤ n ⟨j, (γ : G ⧸ N)⟩) := by
  let u := (TopPair.singularHomologyMap (K.componentDisk n j γ)
    (ModuleCat.of ℤ ℤ) n).hom.toAddMonoidHom
  have hu : K.classOfDisk (K.translatedDisk n j γ) =
      u (TopPair.singularHomologyMap (DiskFamily.ofDisk n) (ModuleCat.of ℤ ℤ) n
        ((singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ ℤ) n).inv 1)) := by
    unfold classOfDisk translatedDisk
    rw [TopPair.singularHomologyMap_comp, ModuleCat.comp_apply]
    rfl
  rw [K.componentBasis_apply N ℤ n j γ]
  rw [hu] at h
  exact DiskFamily.eq_on_gen n (f.comp u) (g.comp u) h

include N in
/-- Homomorphisms on `Hₙ(Xₙ, Xₙ₋₁)` are determined by the classes of disks. -/
theorem hom_ext_disks {n : ℕ} {A : Type*} [AddCommGroup A] [Module ℤ A]
    {f g : K.skeletalModule ℤ n →ₗ[ℤ] A}
    (h : ∀ φ : diskBoundaryPair.{0} n ⟶ K.filteredPair n,
      f (K.classOfDisk φ) = g (K.classOfDisk φ)) : f = g := by
  refine (K.componentBasis N ℤ n).ext ?_
  rintro ⟨j, u⟩
  obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective u
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective r
  exact K.eq_on_componentBasis N j γ f.toAddMonoidHom g.toAddMonoidHom (h _)

/-- **An equivariant cochain is determined by its values on the characteristic disks** of the
representative cells. -/
theorem componentCochain_ext {n : ℕ} {M : Rep ℤ (G ⧸ N)}
    {f g : (K.componentChains ℤ N).X n ⟶ M}
    (h : ∀ j, f.hom.toLinearMap (K.classOfDisk (K.translatedDisk n j 1)) =
      g.hom.toLinearMap (K.classOfDisk (K.translatedDisk n j 1))) : f = g := by
  refine Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _
    ((K.componentBasis N ℤ n).ext ?_))
  rintro ⟨j, u⟩
  obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective u
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective r
  refine K.eq_on_componentBasis N j γ f.hom.toLinearMap.toAddMonoidHom
    g.hom.toLinearMap.toAddMonoidHom ?_
  have ht : ((K.componentChains ℤ N).X n).ρ (γ : G ⧸ N)
      (K.classOfDisk (K.translatedDisk n j 1)) = K.classOfDisk (K.translatedDisk n j γ) :=
    (K.shift_classOfDisk _ γ).trans
      (congrArg K.classOfDisk ((K.translatedDisk_shift n j γ 1).trans (by rw [mul_one])))
  rw [← ht]
  exact (Representation.IntertwiningMap.isIntertwining _ _ f.hom (γ : G ⧸ N) _).trans
    ((congrArg (M.ρ (γ : G ⧸ N)) (h j)).trans
      (Representation.IntertwiningMap.isIntertwining _ _ g.hom (γ : G ⧸ N) _).symm)

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
variable {K} in
/-- A `G`-map on `Xₙ` as a morphism of spaces. -/
abbrev SkeletonGMap.toHom {Y : Type} [TopologicalSpace Y] [MulAction G Y] {n : ℕ}
    (a : SkeletonGMap K (Y := Y) n) : TopCat.of (K.skeletonLT (n + 1)) ⟶ TopCat.of Y :=
  TopCat.ofHom a.toFun

section Glue

variable {K} {Y : Type} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {n : ℕ}

namespace SkeletonGMap

/-- The restriction of a `G`-map on `Xₙ` to the characteristic disk of a representative cell. -/
def onCell (a : SkeletonGMap K (Y := Y) n) (j : K.cell n) : TopCat.disk.{0} n ⟶ TopCat.of Y :=
  TopPair.Hom.fst (K.translatedDisk n j 1) ≫ a.toHom

omit [ContinuousSMul G Y] in
/-- The values on a characteristic disk. -/
theorem onCell_apply (a : SkeletonGMap K (Y := Y) n) (j : K.cell n) (x : TopCat.disk.{0} n) :
    a.onCell j x = a.toFun ⟨K.charMap n j (diskHomeomorphClosedBall n x),
      (K.cells n).charMap_mem j _⟩ :=
  congrArg a.toFun (Subtype.ext ((K.translatedDisk_fst n j 1 x).trans (one_smul G _)))

omit [IsTopologicalGroup G] [ContinuousSMul G X] [ContinuousSMul G Y] in
/-- Maps which agree on `Xₙ₋₁` have equal composites with its inclusion. -/
theorem EqOnBelow.comp_eq {a b : SkeletonGMap K (Y := Y) n} (e : a.EqOnBelow b) :
    (K.filteredPair n).map ≫ a.toHom = (K.filteredPair n).map ≫ b.toHom := by
  ext x
  exact e x.1 x.2

omit [ContinuousSMul G Y] in
/-- Maps which agree on `Xₙ₋₁` agree on the boundary spheres of the characteristic disks. -/
theorem EqOnBelow.onCell {a b : SkeletonGMap K (Y := Y) n} (e : a.EqOnBelow b) (j : K.cell n) :
    TopCat.diskBoundaryInclusion n ≫ a.onCell j =
      TopCat.diskBoundaryInclusion n ≫ b.onCell j := by
  have h : TopCat.diskBoundaryInclusion n ≫ TopPair.Hom.fst (K.translatedDisk n j 1) =
      TopPair.Hom.snd (K.translatedDisk n j 1) ≫ (K.filteredPair n).map :=
    (TopPair.Hom.w _).symm
  ext s
  have hs := ConcreteCategory.congr_hom h s
  have he := ConcreteCategory.congr_hom e.comp_eq (TopPair.Hom.snd (K.translatedDisk n j 1) s)
  exact (congrArg a.toFun hs).trans (he.trans (congrArg b.toFun hs).symm)

/-- **Gluing along free cells.** Prescribed maps on the representative disks of the free `n`-cells
which agree on the boundary with a `G`-map `a` on `Xₙ` are the restrictions of a `G`-map which
agrees with `a` on `Xₙ₋₁`. -/
theorem exists_onCell_eq [Nonempty Y] (a : SkeletonGMap K (Y := Y) n)
    (hfree : ∀ j, K.isotropy n j = ⊥) (f : K.cell n → (TopCat.disk.{0} n ⟶ TopCat.of Y))
    (hf : ∀ j, TopCat.diskBoundaryInclusion n ≫ f j =
      TopCat.diskBoundaryInclusion n ≫ a.onCell j) :
    ∃ b : SkeletonGMap K (Y := Y) n, b.EqOnBelow a ∧ ∀ j, b.onCell j = f j := by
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
  let e := diskHomeomorphClosedBall.{0} n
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
    obtain ⟨z, rfl⟩ := e.surjective x
    obtain ⟨s, hs⟩ := (norm_diskHomeomorphClosedBall_eq_one_iff z).1 hx
    have he : f j z = a.onCell j z := by
      rw [← hs]
      exact ConcreteCategory.congr_hom (hf j) s
    rw [eg _ _ (c.charMap_mem_base j _ hx)]
    exact (congrArg (f j).hom (e.symm_apply_apply z)).trans (he.trans (a.onCell_apply j z))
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
  exact (b.onCell_apply j z).trans (hz.trans (congrArg (f j).hom (e.symm_apply_apply z)))

/-- The attaching sphere of a representative `(n + 1)`-cell followed by a map on `Xₙ`. -/
def onAttachingSphere (a : SkeletonGMap K (Y := Y) n) (j : K.cell (n + 1)) :
    TopCat.diskBoundary.{0} (n + 1) ⟶ TopCat.of Y :=
  TopPair.Hom.snd (K.translatedDisk (n + 1) j 1) ≫ a.toHom

omit [ContinuousSMul G X] in
/-- **Extension over free cells.** A `G`-map on `Xₙ` extends over `Xₙ₊₁` if its composites with
the attaching spheres of the representative cells are null-homotopic. -/
theorem extendable_of_nullhomotopic [ContinuousSMul G X] (a : SkeletonGMap K (Y := Y) n)
    (hfree : ∀ j, K.isotropy (n + 1) j = ⊥)
    (h : ∀ j, (a.onAttachingSphere j).hom.Nullhomotopic) : a.Extendable := by
  have hk (j : K.cell (n + 1)) : ∃ k : C(CubeDisk (n + 1), Y),
      ∀ (x : CubeDisk (n + 1)) (hx : ‖(x : Fin (n + 1) → ℝ)‖ = 1),
        k x = a.toFun ⟨K.charMap (n + 1) j x, (K.cells (n + 1)).charMap_mem_base j x hx⟩ := by
    obtain ⟨F, hF⟩ :=
      (TopCat.Hom.nullhomotopic_iff_exists_diskBoundaryInclusion_comp_eq _).1 (h j)
    let e := diskHomeomorphClosedBall.{0} (n + 1)
    refine ⟨F.hom.comp ⟨e.symm, e.symm.continuous⟩, fun x hx ↦ ?_⟩
    obtain ⟨z, rfl⟩ := e.surjective x
    obtain ⟨s, rfl⟩ := (norm_diskHomeomorphClosedBall_eq_one_iff z).1 hx
    refine (congrArg F.hom (e.symm_apply_apply _)).trans
      ((ConcreteCategory.congr_hom hF s).trans (congrArg a.toFun (Subtype.ext ?_)))
    have hw := congrArg Subtype.val
      (ConcreteCategory.congr_hom (TopPair.Hom.w (K.translatedDisk (n + 1) j 1)) s)
    exact hw.trans ((K.translatedDisk_fst (n + 1) j 1 _).trans (one_smul G _))
  choose k hk using hk
  exact K.exists_extend_of_cubeDisk_extension hfree a k hk

end SkeletonGMap

end Glue

end RelGCWComplex

end TopComb
