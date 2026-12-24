module

public import TopComb.EquivariantHopf.SimpleTargets.ObstructionCochain
public import TopComb.GCW.ObstructionLie.HomologyTheory

/-!
# Obstruction cochains with values in homotopy groups over the component group

T. tom Dieck, *Transformation Groups*, II(3.11) and II(3.12), for a topological group `G`, a
path-connected normal subgroup `N` with discrete quotient, and a path connected `n`-simple `G`-space
`Y`, `n = d + 2 ≥ 2`. No connectivity of `Y` below dimension `n` is assumed.

* The action of `G` on `πₙ(Y)` factors through `G/N` (`TopComb.homotopyCoefficients`).
* Maps of disks of dimension less than `m` into the skeleton `Xₘ` are compressed into `Xₘ₋₁`
  (`TopComb.RelGCWComplex.nonempty_deformation_filteredPair`). Therefore a map `h : Xₙ → Y` defines
  a homomorphism `Hₙ₊₁(Xₙ₊₁, Xₙ) → πₙ(Y)` which sends the class of a map of pairs `ς` from
  `(Dⁿ⁺¹, Sⁿ)` to the class of `h ∘ ς` on `Sⁿ` (`TopComb.HomotopyObstruction.pairHom`).
* For a `G`-map this is the obstruction cocycle (`TopComb.HomotopyObstruction.cochain`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology TauCeti
open scoped Topology.Homotopy unitInterval

namespace TopComb

open RelGCWComplex RelGCWComplex.SkeletonGMap RelGCWComplex.PairDifference SimpleTarget

/-! ### Coefficients -/

section Coefficients

variable {G : Type} [Group G] [TopologicalSpace G] (N : Subgroup G) [N.Normal]
  [PathConnectedSpace N] {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] {d : ℕ} (hY : TopologicalSpace.IsNSimple (d + 2) Y) (y₀ : Y)

omit [N.Normal] in
/-- Elements of `N` act trivially on the homotopy group of an `n`-simple `G`-space. -/
theorem homotopyRep_eq_one (g : G) (hg : g ∈ N) : (homotopyRep G hY y₀).ρ g = 1 := by
  let p : Path g 1 := ((PathConnectedSpace.somePath (⟨g, hg⟩ : N) 1).map continuous_subtype_val)
  have hp : (translation (Y := Y) g).Homotopic (.id Y) := ⟨{
    toFun := fun z ↦ p z.1 • z.2
    continuous_toFun := (p.continuous.comp continuous_fst).smul continuous_snd
    map_zero_left := fun y ↦ congrArg (· • y) p.source
    map_one_left := fun y ↦ (congrArg (· • y) p.target).trans (one_smul G y) }⟩
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨z, rfl⟩ : ∃ z, .ofMul (SimpleTarget.sphereValue hY y₀ z) = x :=
    ⟨_, (SimpleTarget.sphereValue hY y₀).apply_symm_apply x.toMul⟩
  refine (homotopyRep_ρ_sphereValue G hY y₀ g z).trans ?_
  rw [ContinuousMap.FreeHomotopySet.mapRight_eq_of_homotopic hp,
    ContinuousMap.FreeHomotopySet.mapRight_id]
  rfl

/-- **The coefficients** `πₙ(Y)`, `n = d + 2`, as a module over the group ring of `G/N`. -/
def homotopyCoefficients : Rep.{0} ℤ (G ⧸ N) :=
  Rep.of (QuotientGroup.lift N (homotopyRep G hY y₀).ρ (homotopyRep_eq_one N hY y₀))

/-- The coset of `g` acts on the homotopy group of `Y` by the translation with `g`. -/
theorem homotopyCoefficients_ρ (g : G) :
    (homotopyCoefficients N hY y₀).ρ (g : G ⧸ N) = (homotopyRep G hY y₀).ρ g := rfl

/-- A `G`-map `f : Y → Y'` induces a morphism of the coefficients. -/
def homotopyCoefficientsMap {Y' : Type} [TopologicalSpace Y'] [PathConnectedSpace Y']
    [MulAction G Y'] [ContinuousSMul G Y'] (hY' : TopologicalSpace.IsNSimple (d + 2) Y')
    (y₁ : Y') (f : C(Y, Y')) (hf : ∀ (g : G) y, f (g • y) = g • f y) :
    homotopyCoefficients N hY y₀ ⟶ homotopyCoefficients N hY' y₁ :=
  Rep.ofHom {
    toLinearMap := (valueMap y₀ hY' y₁ f).toIntLinearMap
    isIntertwining' := fun q ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      refine LinearMap.ext fun x ↦ ?_
      obtain ⟨z, rfl⟩ : ∃ z, .ofMul (SimpleTarget.sphereValue hY y₀ z) = x :=
        ⟨_, (SimpleTarget.sphereValue hY y₀).apply_symm_apply x.toMul⟩
      have h : ContinuousMap.FreeHomotopySet.mapRight f (.mapRight (translation g) z) =
          .mapRight (translation g) (.mapRight f z) := by
        induction z using ContinuousMap.FreeHomotopySet.ind with
        | h u =>
          exact congrArg ContinuousMap.FreeHomotopySet.mk (ContinuousMap.ext fun x ↦ hf g (u x))
      refine (congrArg (valueMap y₀ hY' y₁ f) (homotopyRep_ρ_sphereValue G hY y₀ g z)).trans ?_
      refine (valueMap_sphereValue hY y₀ hY' y₁ f _).trans (Eq.trans ?_
        ((congrArg ((homotopyRep G hY' y₁).ρ g) (valueMap_sphereValue hY y₀ hY' y₁ f z)).trans
          (homotopyRep_ρ_sphereValue G hY' y₁ g _)).symm)
      exact congrArg (fun u ↦ Additive.ofMul (SimpleTarget.sphereValue hY' y₁ u)) h }

end Coefficients

/-! ### Compression into the lower skeleton -/

namespace RelGCWComplex

variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  (K : RelGCWComplex.{0, 0} G C D)

/-- Cubes of dimension at most `m` in `Xₘ₊₁` can be deformed into `Xₘ`, relative to the points sent
to `Xₘ`. -/
theorem exists_homotopicRel_filteredPair {m k : ℕ} (hk : k ≤ m)
    (c : C(Fin k → I, (K.filteredPair (m + 1)).fst)) :
    ∃ c' : C(Fin k → I, (K.filteredPair (m + 1)).fst),
      c.HomotopicRel c' (c ⁻¹' range (K.filteredPair (m + 1)).map) ∧
        range c' ⊆ range (K.filteredPair (m + 1)).map := by
  let e := cubeHomeomorphClosedBall (Fin k)
  let v : C(K.skeletonLT (m + 1 + 1), X) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨g, F, h₁, h₂, h₃, -⟩ := K.exists_homotopy_skeletonLT (Nat.lt_succ_of_le hk)
    (v.comp (c.comp (e.symm : C(_, _)))) fun x ↦ (c (e.symm x)).2
  let c' : C(Fin k → I, (K.filteredPair (m + 1)).fst) :=
    ⟨fun y ↦ ⟨g (e y), K.skeletonLT_subset_succ _ (h₃ _)⟩,
      (g.continuous.comp e.continuous).subtype_mk _⟩
  refine ⟨c', ⟨{
    toFun := fun p ↦ ⟨F (p.1, e p.2), h₂ _ _⟩
    continuous_toFun := (F.continuous.comp (continuous_fst.prodMk
      (e.continuous.comp continuous_snd))).subtype_mk _
    map_zero_left := fun y ↦ Subtype.ext ((F.map_zero_left _).trans
      (congrArg (fun z ↦ (c z).1) (e.symm_apply_apply y)))
    map_one_left := fun y ↦ Subtype.ext (F.map_one_left _)
    prop' := fun t y hy ↦ ?_ }⟩, ?_⟩
  · obtain ⟨b, hb⟩ := hy
    have hv : v (c (e.symm (e y))) = (c y).1 :=
      congrArg (fun z ↦ (c z).1) (e.symm_apply_apply y)
    exact Subtype.ext ((h₁ t (e y) (hv ▸ hb ▸ b.2)).trans hv)
  · rintro _ ⟨y, rfl⟩
    exact ⟨⟨g (e y), h₃ _⟩, rfl⟩

/-- Cubes in `Xₘ₊₁` with boundary in `Xₘ` of dimension at most `m` can be deformed into `Xₘ`. -/
theorem nonempty_deformation_filteredPair (m : ℕ) : Nonempty
    (SubspaceCubeDeformation (range (K.filteredPair (m + 1)).map) (m + 1 : ℕ)) := by
  refine nonempty_subspaceCubeDeformation_iff.2 fun k hk c hc ↦ ?_
  obtain ⟨c', h1, h2⟩ := K.exists_homotopicRel_filteredPair (m := m) (k := k)
    (Nat.lt_succ_iff.1 (by exact_mod_cast hk)) c
  exact ⟨c', h1.mono hc, h2⟩

/-- The points of `Xₘ₊₁` are joined to `Xₘ` by paths. -/
theorem exists_joined_filteredPair (m : ℕ) (x : (K.filteredPair (m + 1)).fst) :
    ∃ b, Joined x ((K.filteredPair (m + 1)).map b) := by
  obtain ⟨c', ⟨H⟩, h2⟩ := K.exists_homotopicRel_filteredPair (m := m) (k := 0) (Nat.zero_le _)
    (.const _ x)
  obtain ⟨b, hb⟩ := h2 ⟨0, rfl⟩
  exact ⟨b, ⟨(H.evalAt 0).cast rfl hb⟩⟩

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- The differential of the cellular complex on the class of a map of pairs from a disk is the class
of the boundary sphere. -/
theorem skeletalBoundary_classOfDisk (n : ℕ)
    (ς : diskBoundaryPair.{0} (n + 1 + 1) ⟶ K.filteredPair (n + 1 + 1)) :
    K.skeletalBoundary ℤ (n + 1) (K.classOfDisk ς) =
      ambientProjection (K.filteredPair (n + 1)) (n + 1)
        (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd ς)) (ModuleCat.of ℤ ℤ) (n + 1)
          ((reducedSingularHomologyι (ModuleCat.of ℤ ℤ) (n + 1)).app
            (TopCat.diskBoundary.{0} (n + 1 + 1))
            ((reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℤ ℤ) (n + 1)).inv 1))) := by
  have h₁ := subspaceBoundary_naturality ς (n + 1)
  have h₂ := singularHomologyDiskBoundaryPairIso_inv_comp_singularHomologyδ.{0}
    (ModuleCat.of ℤ ℤ) (n + 1)
  have h₃ := ConcreteCategory.congr_hom h₁
    ((singularHomologyDiskBoundaryPairIso.{0} (ModuleCat.of ℤ ℤ) (n + 1 + 1)).inv 1)
  have h₄ := ConcreteCategory.congr_hom h₂ (1 : ℤ)
  exact congrArg (ambientProjection (K.filteredPair (n + 1)) (n + 1)) (h₃.trans
    (congrArg (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd ς)) (ModuleCat.of ℤ ℤ)
      (n + 1)) h₄))

end RelGCWComplex

/-! ### The obstruction cochain -/

namespace HomotopyObstruction

section RimValue

variable {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y] {d : ℕ}
  (hY : TopologicalSpace.IsNSimple (d + 2) Y) (y₀ : Y) {P Q : TopPair.{0}}

/-- The class in `πₙ(Y)`, `n = d + 2`, of `h ∘ ς` on `Sⁿ`, for a map of pairs
`ς : (Dⁿ⁺¹, Sⁿ) → (P, B)` and `h : B → Y`. -/
def rimValue (h : C(P.snd, Y)) (ς : diskBoundaryPair.{0} (d + 3) ⟶ P) :
    Additive (π_ (d + 2) Y y₀) :=
  .ofMul (SimpleTarget.sphereValue hY y₀
    (.mk (h.comp ((TopPair.Hom.snd ς).hom.comp (sphereUp (d + 2))))))

/-- The class of `h ∘ ς` depends only on the values on the sphere. -/
theorem rimValue_congr {h : C(P.snd, Y)} {h' : C(Q.snd, Y)}
    {ς : diskBoundaryPair.{0} (d + 3) ⟶ P} {ς' : diskBoundaryPair.{0} (d + 3) ⟶ Q}
    (e : ∀ x, h (TopPair.Hom.snd ς x) = h' (TopPair.Hom.snd ς' x)) :
    rimValue hY y₀ h ς = rimValue hY y₀ h' ς' :=
  congrArg (fun u ↦ Additive.ofMul (SimpleTarget.sphereValue hY y₀ (.mk u)))
    (ContinuousMap.ext fun _ ↦ e _)

/-- The class of `h ∘ ς` is natural for maps of pairs. -/
theorem rimValue_comp (h : C(Q.snd, Y)) (ς : diskBoundaryPair.{0} (d + 3) ⟶ P) (ψ : P ⟶ Q) :
    rimValue hY y₀ h (ς ≫ ψ) = rimValue hY y₀ (h.comp (TopPair.Hom.snd ψ).hom) ς := rfl

/-- The class of `h ∘ ς` is natural in the target. -/
theorem rimValue_postcomp {Y' : Type} [TopologicalSpace Y'] [PathConnectedSpace Y']
    (hY' : TopologicalSpace.IsNSimple (d + 2) Y') (y₁ : Y') (f : C(Y, Y')) (h : C(P.snd, Y))
    (ς : diskBoundaryPair.{0} (d + 3) ⟶ P) :
    rimValue hY' y₁ (f.comp h) ς = valueMap y₀ hY' y₁ f (rimValue hY y₀ h ς) :=
  (valueMap_sphereValue hY y₀ hY' y₁ f
    (.mk (h.comp ((TopPair.Hom.snd ς).hom.comp (sphereUp (d + 2)))))).symm

/-- A translation on `Y` acts on the class of `h ∘ ς` as in the coefficient module. -/
theorem rimValue_translation {G : Type} [Group G] [MulAction G Y] [ContinuousConstSMul G Y]
    (h : C(P.snd, Y)) (ς : diskBoundaryPair.{0} (d + 3) ⟶ P) (g : G) :
    rimValue hY y₀ ((translation g).comp h) ς =
      (homotopyRep G hY y₀).ρ g (rimValue hY y₀ h ς) :=
  (homotopyRep_ρ_sphereValue G hY y₀ g
    (.mk (h.comp ((TopPair.Hom.snd ς).hom.comp (sphereUp (d + 2)))))).symm

/-- The class of `h ∘ ς` vanishes if and only if this map is null-homotopic. -/
theorem rimValue_eq_zero_iff (h : C(P.snd, Y)) (ς : diskBoundaryPair.{0} (d + 3) ⟶ P) :
    rimValue hY y₀ h ς = 0 ↔ (h.comp (TopPair.Hom.snd ς).hom).Nullhomotopic := by
  refine (ofMul_eq_zero (A := π_ (d + 2) Y y₀)).trans ((sphereValue_eq_one_iff hY y₀).trans ?_)
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy.comp (.refl (⟨ULift.down, continuous_uliftDown⟩ : C(_, _)))⟩,
    fun ⟨y, hy⟩ ↦ ⟨y, hy.comp (.refl (sphereUp (d + 2)))⟩⟩

end RimValue

section PairHom

variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  (K : RelGCWComplex.{0, 0} G C D) {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y]
  {d : ℕ} (hY : TopologicalSpace.IsNSimple (d + 2) Y) (y₀ : Y)

/-- A map `h : Xₙ → Y` defines a homomorphism on `Hₙ₊₁(Xₙ₊₁, Xₙ)` which vanishes on the boundaries
of the classes of disks. -/
theorem exists_pairHom (h : C((K.filteredPair (d + 3)).snd, Y)) :
    ∃ φ : K.skeletalModule ℤ (d + 3) →ₗ[ℤ] Additive (π_ (d + 2) Y y₀),
      (∀ ς, φ (K.classOfDisk ς) = rimValue hY y₀ h ς) ∧
        ∀ ς : diskBoundaryPair.{0} (d + 3 + 1) ⟶ K.filteredPair (d + 3 + 1),
          φ (K.skeletalBoundary ℤ (d + 3) (K.classOfDisk ς)) = 0 := by
  have hφ := exists_pairValue hY y₀ (P := K.filteredPair (d + 3)) h
    (K.exists_joined_filteredPair (d + 2)) (K.nonempty_deformation_filteredPair (d + 2))
  refine ⟨hφ.choose, hφ.choose_spec.1, fun ς ↦ ?_⟩
  rw [K.skeletalBoundary_classOfDisk (d + 2) ς]
  exact hφ.choose_spec.2 (TopPair.Hom.snd ς)

/-- **The homomorphism `Hₙ₊₁(Xₙ₊₁, Xₙ) → πₙ(Y)` of a map `h : Xₙ → Y`**, `n = d + 2`. -/
def pairHom (h : C((K.filteredPair (d + 3)).snd, Y)) :
    K.skeletalModule ℤ (d + 3) →ₗ[ℤ] Additive (π_ (d + 2) Y y₀) :=
  (exists_pairHom K hY y₀ h).choose

/-- The value on the class of a map of pairs from `(Dⁿ⁺¹, Sⁿ)`. -/
theorem pairHom_classOfDisk (h : C((K.filteredPair (d + 3)).snd, Y))
    (ς : diskBoundaryPair.{0} (d + 3) ⟶ K.filteredPair (d + 3)) :
    pairHom K hY y₀ h (K.classOfDisk ς) = rimValue hY y₀ h ς :=
  (exists_pairHom K hY y₀ h).choose_spec.1 ς

/-- The composite with the cellular differential vanishes. -/
theorem pairHom_skeletalBoundary (h : C((K.filteredPair (d + 3)).snd, Y))
    (ς : diskBoundaryPair.{0} (d + 3 + 1) ⟶ K.filteredPair (d + 3 + 1)) :
    pairHom K hY y₀ h (K.skeletalBoundary ℤ (d + 3) (K.classOfDisk ς)) = 0 :=
  (exists_pairHom K hY y₀ h).choose_spec.2 ς

end PairHom

variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (N : Subgroup G)
  [N.Normal] [DiscreteTopology (G ⧸ N)] [PathConnectedSpace N]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  {K : RelGCWComplex.{0, 0} G C D} {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] {d : ℕ}
  (hY : TopologicalSpace.IsNSimple (d + 2) Y) (y₀ : Y)

include N in
/-- Homomorphisms on `Hₙ(Xₙ, Xₙ₋₁)` which transform the classes of disks like a cochain are
equivariant for the component group. -/
theorem intertwining_of_disks {n : ℕ} (φ : K.skeletalModule ℤ n →ₗ[ℤ] Additive (π_ (d + 2) Y y₀))
    (h : ∀ (g : G) (ς : diskBoundaryPair.{0} n ⟶ K.filteredPair n),
      φ (K.classOfDisk (ς ≫ K.shiftPair n g)) =
        (homotopyRep G hY y₀).ρ g (φ (K.classOfDisk ς))) (q : G ⧸ N) :
    φ ∘ₗ ((K.componentChains ℤ N).X n).ρ q = (homotopyCoefficients N hY y₀).ρ q ∘ₗ φ := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  refine K.hom_ext_disks N fun ς ↦ ?_
  exact (congrArg φ (K.shift_classOfDisk ς g)).trans (h g ς)

omit [IsTopologicalGroup G] [PathConnectedSpace Y] [ContinuousSMul G Y] in
/-- The value of a `G`-map on a translated sphere is the translate of the value. -/
theorem snd_shift_apply {n : ℕ} (a : SkeletonGMap K (Y := Y) n) (g : G)
    (ς : diskBoundaryPair.{0} (n + 1) ⟶ K.filteredPair (n + 1)) (x : TopCat.diskBoundary (n + 1)) :
    a.toFun (TopPair.Hom.snd (ς ≫ K.shiftPair (n + 1) g) x) =
      g • a.toFun (TopPair.Hom.snd ς x) := by
  refine (congrArg a.toFun ?_).trans (a.map_smul g (TopPair.Hom.snd ς x))
  exact ConcreteCategory.congr_hom ((K.shiftPair_snd n g).trans (K.shiftPair_fst n g))
    (TopPair.Hom.snd ς x)

/-- **II(3.11).** The obstruction cochain `Hₙ₊₁(Xₙ₊₁, Xₙ) → πₙ(Y)`, `n = d + 2`, of a `G`-map
`a : Xₙ → Y`, over the component group. -/
def cochain (a : SkeletonGMap K (Y := Y) (d + 2)) :
    (K.componentChains ℤ N).X (d + 3) ⟶ homotopyCoefficients N hY y₀ :=
  Rep.ofHom {
    toLinearMap := pairHom K hY y₀ a.toFun
    isIntertwining' := intertwining_of_disks N hY y₀ _ fun g ς ↦ by
      refine (pairHom_classOfDisk K hY y₀ a.toFun _).trans (Eq.trans ?_ (congrArg
        ((homotopyRep G hY y₀).ρ g) (pairHom_classOfDisk K hY y₀ a.toFun ς)).symm)
      refine Eq.trans ?_ (rimValue_translation hY y₀ (P := K.filteredPair (d + 3)) a.toFun ς g)
      exact rimValue_congr hY y₀ fun x ↦ snd_shift_apply a g ς x }

/-- The value of the obstruction cochain on the class of a map of pairs `ς` is the class of `a ∘ ς`
on `Sⁿ`. -/
theorem cochain_classOfDisk (a : SkeletonGMap K (Y := Y) (d + 2))
    (ς : diskBoundaryPair.{0} (d + 3) ⟶ K.filteredPair (d + 3)) :
    (cochain N hY y₀ a).hom.toLinearMap (K.classOfDisk ς) =
      rimValue hY y₀ (P := K.filteredPair (d + 3)) a.toFun ς :=
  pairHom_classOfDisk K hY y₀ a.toFun ς

/-- Cochains are equal if they agree on the classes of all disks. -/
theorem cochain_ext_disks {n : ℕ} {M : Rep.{0} ℤ (G ⧸ N)} {f g : (K.componentChains ℤ N).X n ⟶ M}
    (h : ∀ ς, f.hom.toLinearMap (K.classOfDisk ς) = g.hom.toLinearMap (K.classOfDisk ς)) :
    f = g :=
  HomologyObstruction.hom_ext_linear (K.hom_ext_disks N h)

/-- **II(3.12).** The obstruction cochain is a cocycle. -/
theorem d_cochain (a : SkeletonGMap K (Y := Y) (d + 2)) :
    (K.componentChains ℤ N).d (d + 4) (d + 3) ≫ cochain N hY y₀ a = 0 := by
  rw [componentChains_d_eq]
  exact cochain_ext_disks N fun ς ↦ pairHom_skeletalBoundary K hY y₀ a.toFun ς

/-- Naturality for cellular maps. -/
theorem cochain_precomp {X' : Type} [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
    {C' D' : Set X'} {K' : RelGCWComplex.{0, 0} G C' D'} (a : SkeletonGMap K (Y := Y) (d + 2))
    (f : CellularGMap K' K) :
    cochain N hY y₀ (a.precomp f) = f.componentMapApp ℤ N (d + 3) ≫ cochain N hY y₀ a := by
  refine cochain_ext_disks N fun ς ↦ (cochain_classOfDisk N hY y₀ _ ς).trans ?_
  have h : TopPair.singularHomologyMap (f.onFiltration (d + 3)) (ModuleCat.of ℤ ℤ) (d + 3)
      (K'.classOfDisk ς) = K.classOfDisk (ς ≫ f.onFiltration (d + 3)) := by
    unfold classOfDisk
    rw [TopPair.singularHomologyMap_comp, ModuleCat.comp_apply]
  refine Eq.trans ?_ (congrArg (cochain N hY y₀ a).hom.toLinearMap h).symm
  refine Eq.trans ?_ (cochain_classOfDisk N hY y₀ a (ς ≫ f.onFiltration (d + 3))).symm
  exact rimValue_congr hY y₀ fun _ ↦ rfl

/-- Naturality in the target: `c(f ∘ a) = f_* c(a)`. -/
theorem cochain_postcomp {Y' : Type} [TopologicalSpace Y'] [PathConnectedSpace Y']
    [MulAction G Y'] [ContinuousSMul G Y'] (hY' : TopologicalSpace.IsNSimple (d + 2) Y')
    (y₁ : Y') (f : C(Y, Y')) (hf : ∀ (g : G) y, f (g • y) = g • f y)
    (a : SkeletonGMap K (Y := Y) (d + 2)) :
    cochain N hY' y₁ (postcomp K a f hf) =
      cochain N hY y₀ a ≫ homotopyCoefficientsMap N hY y₀ hY' y₁ f hf := by
  refine cochain_ext_disks N fun ς ↦ (cochain_classOfDisk N hY' y₁ _ ς).trans ?_
  refine Eq.trans ?_ (congrArg (valueMap y₀ hY' y₁ f) (cochain_classOfDisk N hY y₀ a ς)).symm
  exact rimValue_postcomp hY y₀ hY' y₁ f _ ς

/-- **II(3.11).** The obstruction cochain of a map which extends to `Xₙ₊₁` vanishes. -/
theorem cochain_eq_zero {a : SkeletonGMap K (Y := Y) (d + 2)} (ha : a.Extendable) :
    cochain N hY y₀ a = 0 := by
  obtain ⟨b, hb⟩ := ha
  refine cochain_ext_disks N fun ς ↦ (cochain_classOfDisk N hY y₀ a ς).trans ?_
  refine (rimValue_eq_zero_iff hY y₀ _ ς).2 ?_
  refine (TopCat.Hom.nullhomotopic_iff_exists_diskBoundaryInclusion_comp_eq
    (TopPair.Hom.snd ς ≫ a.toHom)).2 ⟨TopPair.Hom.fst ς ≫ b.toHom, ?_⟩
  ext x
  exact (congrArg b.toFun (ConcreteCategory.congr_hom (TopPair.Hom.w ς) x).symm).trans (hb _)

/-- **II(3.11).** A `G`-map on `Xₙ` with vanishing obstruction cochain extends over `Xₙ₊₁`, if the
`(n + 1)`-cells are free. -/
theorem extendable (hs : ∀ j, K.isotropy (d + 3) j = ⊥) {a : SkeletonGMap K (Y := Y) (d + 2)}
    (ha : cochain N hY y₀ a = 0) : a.Extendable := by
  refine a.extendable_of_nullhomotopic hs fun j ↦ ?_
  have h := cochain_classOfDisk N hY y₀ a (K.translatedDisk (d + 3) j 1)
  rw [ha] at h
  exact (rimValue_eq_zero_iff hY y₀ _ _).1 h.symm

end HomotopyObstruction

end TopComb
