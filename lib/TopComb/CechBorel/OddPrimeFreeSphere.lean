module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import TopComb.CechBorel.DualitySpheres
public import TopComb.CechBorel.OddPrimeClasses
public import TopComb.CechBorel.OddPrimeNaturality

/-!
# Free actions on spheres of odd dimension and products with them

* `CechBorel.exists_freeSphere`: for a group `G` of prime order `p` and `j ≥ 0` there is a compact
  space `T` with a free action of `G` that is homeomorphic to the unit sphere of `ℂʲ⁺¹`, a mod `p`
  cohomology sphere of dimension `2 j + 1`, and the cross product
  `Ȟ^*(T; ℤ_p) ⊗ Ȟ^*(X; ℤ_p) → Ȟ^*(T × X; ℤ_p)` is bijective for paracompact Hausdorff spaces `X`.
* `CechBorel.exists_connecting_sphere`: for such a space the image of `w_{2j}` in
  `Ȟ_G^{2j+1}(T; I)` is the image of a class `σ ≠ 0` of `Ȟ^{2j+1}(T; ℤ_p)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech Module Metric
open scoped Pointwise

universe u

namespace TopComb.CechBorel

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]

/-- **A free sphere** of dimension `2 j + 1`: a compact Hausdorff space with a free action of `G`
and the cohomology of a sphere for which the Künneth formula holds. -/
structure IsFreeSphere (p : ℕ) [Fact p.Prime] (G : Type) [Group G] (T : Type u) [TopologicalSpace T]
    [MulAction G T] (j : ℕ) : Prop where
  compactSpace : CompactSpace T
  t2Space : T2Space T
  nonempty : Nonempty T
  continuousConstSMul : ContinuousConstSMul G T
  free : ∀ (x : T) (g : G), g • x = x → g = 1
  sphere : IsModCohomologySphere p T (2 * j + 1)
  bijective_crossMap : ∀ (X : Type u) [TopologicalSpace X] [ParacompactSpace X] [T2Space X],
    Function.Bijective (crossMap (ZMod p) T (∅ : Set X))

/-- **The Künneth formula for unit spheres** of finite-dimensional inner product spaces. -/
theorem bijective_crossMap_unitSphere {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : Type u) [TopologicalSpace X] [ParacompactSpace X] [T2Space X] :
    Function.Bijective (crossMap (ZMod p) (sphere (0 : E) 1) (∅ : Set X)) := by
  let e := (stdOrthonormalBasis ℝ E).repr
  obtain ⟨φ, hφ, hi, hr⟩ := exists_sphere_cube (finrank ℝ E)
  let ε : sphere (0 : E) 1 → sphere (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) 1 := fun x =>
    ⟨e x.1, by rw [mem_sphere_zero_iff_norm, e.norm_map]; exact mem_sphere_zero_iff_norm.1 x.2⟩
  have hε : Continuous ε := (e.continuous.comp continuous_subtype_val).subtype_mk _
  have hεi : Function.Injective ε := fun x y h =>
    Subtype.ext (e.injective (congrArg Subtype.val h))
  have hεs : Function.Surjective ε := fun y => ⟨⟨e.symm y.1, by
    rw [mem_sphere_zero_iff_norm, e.symm.norm_map]; exact mem_sphere_zero_iff_norm.1 y.2⟩,
    Subtype.ext (e.apply_symm_apply _)⟩
  have hr' : Set.range (φ ∘ ε) = sphere (0 : Fin (finrank ℝ E) → ℝ) 1 := by
    rw [hεs.range_comp, hr]
  refine (isLerayHirsch_empty_iff _ _).1 (isLerayHirsch_empty_of_convex_cover _ isClosed_empty
    (hφ.comp hε) (hi.comp hεi) ((cubeFaces _).map fun D => closedBall 0 1 ∩ D)
    (fun D hD => ?_) (fun D hD => ?_) ?_ bijective_fibreRestrict_sndMap)
  · obtain ⟨D, hD', rfl⟩ := List.mem_map.1 hD
    have h := isClosed_convex_of_mem_cubeFaces hD'
    exact ⟨isClosed_closedBall.inter h.1, (convex_closedBall _ _).inter h.2⟩
  · obtain ⟨D, hD', rfl⟩ := List.mem_map.1 hD
    rw [hr']
    exact fun x hx => (mem_sphere_iff_cubeFaces hx.1).2 ⟨D, hD', hx.2⟩
  · rw [hr']
    intro x hx
    have hx' := sphere_subset_closedBall hx
    obtain ⟨D, hD, hxD⟩ := (mem_sphere_iff_cubeFaces hx').1 hx
    exact Set.mem_iUnion₂.2 ⟨_, List.mem_map.2 ⟨D, hD, rfl⟩, hx', hxD⟩

/-- **Free spheres exist** in every odd dimension: a group of prime order acts freely on the unit
sphere of `ℂʲ⁺¹` by multiplication with roots of unity. -/
theorem exists_freeSphere (hG : Nat.card G = p) (j : ℕ) :
    ∃ (T : Type u) (_ : TopologicalSpace T) (_ : MulAction G T), IsFreeSphere p G T j := by
  have := finite_of_card hG
  have : IsCyclic G := isCyclic_of_prime_card hG
  let e : G ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq (p := p) hG (by simp)
  let χ : G →* Circle := (ZMod.toCircle (N := p)).toMonoidHom.comp e.toMonoidHom
  have hχ : Function.Injective χ := ZMod.injective_toCircle.comp e.injective
  let E := EuclideanSpace ℂ (ULift.{u} (Fin (j + 1)))
  let _ : MulAction G (sphere (0 : E) 1) :=
    { smul := fun g x => ⟨χ g • x.1, by
        rw [mem_sphere_zero_iff_norm, Circle.norm_smul]; exact mem_sphere_zero_iff_norm.1 x.2⟩
      one_smul := fun x => Subtype.ext ((congrArg (· • x.1) (map_one χ)).trans (one_smul _ _))
      mul_smul := fun g h x => Subtype.ext ((congrArg (· • x.1) (map_mul χ g h)).trans
        (mul_smul _ _ _)) }
  have hcoe : ∀ (g : G) (x : sphere (0 : E) 1), ((g • x : sphere (0 : E) 1) : E) = χ g • x.1 :=
    fun _ _ => rfl
  let _ : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  have hE : finrank ℝ E = 2 * j + 1 + 1 := by
    rw [finrank_real_of_complex, finrank_euclideanSpace, Fintype.card_ulift, Fintype.card_fin]
    omega
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hE
  refine ⟨sphere (0 : E) 1, inferInstance, inferInstance, ?_⟩
  exact {
    compactSpace := inferInstance
    t2Space := inferInstance
    nonempty := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    continuousConstSMul := ⟨fun g =>
      ((continuous_const_smul (χ g)).comp continuous_subtype_val).subtype_mk _⟩
    free := fun x g h => hχ (by
      have hx : x.1 ≠ 0 := fun h0 => by simpa [h0] using mem_sphere_zero_iff_norm.1 x.2
      have h' : ((χ g : ℂ) - 1) • x.1 = 0 := by
        rw [sub_smul, one_smul, sub_eq_zero]
        exact congrArg Subtype.val h
      rw [map_one]
      exact Circle.ext (sub_eq_zero.1 ((smul_eq_zero.1 h').resolve_right hx)))
    sphere := isModCohomologySphere_sphere p hE (by omega)
    bijective_crossMap := fun X _ _ _ => bijective_crossMap_unitSphere X }

theorem IsModCohomologySphere.finiteDimensional {Y : Type u} [TopologicalSpace Y] {q : ℕ}
    (h : IsModCohomologySphere p Y q) (i : ℕ) :
    FiniteDimensional (ZMod p) (CohomologyGroup (ZMod p) Y i) :=
  finiteDimensional_of_rankENat_lt_top ((h i).trans_lt (ENat.natCast_lt_top _))

theorem IsModCohomologySphere.finrank_eq {Y : Type u} [TopologicalSpace Y] {q : ℕ}
    (h : IsModCohomologySphere p Y q) (i : ℕ) : finrank (ZMod p) (CohomologyGroup (ZMod p) Y i) =
      (if i = 0 then 1 else 0) + if i = q then 1 else 0 := by
  have := IsModCohomologySphere.finiteDimensional h i
  exact_mod_cast (rankENat_eq_finrank (M := CohomologyGroup (ZMod p) Y i)).symm.trans (h i)

variable {T : Type u} [TopologicalSpace T] [MulAction G T] {j : ℕ}

/-- **The class of the sphere**: the image of `w_{2j}` in `Ȟ_G^{2j+1}(T; I)` is `π(σ)` for a class
`σ ≠ 0` of degree `2 j + 1`. -/
theorem exists_connecting_sphere [Finite G] (hT : IsFreeSphere p G T j) [ContinuousConstSMul G T]
    [T2Space T] (hG : Nat.card G = p) (W : ClassifyingGenerators.{u} p G) {g : G}
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) :
    ∃ σ : CohomologyGroup (ZMod p) T (2 * j + 1), σ ≠ 0 ∧
      (diffToKernel (p := p) (G := G) (∅ : Set T) smul_empty_subset hg (2 * j + 1)).hom σ =
        (toKernelConnecting (G := G) p (∅ : Set T) smul_empty_subset (2 * j)).hom
          (wAct W (2 * j) 0 borelOne) := by
  have := hT.compactSpace
  have := hT.nonempty
  have := fun i => IsModCohomologySphere.finiteDimensional hT.sphere i
  have hS : ∀ i, i ≠ 0 → i ≠ 2 * j + 1 → Subsingleton (CohomologyGroup (ZMod p) T i) :=
    fun i h₀ h₁ => (finrank_zero_iff (R := ZMod p)).1
      ((IsModCohomologySphere.finrank_eq hT.sphere i).trans (by
        rw [ite_eq_right h₀, ite_eq_right h₁]))
  obtain ⟨c, hc, e⟩ := exists_tTwo_act_wAct_eq W hG g hg
  have hD : ∀ i, (fromKernelConnecting (p := p) (∅ : Set T) smul_empty_subset hg (i + 1)).hom
      ((toKernelConnecting (G := G) p (∅ : Set T) smul_empty_subset i).hom
        (wAct W i 0 borelOne)) = c • wAct W (i + 2) 0 borelOne := fun i => by
    rw [← tTwo_act p ∅ smul_empty_subset hG g hg i]
    exact e (Nat.zero_le i) borelOne
  -- the images of the classes `w_{2i}`, `i ≤ j`, are not zero
  have hne : ∀ i ≤ j, (toKernelConnecting (G := G) p (∅ : Set T) smul_empty_subset (2 * i)).hom
      (wAct W (2 * i) 0 borelOne) ≠ 0 := fun i => by
    induction i with
    | zero =>
      intro _ h
      obtain ⟨x, hx⟩ := (exact_transfer_toKernel p (∅ : Set T) smul_empty_subset 0 _).1 h
      obtain ⟨d, rfl⟩ := exists_smul_one_eq_of_finrank_eq_one
        ((IsModCohomologySphere.finrank_eq hT.sphere 0).trans (by
          rw [ite_eq_left rfl, ite_eq_right (by omega)])) x
      have h₁ := transfer_toCech p (∅ : Set T) smul_empty_subset hG (borelOne (p := p) (X := T))
      rw [toCech_borelOne] at h₁
      have h₂ : wAct W 0 0 borelOne = (0 : BorelGroup p G T 0) :=
        hx.symm.trans ((map_smul _ d _).trans ((congrArg (d • ·) h₁).trans (smul_zero d)))
      have h₃ := congrArg (toCech (G := G) (∅ : Set T) (Fp.{u} p) 0).hom h₂
      rw [wAct_self, toCech_borelOne, map_zero] at h₃
      exact one_ne_zero_of_nonempty h₃
    | succ i ih =>
      intro hi h
      obtain ⟨x, hx⟩ := (exact_transfer_toKernel p (∅ : Set T) smul_empty_subset (2 * i + 2) _).1 h
      have := hS (2 * i + 2) (by omega) (by omega)
      have := hS (2 * i + 1) (by omega) (by omega)
      rw [Subsingleton.elim x 0, map_zero] at hx
      obtain ⟨y, hy⟩ := (exact_diff_fromKernel p (∅ : Set T) smul_empty_subset hg (2 * i + 1) _).1
        ((hD (2 * i)).trans ((congrArg (c • ·) hx.symm).trans (smul_zero c)))
      refine ih (by omega) (hy.symm.trans ?_)
      rw [Subsingleton.elim y 0, map_zero]
  have hz : (wAct W (2 * j + 2) 0 borelOne : BorelGroup p G T (2 * j + 2)) = 0 :=
    (tTorsion_of_free hG finitistic_of_compactSpace hT.free g hg _).eq_zero_of_large hG g hg
      smul_empty_subset (n := 2 * j + 1) (fun i hi => hS i (by omega) (by omega)) (by omega)
  obtain ⟨σ, hσ⟩ := (exact_diff_fromKernel p (∅ : Set T) smul_empty_subset hg (2 * j + 1) _).1
    ((hD (2 * j)).trans (by rw [hz, smul_zero]))
  exact ⟨σ, fun h0 => hne j le_rfl (hσ.symm.trans (by rw [h0, map_zero])), hσ⟩

end TopComb.CechBorel
