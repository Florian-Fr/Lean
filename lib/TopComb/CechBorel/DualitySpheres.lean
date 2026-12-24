module

public import Mathlib.Analysis.Convex.GaugeRescale
public import TopComb.Cech.UnitSpheres
public import TopComb.CechBorel.DualityCellular
public import TopComb.CechBorel.DualityInvolution

/-!
# The Čech cohomology of products of unit spheres

* `TopComb.Cech.bijective_crossMap_sphere`: the cross product
  `Ȟ^*(Sⁿ; R) ⊗ Ȟ^*(X, A; R) → Ȟ^*(Sⁿ × (X, A); R)` is bijective for the unit sphere
  `Sⁿ ⊆ ℝⁿ⁺¹`, `X` paracompact Hausdorff, `A` closed and `Ȟ^*(X, A; R)` flat over the commutative
  ring `R`. The sphere is homeomorphic to the boundary of a cube, a finite union of convex sets.
* `TopComb.Cech.isCohomologySphereProduct_spheres`: for a prime `p` and all `n, m ≥ 0` the product
  `Sⁿ × Sᵐ` of unit spheres satisfies `TopComb.Cech.IsCohomologySphereProduct (ZMod p) _ n m`. This
  is the property that expresses `X ∼₂ Sⁿ × Sᵐ` in Bredon, *Introduction to Compact Transformation
  Groups*, Theorem VII.8.1 (p. 410).
-/

@[expose] public section

noncomputable section

open CategoryTheory Set DirectSum TensorProduct Topology Metric Module

universe u v w

namespace TopComb.Cech

section Cube

/-- **The unit sphere is a finite union of convex sets** up to a homeomorphism: there is a
continuous injective map `Sⁿ → ℝⁿ⁺¹` onto the boundary of the cube `[-1, 1]ⁿ⁺¹`. -/
theorem exists_sphere_cube (n : ℕ) :
    ∃ φ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → Fin n → ℝ, Continuous φ ∧
      Function.Injective φ ∧ range φ = sphere (0 : Fin n → ℝ) 1 := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  let s : Set (EuclideanSpace ℝ (Fin n)) := e ⁻¹' closedBall 0 1
  have hs : IsCompact s := e.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall 0 1)
  have hf : frontier s = e ⁻¹' sphere 0 1 :=
    (e.toHomeomorph.preimage_frontier (closedBall 0 1)).symm.trans
      (congrArg _ (frontier_closedBall 0 one_ne_zero))
  have hne : (interior s).Nonempty := ⟨0, by
    refine mem_interior_iff_mem_nhds.2 (e.continuous.continuousAt.preimage_mem_nhds ?_)
    rw [map_zero]
    exact closedBall_mem_nhds 0 one_pos⟩
  obtain ⟨h, -, -, hh⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    ((convex_closedBall (0 : Fin n → ℝ) 1).linear_preimage e.toLinearEquiv.toLinearMap) hne
    hs.isBounded
  refine ⟨fun x => e (h.symm x), e.continuous.comp (h.symm.continuous.comp continuous_subtype_val),
    e.injective.comp (h.symm.injective.comp Subtype.val_injective), ?_⟩
  have hh' : h '' frontier s = sphere 0 1 := hh
  ext y
  constructor
  · rintro ⟨⟨x, hx⟩, rfl⟩
    rw [← hh', hf] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    simpa using hz
  · intro hy
    have hz : e.symm y ∈ frontier s := by
      rw [hf, mem_preimage, e.apply_symm_apply]
      exact hy
    refine ⟨⟨h (e.symm y), hh' ▸ mem_image_of_mem h hz⟩, ?_⟩
    simp

variable {R : Type v} [CommRing R] {X : Type} [TopologicalSpace X] [ParacompactSpace X] [T2Space X]
  {A : Set X}

variable (R) in
/-- **The Künneth formula for a product with a unit sphere.** -/
theorem bijective_crossMap_sphere (n : ℕ) (hA : IsClosed A)
    [Module.Flat R (⨁ j, RelCohomology R X A j)] :
    Function.Bijective (crossMap R (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) A) := by
  obtain ⟨φ, hφ, hi, hr⟩ := exists_sphere_cube n
  refine (isLerayHirsch_empty_iff _ _).1 (isLerayHirsch_empty_of_convex_cover _ hA hφ hi
    ((cubeFaces n).map fun D => closedBall 0 1 ∩ D) (fun D hD => ?_) (fun D hD => ?_) ?_
    bijective_fibreRestrict_sndMap)
  · obtain ⟨D, hD', rfl⟩ := List.mem_map.1 hD
    have h := isClosed_convex_of_mem_cubeFaces hD'
    exact ⟨isClosed_closedBall.inter h.1, (convex_closedBall _ _).inter h.2⟩
  · obtain ⟨D, hD', rfl⟩ := List.mem_map.1 hD
    rw [hr]
    exact fun x hx => (mem_sphere_iff_cubeFaces hx.1).2 ⟨D, hD', hx.2⟩
  · rw [hr]
    intro x hx
    have hx' := sphere_subset_closedBall hx
    obtain ⟨D, hD, hxD⟩ := (mem_sphere_iff_cubeFaces hx').1 hx
    exact mem_iUnion₂.2 ⟨_, List.mem_map.2 ⟨D, hD, rfl⟩, hx', hxD⟩

end Cube

section Basis

variable {k : Type} [Field k] {Z : Type u} [TopologicalSpace Z]

variable (k Z) in
/-- The Čech cohomology ring of `Z` is, as a graded ring, that of `Sⁿ`: there is a class `s` of
degree `n` such that `1, s` is a basis, with `s² = 0` for `n > 0` and `s² = s` for `n = 0`. -/
def HasSphereBasis (n : ℕ) : Prop :=
  ∃ s : CohomologyGroup k Z n,
    (Function.Bijective fun c : Fin 2 → k =>
      ∑ j, c j • (![1, DirectSum.of (CohomologyGroup k Z) n s] : Fin 2 → CohomologyRing k Z) j) ∧
    DirectSum.of (CohomologyGroup k Z) n s * DirectSum.of (CohomologyGroup k Z) n s =
      if n = 0 then DirectSum.of (CohomologyGroup k Z) n s else 0

/-- Mod `p` cohomology spheres of positive dimension have such a basis. -/
theorem IsModCohomologySphere.hasSphereBasis {p : ℕ} [Fact p.Prime] [Nonempty Z] {n : ℕ}
    (hn : n ≠ 0) (h : IsModCohomologySphere p Z n) : HasSphereBasis (ZMod p) Z n := by
  have hfin : ∀ i, FiniteDimensional (ZMod p) (CohomologyGroup (ZMod p) Z i) := fun i =>
    finiteDimensional_of_rankENat_lt_top ((h i).trans_lt (ENat.natCast_lt_top _))
  have hr : ∀ i, finrank (ZMod p) (CohomologyGroup (ZMod p) Z i) =
      (if i = 0 then 1 else 0) + if i = n then 1 else 0 := fun i => by
    have h' := h i
    rw [rankENat_eq_finrank (M := CohomologyGroup (ZMod p) Z i)] at h'
    exact_mod_cast h'
  have hz : ∀ i, i ≠ 0 → i ≠ n → Subsingleton (CohomologyGroup (ZMod p) Z i) := fun i h₁ h₂ =>
    finrank_zero_iff (R := ZMod p).1 (by rw [hr, ite_eq_right h₁, ite_eq_right h₂])
  have h1 : finrank (ZMod p) (CohomologyGroup (ZMod p) Z n) = 1 := by
    rw [hr, ite_eq_right hn, ite_eq_left rfl]
  obtain ⟨s, hs, -⟩ := finrank_eq_one_iff'.1 h1
  refine ⟨s, bijective_of_homogeneous (k := ZMod p) (N := n) (fun i hi => hz i (by omega)
    (by omega)) ?_ fun c hc => ?_, ?_⟩
  · rw [Finset.sum_congr rfl fun i _ => hr i, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq']
    simp
  · rw [Fin.sum_univ_two] at hc
    have h₀ : c 0 • one PUnit.{1} Z (ZMod p) = 0 := by
      have e := congrArg (fun x : CohomologyRing (ZMod p) Z => x 0) hc
      have e₁ : (DirectSum.of (CohomologyGroup (ZMod p) Z) n s) 0 = 0 :=
        DirectSum.of_eq_of_ne _ _ _ (Ne.symm hn)
      have e₂ : c 0 • one PUnit.{1} Z (ZMod p) +
          c 1 • (DirectSum.of (CohomologyGroup (ZMod p) Z) n s) 0 = 0 := e
      rwa [e₁, smul_zero, add_zero] at e₂
    have h₁ : c 1 • s = 0 := by
      have e := congrArg (fun x : CohomologyRing (ZMod p) Z => x n) hc
      have e₁ : (1 : CohomologyRing (ZMod p) Z) n = 0 := DirectSum.of_eq_of_ne _ _ _ hn
      have e₂ : c 0 • (1 : CohomologyRing (ZMod p) Z) n +
          c 1 • (DirectSum.of (CohomologyGroup (ZMod p) Z) n s) n = 0 := e
      rwa [e₁, smul_zero, zero_add, DirectSum.of_eq_same] at e₂
    funext j
    fin_cases j
    · exact (smul_eq_zero.1 h₀).resolve_right one_ne_zero_of_nonempty
    · exact (smul_eq_zero.1 h₁).resolve_right hs
  · have := hz (n + n) (by omega) (by omega)
    rw [ite_eq_right hn, of_mul_of_eq rfl, Subsingleton.elim (ringCup _ s s) 0, map_zero]

/-- A space with two points, both open, has such a basis in degree `0`: the class of a point. -/
theorem hasSphereBasis_zero [T2Space Z] [ParacompactSpace Z] {C : Set Z} (hC : IsClopen C)
    [Nonempty C] [Subsingleton C] [Nonempty ↥Cᶜ] [Subsingleton ↥Cᶜ] : HasSphereBasis k Z 0 := by
  have hA : IsClosed (∅ : Set Z) := isClosed_empty
  have hpt : ∀ (D : Set Z) [Nonempty D] [Subsingleton D],
      finrank k (PairGroup k D (Subtype.val ⁻¹' ∅) 0) = 1 ∧
        ∀ i > 0, Subsingleton (PairGroup k D (Subtype.val ⁻¹' ∅) i) := fun D _ _ => by
    have : ConnectedSpace D := { toPreconnectedSpace := inferInstance, toNonempty := inferInstance }
    have : Unique D := uniqueOfSubsingleton (Classical.arbitrary D)
    refine ⟨finrank_zero_eq_one_of_connectedSpace (Y := D), fun i hi => ?_⟩
    have := subsingleton_cohomologyGroup_point.{u} k (Nat.pos_iff_ne_zero.1 hi)
    exact (groupEquiv (Homeomorph.homeomorphOfUnique D PUnit.{u + 1}) i).symm.toEquiv.subsingleton
  let s : PairGroup k Z ∅ 0 := extendZero hA hC 0 (one PUnit.{1} C k)
  have hs : relRestrict C 0 s = one PUnit.{1} C k := restrict_extendZero hA hC _
  have hs' : relRestrict Cᶜ 0 s = 0 := restrict_compl_extendZero hA hC _
  have h1 : ∀ D : Set Z, relRestrict D 0 (one PUnit.{1} Z k) = one PUnit.{1} D k := fun D =>
    groupMap_one continuous_subtype_val
  have hfin : ∀ i, FiniteDimensional k (CohomologyGroup k Z i) ∧ (0 < i →
      Subsingleton (CohomologyGroup k Z i)) := fun i => by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have := Module.finite_of_finrank_pos (R := k) ((hpt C).1 ▸ one_pos)
      have := Module.finite_of_finrank_pos (R := k) ((hpt Cᶜ).1 ▸ one_pos)
      exact ⟨Module.Finite.equiv (clopenEquiv hA hC 0).symm, fun h => absurd h (lt_irrefl 0)⟩
    · have := (hpt C).2 i hi
      have := (hpt Cᶜ).2 i hi
      have : Subsingleton (CohomologyGroup k Z i) :=
        (clopenEquiv (k := k) hA hC i).toEquiv.subsingleton
      exact ⟨inferInstance, fun _ => this⟩
  have := fun i => (hfin i).1
  refine ⟨s, bijective_of_homogeneous (k := k) (N := 0) (fun i hi => (hfin i).2 hi) ?_
    fun c hc => ?_, ?_⟩
  · have := Module.finite_of_finrank_pos (R := k) ((hpt C).1 ▸ one_pos)
    have := Module.finite_of_finrank_pos (R := k) ((hpt Cᶜ).1 ▸ one_pos)
    rw [Finset.sum_range_one, Fintype.card_fin]
    refine (clopenEquiv (k := k) hA hC 0).finrank_eq.trans ?_
    rw [finrank_prod, (hpt C).1, (hpt Cᶜ).1]
  · rw [Fin.sum_univ_two] at hc
    have e₂ : c 0 • one PUnit.{1} Z k + c 1 • s = 0 := by
      refine DirectSum.of_injective (β := CohomologyGroup k Z) 0 ?_
      refine (map_add (DirectSum.lof k ℕ (CohomologyGroup k Z) 0) _ _).trans ?_
      rw [map_smul, map_smul, map_zero]
      exact hc
    have h₀ : c 0 = 0 := by
      have e := congrArg (relRestrict (A := ∅) Cᶜ 0) e₂
      rw [map_add, map_smul, map_smul, hs', smul_zero, add_zero, map_zero, h1] at e
      exact (smul_eq_zero.1 e).resolve_right one_ne_zero_of_nonempty
    have h₁ : c 1 = 0 := by
      have e := congrArg (relRestrict (A := ∅) C 0) e₂
      rw [h₀, zero_smul, zero_add, map_smul, hs, map_zero] at e
      exact (smul_eq_zero.1 e).resolve_right one_ne_zero_of_nonempty
    funext j
    fin_cases j
    exacts [h₀, h₁]
  · rw [ite_eq_left rfl, of_mul_of_eq (zero_add 0)]
    refine congrArg _ ((pairCup_extendZero hA hC (zero_add 0) s _).trans ?_)
    refine congrArg (extendZero hA hC 0) ?_
    exact (congrArg (fun z => pairCup (zero_add 0) z _) hs).trans (one_pairCup _ _)

/-- **The cohomology of the unit sphere** `Sⁿ ⊆ ℝⁿ⁺¹`, `n ≥ 0`. -/
theorem hasSphereBasis_sphere (p : ℕ) [Fact p.Prime] (n : ℕ) :
    HasSphereBasis (ZMod p) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have hv : v ∈ sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := by simp [v]
    have hv' : -v ∈ sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := by simp [v]
    have hne : -v ≠ v := fun h => by
      have h' : -v 0 = v 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 1) => w 0) h
      have h1 : v 0 = 1 := by simp [v]
      rw [h1] at h'
      norm_num at h'
    have hall : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, x = ⟨v, hv⟩ ∨ x = ⟨-v, hv'⟩ := by
      rintro ⟨x, hx⟩
      have hx' : |x 0| = 1 := by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq] at hx
        simpa [Real.sqrt_sq_eq_abs] using hx
      rcases eq_or_eq_neg_of_abs_eq hx' with h | h
      · refine Or.inl (Subtype.ext (PiLp.ext fun i => ?_))
        rw [Subsingleton.elim i 0]
        simpa [v] using h
      · refine Or.inr (Subtype.ext (PiLp.ext fun i => ?_))
        rw [Subsingleton.elim i 0]
        simpa [v] using h
    have hc : ({⟨v, hv⟩}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)) = {⟨-v, hv'⟩} := by
      ext x
      refine ⟨fun hx => (hall x).resolve_left hx, ?_⟩
      rintro rfl h
      exact hne (congrArg Subtype.val h)
    have hC : IsClopen ({⟨v, hv⟩} : Set (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)) :=
      ⟨isClosed_singleton, isClosed_compl_iff.1 (hc ▸ isClosed_singleton)⟩
    have : Nonempty ↥({⟨v, hv⟩}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)) := by
      rw [hc]
      infer_instance
    have : Subsingleton ↥({⟨v, hv⟩}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)) := by
      rw [hc]
      infer_instance
    exact hasSphereBasis_zero hC
  · have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    exact (isModCohomologySphere_sphere p finrank_euclideanSpace_fin hn.ne').hasSphereBasis hn.ne'

end Basis

section Products

variable {k : Type} [Field k] {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]

/-- **The cross product of absolute classes** is `y ⊗ z ↦ pr₁^*y · pr₂^*z`. -/
theorem crossMap_tmul (y : CohomologyRing k Y) (z : CohomologyRing k Z) :
    crossMap k Y (∅ : Set Z) (y ⊗ₜ z) =
      cohomologyRingMap (continuous_fst : Continuous (Prod.fst : Y × Z → Y)) y *
        cohomologyRingMap (continuous_snd : Continuous (Prod.snd : Y × Z → Z)) z := by
  have key : crossMap k Y (∅ : Set Z) = TensorProduct.lift ((LinearMap.mul k _).compl₁₂
      (cohomologyRingMap (continuous_fst : Continuous (Prod.fst : Y × Z → Y))).toLinearMap
      (cohomologyRingMap (continuous_snd : Continuous (Prod.snd : Y × Z → Z))).toLinearMap) := by
    refine tensor_total_ext fun i j x h => ?_
    refine (absLhMap_lof _ _ i j x h).trans ?_
    refine Eq.trans ?_ (congrArg₂ (· * ·) (cohomologyRingMap_of continuous_fst i x)
      (cohomologyRingMap_of continuous_snd j h)).symm
    exact (of_mul_of_eq rfl _ _).symm
  rw [key]
  rfl

/-- A family whose linear combinations represent every vector uniquely is a basis. -/
theorem exists_basis_eq {V : Type*} [AddCommGroup V] [Module k V] {ι : Type*} [Fintype ι]
    {x : ι → V} (h : Function.Bijective fun c : ι → k => ∑ j, c j • x j) :
    ∃ b : Basis ι k V, ⇑b = x := by
  classical
  refine ⟨Basis.ofEquivFun (LinearEquiv.ofBijective (Fintype.linearCombination k x) h).symm,
    funext fun i => ?_⟩
  rw [Basis.coe_ofEquivFun]
  exact (Fintype.linearCombination_apply_single k x i 1).trans (one_smul k _)

/-- **Products of two spaces with the cohomology rings of spheres**: if `1, s` is a basis for `Y`,
`1, t` one for `Z` and the cross product is bijective, then `1, pr₁^*s, pr₂^*t, pr₁^*s · pr₂^*t`
is a basis for `Y × Z`. -/
theorem HasSphereBasis.prod {n m : ℕ} (hY : HasSphereBasis k Y n) (hZ : HasSphereBasis k Z m)
    (h : Function.Bijective (crossMap k Y (∅ : Set Z))) :
    IsCohomologySphereProduct k (Y × Z) n m := by
  obtain ⟨s, hs, hs'⟩ := hY
  obtain ⟨t, ht, ht'⟩ := hZ
  let f := cohomologyRingMap (R := k) (continuous_fst : Continuous (Prod.fst : Y × Z → Y))
  let g := cohomologyRingMap (R := k) (continuous_snd : Continuous (Prod.snd : Y × Z → Z))
  have hf : DirectSum.of (CohomologyGroup k (Y × Z)) n (groupMap (R := k) continuous_fst n s) =
    f (DirectSum.of _ n s) := (cohomologyRingMap_of continuous_fst n s).symm
  have hg : DirectSum.of (CohomologyGroup k (Y × Z)) m (groupMap (R := k) continuous_snd m t) =
    g (DirectSum.of _ m t) := (cohomologyRingMap_of continuous_snd m t).symm
  refine ⟨groupMap (R := k) continuous_fst n s, groupMap (R := k) continuous_snd m t, ?_, ?_, ?_⟩
  · obtain ⟨b₁, e₁⟩ := exists_basis_eq hs
    obtain ⟨b₂, e₂⟩ := exists_basis_eq ht
    let Φ : CohomologyRing k Y ⊗[k] CohomologyRing k Z ≃ₗ[k] CohomologyRing k (Y × Z) :=
      LinearEquiv.ofBijective (crossMap k Y (∅ : Set Z)) h
    let b := ((b₁.tensorProduct b₂).map Φ).reindex
      ((Equiv.prodComm _ _).trans (finProdFinEquiv (m := 2) (n := 2)))
    have hb : ∀ j, b j = f (b₁ (finProdFinEquiv (m := 2) (n := 2).symm j).2) *
        g (b₂ (finProdFinEquiv (m := 2) (n := 2).symm j).1) := fun j => by
      rw [Basis.reindex_apply, Basis.map_apply, Basis.tensorProduct_apply']
      exact crossMap_tmul _ _
    convert b.equivFun.symm.bijective using 1
    funext c
    rw [Basis.equivFun_symm_apply]
    refine Finset.sum_congr rfl fun j _ => congrArg (c j • ·) ?_
    rw [hb, e₁, e₂, hf, hg]
    fin_cases j
    · exact ((congrArg₂ (· * ·) (map_one f) (map_one g)).trans (one_mul 1)).symm
    · exact ((congrArg (f _ * ·) (map_one g)).trans (mul_one _)).symm
    · exact ((congrArg (· * g _) (map_one f)).trans (one_mul _)).symm
    · rfl
  · rw [hf, ← map_mul, hs']
    split_ifs
    exacts [rfl, map_zero f]
  · rw [hg, ← map_mul, ht']
    split_ifs
    exacts [rfl, map_zero g]

/-- **The product `Sⁿ × Sᵐ` of two unit spheres** satisfies the property
`TopComb.Cech.IsCohomologySphereProduct (ZMod p) _ n m` by which `X ∼_p Sⁿ × Sᵐ` (Bredon,
*Introduction to Compact Transformation Groups*, Theorem VII.8.1, p. 410) is expressed, for every
prime `p` and all `n, m ≥ 0`. -/
theorem isCohomologySphereProduct_spheres (p : ℕ) [Fact p.Prime] (n m : ℕ) :
    IsCohomologySphereProduct (ZMod p) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) n m :=
  (hasSphereBasis_sphere p n).prod (hasSphereBasis_sphere p m)
    (bijective_crossMap_sphere (ZMod p) (n + 1) isClosed_empty)

end Products

end TopComb.Cech
