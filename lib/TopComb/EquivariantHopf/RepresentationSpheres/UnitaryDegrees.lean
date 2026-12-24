module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import TopComb.EquivariantHopf.RepresentationSpheres.PowerMaps
public import TopComb.EquivariantHomotopy.HomotopyRepPicard.BurnsideDegrees

/-!
# Degrees of maps between unit spheres of unitary representations of a finite group

Let `V` and `W` be unitary representations of a finite group `G`.

* `TopComb.UnitaryRep.exists_isometry_of_basis`: coordinates of a subspace which is spanned by a
  part of an orthonormal basis;
* `TopComb.UnitaryRep.powerMap`, `TopComb.UnitaryRep.fixedDegree_powerMap`: if `V = ⊕ χᵢ` and
  `W = ⊕ χᵢ ^ mᵢ`, the power maps give a `G`-map `S(V) → S(W)` with
  `d(f^H) = ∏ mᵢ`, the product over all `i` with `H ⊆ ker χᵢ`;
* `TopComb.UnitaryRep.exists_mark_eq_fixedDegree`: the degrees `d(f^H)` of a `G`-map `S(V) → S(V)`
  are the marks of an element of the Burnside ring;
* `TopComb.UnitaryRep.exists_zpow_eq_of_ker_eq`: two characters with the same kernel are powers of
  each other, with exponents prime to the order of `G`.
-/

@[expose] public section

noncomputable section

open Set Metric Module MulAction
open scoped InnerProductSpace

namespace TopComb.UnitaryRep

open HomotopyRep ConeCohomology HomotopySphere

/-! ### Coordinates -/

section Coordinates

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Fintype ι]

/-- Let `U` be a subspace which contains the vectors `bᵢ` of an orthonormal basis for `i ∈ p` and is
orthogonal to the other ones. The coordinates give an isometry of `U` with a space `ℂᵏ`. -/
theorem exists_isometry_of_basis (b : OrthonormalBasis ι ℂ V) (p : ι → Prop) [DecidablePred p]
    (U : Submodule ℂ V) (h : ∀ i, p i → b i ∈ U) (h' : ∀ i, ¬p i → ∀ v ∈ U, ⟪b i, v⟫_ℂ = 0) :
    ∃ a : U ≃ₗᵢ[ℂ] EuclideanSpace ℂ {i // p i}, ∀ (v : U) i, a v i = b.repr v i := by
  have h0 (v : U) (i : ι) (hi : ¬p i) : b.repr v i = 0 := by
    rw [b.repr_apply_apply, h' i hi v v.2]
  let L : U →ₗ[ℂ] EuclideanSpace ℂ {i // p i} :=
    { toFun := fun v ↦ WithLp.toLp 2 fun i ↦ b.repr v i
      map_add' := fun v w ↦ PiLp.ext fun i ↦ by simp
      map_smul' := fun c v ↦ PiLp.ext fun i ↦ by simp }
  have hL (v : U) : ‖L v‖ = ‖v‖ := by
    have h2 : ∑ i : {i // ¬p i}, ‖b.repr v i‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [h0 v i i.2, norm_zero, sq, mul_zero]
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      ← Submodule.norm_coe, ← b.repr.norm_map, EuclideanSpace.norm_sq_eq,
      ← Fintype.sum_subtype_add_sum_subtype p, h2, add_zero]
    rfl
  let L' : U →ₗᵢ[ℂ] EuclideanSpace ℂ {i // p i} := ⟨L, hL⟩
  refine ⟨.ofSurjective L' fun y ↦ ?_, fun _ _ ↦ rfl⟩
  refine ⟨⟨∑ i, y i • b i, U.sum_mem fun i _ ↦ U.smul_mem _ (h i i.2)⟩, PiLp.ext fun j ↦ ?_⟩
  classical
  change b.repr (∑ i : {i // p i}, y i • b i) j = y j
  rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have : (j : ι) ≠ i := fun h ↦ hij (Subtype.ext h.symm)
    simp [this]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

variable {G : Type*} [Group G] {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {b : OrthonormalBasis ι ℂ V}
  {χ : ι → G →* Circle}

/-- An orthonormal basis of eigenvectors computes the action in coordinates. -/
theorem repr_map_eq (hb : ∀ g i, ρ g (b i) = (χ i g : ℂ) • b i) (g : G) (v : V) (i : ι) :
    b.repr (ρ g v) i = χ i g * b.repr v i := by
  have h : (ρ g).symm (b i) = (starRingEnd ℂ (χ i g)) • b i := by
    rw [LinearIsometryEquiv.symm_apply_eq, map_smul, hb, smul_smul, ← Circle.coe_inv_eq_conj,
      ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_smul]
  rw [b.repr_apply_apply, b.repr_apply_apply, ← (ρ g).symm.inner_map_map,
    LinearIsometryEquiv.symm_apply_apply, h, inner_smul_left, Complex.conj_conj]

/-- The coordinates of the fixed space `V^H`: the indices `i` with `H ⊆ ker χᵢ`. -/
theorem exists_isometry_fixed (hb : ∀ g i, ρ g (b i) = (χ i g : ℂ) • b i) (H : Subgroup G)
    [DecidablePred fun i ↦ H ≤ (χ i).ker] :
    ∃ a : fixed ρ H ≃ₗᵢ[ℂ] EuclideanSpace ℂ {i // H ≤ (χ i).ker},
      ∀ (v : fixed ρ H) i, a v i = b.repr v i := by
  refine exists_isometry_of_basis b _ _ (fun i hi g hg ↦ ?_) fun i hi v hv ↦ ?_
  · rw [hb, show χ i g = 1 from hi hg, Circle.coe_one, one_smul]
  · obtain ⟨g, hg, hi⟩ := IsConcreteLE.not_le_iff_exists.1 hi
    have h1 := repr_map_eq hb g v i
    rw [hv g hg] at h1
    rw [← b.repr_apply_apply]
    by_contra h0
    exact hi (Circle.coe_eq_one.1 (mul_right_cancel₀ h0 (h1.symm.trans (one_mul _).symm)))

end Coordinates

/-! ### Power maps -/

section PowerMap

variable {V W : Type*} {ι : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [Fintype ι]
  {G : Type*} [Group G] {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {σ : G →* (W ≃ₗᵢ[ℂ] W)}
  {b : OrthonormalBasis ι ℂ V} {c : OrthonormalBasis ι ℂ W} {χ ψ : ι → G →* Circle} {m : ι → ℤ}

/-- The radial map given by power maps with exponents `mᵢ` for two orthonormal bases. -/
def powerRadial (b : OrthonormalBasis ι ℂ V) (c : OrthonormalBasis ι ℂ W) (m : ι → ℤ) :
    RadialMap V W :=
  ((RadialMap.ofIsometry (realIsometry c.repr).symm).comp (RadialMap.pows m)).comp
    (RadialMap.ofIsometry (realIsometry b.repr))

/-- The coordinates of the image under the power map. -/
theorem repr_powerRadial (v : V) (i : ι) :
    c.repr (powerRadial b c m v) i = RadialMap.pow (m i) (b.repr v i) :=
  congrArg (fun y : EuclideanSpace ℂ ι ↦ y i) (c.repr.apply_symm_apply _)

/-- **The power map** `S(⊕ χᵢ) → S(⊕ χᵢ ^ mᵢ)`. -/
def powerMap (hb : ∀ g i, ρ g (b i) = (χ i g : ℂ) • b i)
    (hc : ∀ g i, σ g (c i) = (ψ i g : ℂ) • c i) (h : ∀ i g, ψ i g = χ i g ^ m i) :
    EquivariantMap G (Sphere ρ) (Sphere σ) :=
  ofRadial (powerRadial b c m) fun g v ↦ c.repr.injective (PiLp.ext fun i ↦ by
    rw [repr_powerRadial, repr_map_eq hb, repr_map_eq hc, repr_powerRadial, RadialMap.pow_mul, h,
      Circle.coe_zpow])

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

/-- The power map has the degrees `d(f^H) = ∏ mᵢ`, the product over all `i` with `H ⊆ ker χᵢ`. -/
theorem fixedDegree_powerMap (hb : ∀ g i, ρ g (b i) = (χ i g : ℂ) • b i)
    (hc : ∀ g i, σ g (c i) = (ψ i g : ℂ) • c i) (h : ∀ i g, ψ i g = χ i g ^ m i)
    (hk : ∀ i, (χ i).ker = (ψ i).ker) (H : Subgroup G) [DecidablePred fun i ↦ H ≤ (χ i).ker] :
    fixedDegree (powerMap hb hc h) H = ∏ i with H ≤ (χ i).ker, m i := by
  obtain ⟨a, ha⟩ := exists_isometry_fixed hb H
  obtain ⟨a', ha'⟩ := exists_isometry_of_basis c (fun i ↦ H ≤ (χ i).ker) (fixed σ H)
    (fun i hi g hg ↦ by
      rw [hc, show ψ i g = 1 from (hk i).le (hi hg), Circle.coe_one, one_smul])
    fun i hi v hv ↦ by
      obtain ⟨g, hg, hi⟩ := IsConcreteLE.not_le_iff_exists.1 (hk i ▸ hi)
      have h1 := repr_map_eq hc g v i
      rw [hv g hg] at h1
      rw [← c.repr_apply_apply]
      by_contra h0
      exact hi (Circle.coe_eq_one.1 (mul_right_cancel₀ h0 (h1.symm.trans (one_mul _).symm)))
  rw [fixedDegree_eq, ← RadialMap.complexDegree_congr a a' _
    (RadialMap.pows fun i : {i // H ≤ (χ i).ker} ↦ m i), RadialMap.complexDegree_eq_degree,
    RadialMap.degree_pows, ← Finset.prod_subtype_eq_prod_filter, Finset.subtype_univ]
  intro v
  refine PiLp.ext fun i ↦ ?_
  rw [RadialMap.pows_apply, ha, ha', coe_fixedRadial, powerMap, radial_ofRadial, repr_powerRadial]

end PowerMap

/-! ### Homotopy invariance -/

section Homotopy

variable {G : Type*} [Group G] {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {σ : G →* (W ≃ₗᵢ[ℂ] W)}

/-- The equivariant map of unit spheres given by a `G`-map. -/
def ofGMap (f : GMap G (Sphere ρ) (Sphere σ)) : EquivariantMap G (Sphere ρ) (Sphere σ) :=
  ⟨f.1, f.2⟩

/-- `G`-homotopic maps have the same degrees. -/
theorem fixedDegree_eq_of_isGHomotopic {f f' : GMap G (Sphere ρ) (Sphere σ)}
    (h : IsGHomotopic G f.1 f'.1) (H : Subgroup G) :
    fixedDegree (ofGMap f) H = fixedDegree (ofGMap f') H := by
  refine complexSphereDegree_eq_of_homotopic ?_
  have key (f : GMap G (Sphere ρ) (Sphere σ)) : fixedSphereMap (ofGMap f) H =
      (ContinuousMap.comp ⟨_, (fixedSphereHomeomorph σ H).symm.continuous⟩
        ((fixedSetMap f.1 f.2 H).comp ⟨_, (fixedSphereHomeomorph ρ H).continuous⟩)) := by
    refine ContinuousMap.ext fun x ↦ (fixedSphereHomeomorph σ H).injective ?_
    exact (fixedSphereHomeomorph_fixedSphereMap (ofGMap f) H x).trans
      ((fixedSphereHomeomorph σ H).apply_symm_apply _).symm
  rw [key f, key f']
  exact .comp (.refl _) (.comp (h.fixed H) (.refl _))

/-- If the unit spheres `S(V)` and `S(W)` are `G`-homotopy equivalent, then `dim V^H = dim W^H` for
all subgroups `H`. -/
theorem finrank_fixed_eq_of_gHomotopyEquivalent
    (h : GHomotopyEquivalent G (Sphere ρ) (Sphere σ)) (H : Subgroup G) :
    finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H) := by
  let _ : InnerProductSpace ℝ (fixed ρ H) := InnerProductSpace.complexToReal
  let _ : InnerProductSpace ℝ (fixed σ H) := InnerProductSpace.complexToReal
  obtain ⟨e⟩ := h.fixed H
  have h1 := (RadialMap.hasIndex_sphere (E := fixed ρ H) rfl).congr
    (RadialMap.hasIndex_sphere (E := fixed σ H) rfl)
    (((fixedSphereHomeomorph ρ H).toHomotopyEquiv.trans e).trans
      (fixedSphereHomeomorph σ H).symm.toHomotopyEquiv)
  rw [finrank_real_of_complex, finrank_real_of_complex] at h1
  omega

end Homotopy

/-! ### Degrees of self-maps -/

section Marks

variable {G V : Type} [Group G] [Finite G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {ρ : G →* (V ≃ₗᵢ[ℂ] V)}

attribute [local instance] InnerProductSpace.complexToReal

/-- The orthogonal representation given by a unitary representation. -/
def realRep (ρ : G →* (V ≃ₗᵢ[ℂ] V)) : G →* (V ≃ₗᵢ[ℝ] V) where
  toFun g := realIsometry (ρ g)
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

/-- The degrees `d(f^H)` of a `G`-map `f : S(V) → S(V)` are the marks of an element of the Burnside
ring of `G`. -/
theorem exists_mark_eq_fixedDegree (f : EquivariantMap G (Sphere ρ) (Sphere ρ)) :
    ∃ a : BurnsideRing G, ∀ H, BurnsideRing.mark H a = fixedDegree f H := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  let f' : GMap G (RepSphere (realRep ρ)) (RepSphere (realRep ρ)) := ⟨f.toContinuousMap, f.map_smul⟩
  obtain ⟨a, ha⟩ := exists_mark_eq_selfDegree (ordinary_repSphere (realRep ρ)).toGeometric f'
  refine ⟨a, fun H ↦ (ha H).trans ?_⟩
  have hd : RepSphere.dim (realRep ρ) H = finrank ℝ (fixed ρ H) := rfl
  have h1 : finrank ℝ (fixed ρ H) ≠ 1 := by
    rw [finrank_real_of_complex]
    omega
  rw [fixedDegree_eq, RadialMap.complexDegree_eq_degree, ← RadialMap.coneDegree_sphereMap h1,
    selfDegree, hd]
  let e : fixedPoints H (RepSphere (realRep ρ)) ≃ₜ sphere (0 : fixed ρ H) 1 :=
    (fixedSphereHomeomorph ρ H).symm
  refine ConeCohomology.degree_conj _ e.toHomotopyEquiv _ _ ?_
  have h2 : e.toHomotopyEquiv.toFun.comp (fixedPointsMap f'.1 f'.2 H) =
      (fixedRadial f H).sphereMap.comp e.toHomotopyEquiv.toFun := by
    refine ContinuousMap.ext fun x ↦ (fixedSphereHomeomorph ρ H).injective ?_
    refine ((fixedSphereHomeomorph ρ H).apply_symm_apply _).trans ?_
    refine .trans ?_ (fixedSphereHomeomorph_fixedSphereMap f H _).symm
    exact congrArg _ ((fixedSphereHomeomorph ρ H).apply_symm_apply x).symm
  rw [h2]

end Marks

/-! ### Characters with the same kernel -/

/-- Two characters of a finite group with the same kernel are powers of each other, with exponents
prime to the order of the group. -/
theorem exists_zpow_eq_of_ker_eq {G : Type*} [Group G] [Finite G] {χ ψ : G →* Circle}
    (h : χ.ker = ψ.ker) :
    ∃ m : ℤ, IsCoprime m (Nat.card G) ∧ ∀ g, ψ g = χ g ^ m := by
  have : Finite χ.range := Finite.of_surjective _ χ.rangeRestrict_surjective
  have hc : IsCyclic χ.range := isCyclic_of_injective_ringHom
    (Circle.coeHom.comp χ.range.subtype) (Circle.coe_injective.comp Subtype.val_injective)
  obtain ⟨⟨_, g₀, rfl⟩, hg⟩ := hc.exists_generator
  have ho : orderOf (ψ g₀) = orderOf (χ g₀) := orderOf_eq_orderOf_iff.2 fun n ↦ by
    rw [← map_pow, ← map_pow, ← MonoidHom.mem_ker, ← MonoidHom.mem_ker, h]
  have hq : orderOf (χ g₀) ∣ Nat.card G := (orderOf_map_dvd χ g₀).trans (orderOf_dvd_natCard g₀)
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  have hq0 : 0 < orderOf (χ g₀) := Nat.pos_of_dvd_of_pos hq Nat.card_pos
  have hχ := (IsPrimitiveRoot.orderOf (χ g₀)).map_of_injective (f := Circle.coeHom)
    Circle.coe_injective
  have hψ := (IsPrimitiveRoot.orderOf (ψ g₀)).map_of_injective (f := Circle.coeHom)
    Circle.coe_injective
  rw [ho] at hψ
  have : NeZero (orderOf (χ g₀)) := ⟨hq0.ne'⟩
  obtain ⟨i, -, hi, hiψ⟩ := (hχ.isPrimitiveRoot_iff).1 hψ
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hq (ZMod.unitOfCoprime i hi)
  refine ⟨(u : ZMod (Nat.card G)).val, Nat.isCoprime_iff_coprime.2 (ZMod.val_coe_unit_coprime u),
    fun g ↦ ?_⟩
  have h1 : ψ g₀ = χ g₀ ^ (u : ZMod (Nat.card G)).val := by
    have h2 : ψ g₀ = χ g₀ ^ i := Circle.ext (by rw [Circle.coe_pow]; exact hiψ.symm)
    rw [h2, pow_eq_pow_iff_modEq, ← ZMod.natCast_eq_natCast_iff]
    have h3 := congrArg (fun v : (ZMod (orderOf (χ g₀)))ˣ ↦ (v : ZMod (orderOf (χ g₀)))) hu
    rw [ZMod.natCast_val]
    exact h3.symm
  obtain ⟨z, hz⟩ := hg ⟨χ g, g, rfl⟩
  have hz' : χ g₀ ^ z = χ g := congrArg Subtype.val hz
  have h4 : g * (g₀ ^ z)⁻¹ ∈ ψ.ker := h ▸ by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hz', mul_inv_cancel]
  rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, mul_inv_eq_one] at h4
  rw [h4, h1, ← hz', zpow_natCast, ← zpow_natCast, ← zpow_natCast, zpow_comm]

end TopComb.UnitaryRep
