module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import TopComb.EquivariantHomotopy.HomotopyRepPicard.LinearSphereComplex
public import TopComb.EquivariantHopf.RealSpheres.UnitSphereDegree
public import TopComb.EquivariantHopf.RepresentationSpheres.PowerMaps
public import TopComb.Index.BrouwerMappings
public import TopComb.Index.EquivHopf.OrbitIndex
public import TopComb.Index.FixedSetOrientation.UnitSpheres
public import TopComb.Index.OrbitDegree.Concordance

/-!
# Unit spheres of sums of characters

Let a group `G` act on `ℂⁿ` by characters `χᵢ`. The vectors which are fixed by a subgroup `H` have
the coordinates `i` with `χᵢ(h) = 1` for all `h` in `H`. This file computes the degrees of
equivariant maps between the unit spheres of such representations on the fixed sets.

* `TopComb.OrbitDegree.weightCharacter`: the characters given by homomorphisms to `ℤ/N`;
* `TopComb.OrbitDegree.diagonalFixed`: the coordinates of the fixed vectors;
* `TopComb.OrbitDegree.FixedRow.natAbs_deg_eq`: the absolute values of the degrees;
* `TopComb.OrbitDegree.FixedRow.normalizerConcordant_diagonal`: all orientations of the fixed sets
  are concordant with the action;
* `TopComb.OrbitDegree.FixedRow.natAbs_deg_repSphere`,
  `TopComb.OrbitDegree.FixedRow.normalizerConcordant_repSphere`,
  `TopComb.OrbitDegree.mem_stabilizer_repSphere`: the statements for the unit sphere as a `G`-space.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction

namespace TopComb.OrbitDegree

/-! ### Degrees on fixed sets of unit spheres -/

section Degree

variable {G : Type*} [Group G] {W V E : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {σ : G →* (W ≃ₗᵢ[ℝ] W)} {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {H : Subgroup G}

omit [FiniteDimensional ℝ W] in
/-- **The degree on a fixed set of a unit sphere.** If an equivariant map between unit spheres is
given on the `H`-fixed points by the radial map `F` of a space `E`, in linear isometric coordinates
of the fixed vectors, its degree is that of `F` up to the sign, for all orientations. -/
theorem FixedRow.natAbs_deg_eq [MulAction G (sphere (0 : W) 1)]
    (hσ : ∀ (g : G) (x : sphere (0 : W) 1), ((g • x : sphere (0 : W) 1) : W) = σ g x)
    (r : FixedRow ρ (sphere (0 : W) 1) H) {f : C(sphere (0 : W) 1, sphere (0 : V) 1)}
    (hf : IsEquiv ρ f) (F : RadialMap E E) (a : E ≃ₗᵢ[ℝ] fixedVec σ H) (b : E ≃ₗᵢ[ℝ] fixedVec ρ H)
    (h : ∀ (x : E) (y : sphere (0 : W) 1), (y : W) = a x → (f y : V) = b (F x)) :
    (r.deg f hf).natAbs = F.degree.natAbs := by
  have hE : finrank ℝ E = r.m + 1 + 1 := b.toLinearEquiv.finrank_eq.trans r.fact.out
  have : Fact (finrank ℝ E = r.m + 1 + 1) := ⟨hE⟩
  obtain ⟨oE⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := E) hE
  let o := EquivHopf.sphereBoundaryOrientation (m := r.m) oE
  have := r.connectedSpace
  have : ConnectedSpace (sphere (0 : E) 1) := BoundaryDegree.connectedSpace_sphere (m := r.m)
  have : ConnectedSpace (sphere (0 : fixedVec ρ H) 1) :=
    BoundaryDegree.connectedSpace_sphere (m := r.m)
  let a' : sphere (0 : E) 1 ≃ₜ sphere (0 : fixedVec σ H) 1 := a.toHomeomorph.subtype fun x => by
    rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm]
    exact (a.norm_map x).symm ▸ Iff.rfl
  let e : sphere (0 : E) 1 ≃ₜ fixedSubMulAction H (sphere (0 : W) 1) :=
    a'.trans (fixedSphereEquiv hσ H).symm
  have : CompactSpace (fixedSubMulAction H (sphere (0 : W) 1)) := e.compactSpace
  have h₁ := o.degree_comp r.o r.oS finrank_euclideanSpace_fin r.finrank_eq
    finrank_euclideanSpace_fin (g := fixedMap H f hf) (f := (e : C(_, _)))
    (ContinuousMap.continuous _).isProperMap (ContinuousMap.continuous _).isProperMap
  have h₂ : (o.degree r.o finrank_euclideanSpace_fin (e : C(_, _))).natAbs = 1 := by
    rcases EquivHopf.degree_homeomorph o r.o finrank_euclideanSpace_fin r.finrank_eq e with h | h
    · exact congrArg Int.natAbs h
    · exact congrArg Int.natAbs h
  have h₃ : (fixedMap H f hf).comp (e : C(_, _)) = (RadialMap.ofIsometry b).sphereMap.comp
      F.sphereMap :=
    ContinuousMap.ext fun x => Subtype.ext (Subtype.ext (h x _ rfl))
  have h₄ := natAbs_degree_eq o r.oS ((RadialMap.ofIsometry b).sphereMap.comp F.sphereMap)
  rw [h₃] at h₁
  have h₅ : (r.deg f hf).natAbs = (o.degree r.oS finrank_euclideanSpace_fin
      ((RadialMap.ofIsometry b).sphereMap.comp F.sphereMap)).natAbs := by
    rw [h₁, Int.natAbs_mul, h₂, mul_one]
    rfl
  rw [h₅, h₄, natAbs_unitSphereDegree b.symm, isometryDegree]
  congr 2
  refine RadialMap.ext fun x => ?_
  rcases eq_zero_or_exists_eq_smul_coe_sphere x with rfl | ⟨c, hc, u, rfl⟩
  · rw [RadialMap.map_zero, RadialMap.map_zero]
  · rw [RadialMap.map_smul _ hc.le, RadialMap.map_smul _ hc.le]
    refine congrArg _ ((congrArg b.symm (RadialMap.ofSphereMap_coe _ u)).trans ?_)
    exact b.symm_apply_apply _

end Degree

/-! ### Characters -/

section Weight

variable {A : Type*} [AddGroup A] {N : ℕ} [NeZero N]

/-- The character `a ↦ exp(2πi w(a) / N)` for a homomorphism `w` to `ℤ/N`. -/
def weightCharacter (w : A →+ ZMod N) : Multiplicative A →* Circle :=
  (ZMod.toCircle (N := N)).toMonoidHom.comp (AddMonoidHom.toMultiplicative w)

theorem weightCharacter_apply (w : A →+ ZMod N) (g : Multiplicative A) :
    weightCharacter w g = ZMod.toCircle (w g.toAdd) := rfl

theorem weightCharacter_eq_one_iff (w : A →+ ZMod N) (g : Multiplicative A) :
    weightCharacter w g = 1 ↔ w g.toAdd = 0 := by
  rw [weightCharacter_apply, ← ZMod.injective_toCircle.eq_iff, AddChar.map_zero_eq_one]

end Weight

/-! ### Sums of characters -/

section Diagonal

variable {G : Type*} [Group G] {ι : Type} [Fintype ι] {χ ψ : ι → G →* Circle} {H : Subgroup G}

theorem mem_fixedVec_diagonalRep {x : EuclideanSpace ℂ ι} :
    x ∈ fixedVec (diagonalRep χ) H ↔ ∀ i, x i ≠ 0 → ∀ g ∈ H, χ i g = 1 :=
  ⟨fun h i hi g hg => (diagonalRep_eq_self_iff g x).mp (h g hg) i hi, fun h g hg =>
    (diagonalRep_eq_self_iff g x).mpr fun i hi => h i hi g hg⟩

/-- **The coordinates of the fixed vectors.** The vectors fixed by `H` are those which have only the
coordinates `i` with `χᵢ(h) = 1` for all `h` in `H`. -/
def diagonalFixed (p : ι → Prop) [DecidablePred p] (h : ∀ i, p i ↔ ∀ g ∈ H, χ i g = 1) :
    EuclideanSpace ℂ {i // p i} ≃ₗᵢ[ℝ] fixedVec (diagonalRep χ) H where
  toFun x := ⟨WithLp.toLp 2 fun i => if hi : p i then x ⟨i, hi⟩ else 0,
    mem_fixedVec_diagonalRep.mpr fun i hi => (h i).mp (by
      by_contra h₁
      exact hi (dite_eq_right h₁))⟩
  invFun y := WithLp.toLp 2 fun i => (y : EuclideanSpace ℂ ι) i
  map_add' x y := by
    ext i
    change (if hi : p i then x ⟨i, hi⟩ + y ⟨i, hi⟩ else 0) =
      (if hi : p i then x ⟨i, hi⟩ else 0) + if hi : p i then y ⟨i, hi⟩ else 0
    split_ifs
    · rfl
    · exact (add_zero 0).symm
  map_smul' c x := by
    ext i
    change (if hi : p i then c • x ⟨i, hi⟩ else 0) = c • if hi : p i then x ⟨i, hi⟩ else 0
    split_ifs
    · rfl
    · exact (smul_zero c).symm
  left_inv x := by
    ext i
    exact dite_eq_left i.2
  right_inv y := by
    ext i
    change (if p i then (y : EuclideanSpace ℂ ι) i else 0) = (y : EuclideanSpace ℂ ι) i
    split_ifs with hi
    · rfl
    · by_contra h₁
      exact hi ((h i).mpr (mem_fixedVec_diagonalRep.mp y.2 i (Ne.symm h₁)))
  norm_map' x := by
    change ‖(WithLp.toLp 2 fun i => if hi : p i then x ⟨i, hi⟩ else 0 : EuclideanSpace ℂ ι)‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    let q (i : ι) : ℝ := ‖if hi : p i then x ⟨i, hi⟩ else 0‖ ^ 2
    have h₁ : ∑ i, q i = ∑ i ∈ Finset.univ.filter p, q i :=
      (Finset.sum_filter_of_ne fun i _ hi => by
        by_contra h₂
        exact hi (by simp [q, h₂])).symm
    have h₂ : ∑ i ∈ Finset.univ.filter p, q i = ∑ i : {i // p i}, q i :=
      Finset.sum_subtype _ (fun i => by simp) q
    refine congrArg _ ((h₁.trans h₂).trans (Finset.sum_congr rfl fun i _ => ?_))
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (dite_eq_left i.2)

theorem diagonalFixed_apply (p : ι → Prop) [DecidablePred p]
    (h : ∀ i, p i ↔ ∀ g ∈ H, χ i g = 1) (x : EuclideanSpace ℂ {i // p i}) (i : ι) :
    (diagonalFixed p h x : EuclideanSpace ℂ ι) i = if hi : p i then x ⟨i, hi⟩ else 0 := rfl

/-- The dimension of the space of the fixed vectors. -/
theorem finrank_fixedVec_diagonalRep (p : ι → Prop) [DecidablePred p]
    (h : ∀ i, p i ↔ ∀ g ∈ H, χ i g = 1) :
    finrank ℝ (fixedVec (diagonalRep χ) H) = 2 * Fintype.card {i // p i} := by
  rw [← (diagonalFixed p h).toLinearEquiv.finrank_eq,
    ← finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ {i // p i}), Complex.finrank_real_complex,
    finrank_euclideanSpace]

/-! ### Concordance -/

/-- The rotations of the coordinates by the angles `t aᵢ`. -/
def rotations (a : ι → ℝ) (t : ℝ) : EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℂ ι :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i => rotation (Circle.exp (t * a i))

theorem rotations_apply (a : ι → ℝ) (t : ℝ) (x : EuclideanSpace ℂ ι) (i : ι) :
    rotations a t x i = Circle.exp (t * a i) * x i := rfl

theorem continuous_rotations (a : ι → ℝ) :
    Continuous fun p : ℝ × EuclideanSpace ℂ ι => rotations a p.1 p.2 :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    change Continuous fun p : ℝ × EuclideanSpace ℂ ι => (Circle.exp (p.1 * a i) : ℂ) * p.2 i
    fun_prop)

theorem rotations_mem_fixedVec (a : ι → ℝ) (t : ℝ) {x : EuclideanSpace ℂ ι}
    (hx : x ∈ fixedVec (diagonalRep χ) H) : rotations a t x ∈ fixedVec (diagonalRep χ) H :=
  mem_fixedVec_diagonalRep.mpr fun i hi => mem_fixedVec_diagonalRep.mp hx i fun h => hi (by
    rw [rotations_apply, h, mul_zero])

theorem rotations_zero (a : ι → ℝ) (x : EuclideanSpace ℂ ι) : rotations a 0 x = x := by
  ext i
  rw [rotations_apply, zero_mul, Circle.exp_zero, Circle.coe_one, one_mul]

theorem rotations_one (n : G) (x : EuclideanSpace ℂ ι) :
    rotations (fun i => (χ i n : ℂ).arg) 1 x = diagonalRep χ n x := by
  ext i
  rw [rotations_apply, one_mul, Circle.exp_arg]
  rfl

/-- The rotations of the coordinates on the unit sphere of the fixed vectors. -/
def fixedRotations (χ : ι → G →* Circle) (H : Subgroup G) (a : ι → ℝ) :
    C(unitInterval × sphere (0 : fixedVec (diagonalRep χ) H) 1,
      sphere (0 : fixedVec (diagonalRep χ) H) 1) where
  toFun p := ⟨⟨rotations a p.1 (p.2 : fixedVec (diagonalRep χ) H),
    rotations_mem_fixedVec a p.1 (p.2 : fixedVec (diagonalRep χ) H).2⟩, by
      rw [mem_sphere_zero_iff_norm]
      exact ((rotations a p.1).norm_map (p.2 : fixedVec (diagonalRep χ) H)).trans
        (mem_sphere_zero_iff_norm.mp p.2.2)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (continuous_rotations a).comp (f := fun p : unitInterval ×
      sphere (0 : fixedVec (diagonalRep χ) H) 1 =>
        ((p.1 : ℝ), ((p.2 : fixedVec (diagonalRep χ) H) : EuclideanSpace ℂ ι))) (by fun_prop)

/-- The elements of the normalizer act on the unit sphere of the fixed vectors by maps which are
homotopic to the identity. -/
theorem sphereTranslate_homotopic {n : G} (hn : ∀ x, x ∈ H ↔ n * x * n⁻¹ ∈ H) :
    (ContinuousMap.id (sphere (0 : fixedVec (diagonalRep χ) H) 1)).Homotopic
      (FixedRow.sphereTranslate (diagonalRep χ) hn : C(_, _)) := by
  refine ⟨⟨fixedRotations χ H fun i => (χ i n : ℂ).arg, fun x => ?_, fun x => ?_⟩⟩
  · refine Subtype.ext (Subtype.ext ?_)
    exact rotations_zero _ ((x : fixedVec (diagonalRep χ) H) : EuclideanSpace ℂ ι)
  · refine Subtype.ext (Subtype.ext ?_)
    exact rotations_one n ((x : fixedVec (diagonalRep χ) H) : EuclideanSpace ℂ ι)

/-- **Concordance of the orientations.** The elements of `G` act on the fixed sets in the unit
spheres of sums of characters by maps which are homotopic to the identity. So all orientations of
these sets are concordant with the action. -/
theorem FixedRow.normalizerConcordant_diagonal [MulAction G (sphere (0 : EuclideanSpace ℂ ι) 1)]
    (hσ : ∀ (g : G) (x : sphere (0 : EuclideanSpace ℂ ι) 1),
      ((g • x : sphere (0 : EuclideanSpace ℂ ι) 1) : EuclideanSpace ℂ ι) = diagonalRep χ g x)
    [ContinuousConstSMul G (sphere (0 : EuclideanSpace ℂ ι) 1)]
    (r : FixedRow (diagonalRep ψ) (sphere (0 : EuclideanSpace ℂ ι) 1) H) :
    r.NormalizerConcordant := by
  refine r.normalizerConcordant_of_degree_eq fun n hn => ?_
  have := r.connectedSpace
  have : ConnectedSpace (sphere (0 : fixedVec (diagonalRep ψ) H) 1) :=
    BoundaryDegree.connectedSpace_sphere (m := r.m)
  let e := fixedSphereEquiv hσ H
  have h₁ : (ContinuousMap.id (fixedSubMulAction H (sphere (0 : EuclideanSpace ℂ ι) 1))).Homotopic
      (fixTranslate (sphere (0 : EuclideanSpace ℂ ι) 1) hn : C(_, _)) := by
    let e' : C(fixedSubMulAction H (sphere (0 : EuclideanSpace ℂ ι) 1),
      sphere (0 : fixedVec (diagonalRep χ) H) 1) := e
    let e'' : C(sphere (0 : fixedVec (diagonalRep χ) H) 1,
      fixedSubMulAction H (sphere (0 : EuclideanSpace ℂ ι) 1)) := e.symm
    have h₂ := (ContinuousMap.Homotopic.refl e'').comp
      ((sphereTranslate_homotopic (χ := χ) hn).comp (.refl e'))
    have h₃ : e''.comp ((ContinuousMap.id _).comp e') = ContinuousMap.id _ :=
      ContinuousMap.ext fun x => e.symm_apply_apply x
    have h₄ : e''.comp ((FixedRow.sphereTranslate (diagonalRep χ) hn : C(_, _)).comp e') =
        (fixTranslate (sphere (0 : EuclideanSpace ℂ ι) 1) hn : C(_, _)) :=
      ContinuousMap.ext fun x => Subtype.ext (Subtype.ext (hσ n _).symm)
    rwa [h₃, h₄] at h₂
  rw [← BrouwerMappings.degree_eq_of_homotopic r.o r.o r.finrank_eq r.finrank_eq h₁,
    ← BrouwerMappings.degree_eq_of_homotopic r.oS r.oS finrank_euclideanSpace_fin
      finrank_euclideanSpace_fin (sphereTranslate_homotopic hn), r.o.degree_id, r.oS.degree_id]

end Diagonal

/-! ### The unit sphere as a `G`-space -/

section RepSphere

open HomotopyRep

variable {G : Type} [Group G] {W V E : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {σ : G →* (W ≃ₗᵢ[ℝ] W)} {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {H : Subgroup G}

/-- The action on the unit sphere of an orthogonal representation is locally linear. -/
theorem isLocallyLinear_repSphere [Finite G] (σ : G →* (W ≃ₗᵢ[ℝ] W)) :
    IsLocallyLinear G (RepSphere σ) :=
  isLocallyLinear_sphereAction σ

/-- The data for the degrees on the fixed sets, for `dim W^H = dim V^H ≥ 2`. -/
theorem nonempty_fixedRow_repSphere (σ : G →* (W ≃ₗᵢ[ℝ] W)) (ρ : G →* (V ≃ₗᵢ[ℝ] V))
    (H : Subgroup G) {m : ℕ} (hW : finrank ℝ (fixedVec σ H) = m + 1 + 1)
    (hV : finrank ℝ (fixedVec ρ H) = m + 1 + 1) : Nonempty (FixedRow ρ (RepSphere σ) H) :=
  nonempty_fixedRow_sphere σ ρ H hW hV

/-- The dimension of the fixed sets. -/
theorem coveringDim_fixed_repSphere (σ : G →* (W ≃ₗᵢ[ℝ] W)) (H : Subgroup G) {m : ℕ}
    (h : finrank ℝ (fixedVec σ H) = m + 1) :
    coveringDim (fixedSubMulAction H (RepSphere σ)) = m :=
  letI := sphereAction σ
  coveringDim_fixedSphere (ρ := σ) (fun _ _ => rfl) h

/-- The fixed sets of positive dimension are connected. -/
theorem isPreconnected_fixed_repSphere (σ : G →* (W ≃ₗᵢ[ℝ] W)) (H : Subgroup G) {m : ℕ}
    (h : finrank ℝ (fixedVec σ H) = m + 1 + 1) :
    IsPreconnected (fixedSubMulAction H (RepSphere σ) : Set (RepSphere σ)) := by
  obtain ⟨r⟩ := nonempty_fixedRow_repSphere σ σ H h h
  have := r.connectedSpace
  exact isPreconnected_iff_preconnectedSpace.mpr inferInstance

omit [FiniteDimensional ℝ W] in
/-- The degree on a fixed set in coordinates, see `TopComb.OrbitDegree.FixedRow.natAbs_deg_eq`. -/
theorem FixedRow.natAbs_deg_repSphere (r : FixedRow ρ (RepSphere σ) H)
    {f : C(RepSphere σ, sphere (0 : V) 1)} (hf : IsEquiv ρ f) (F : RadialMap E E)
    (a : E ≃ₗᵢ[ℝ] fixedVec σ H) (b : E ≃ₗᵢ[ℝ] fixedVec ρ H)
    (h : ∀ (x : E) (y : RepSphere σ), y.1 = a x → (f y : V) = b (F x)) :
    (r.deg f hf).natAbs = F.degree.natAbs :=
  letI := sphereAction σ
  FixedRow.natAbs_deg_eq (σ := σ) (fun _ _ => rfl) r hf F a b h

variable {ι : Type} [Fintype ι] {χ ψ : ι → G →* Circle}

/-- All orientations of the fixed sets are concordant with the action, for sums of characters. -/
theorem FixedRow.normalizerConcordant_repSphere
    (r : FixedRow (diagonalRep ψ) (RepSphere (diagonalRep χ)) H) : r.NormalizerConcordant :=
  letI := sphereAction (diagonalRep χ)
  haveI : ContinuousConstSMul G (sphere (0 : EuclideanSpace ℂ ι) 1) :=
    inferInstanceAs (ContinuousConstSMul G (RepSphere (diagonalRep χ)))
  FixedRow.normalizerConcordant_diagonal (χ := χ) (ψ := ψ) (fun _ _ => rfl) r

/-- The isotropy groups for sums of characters. -/
theorem mem_stabilizer_repSphere {x : RepSphere (diagonalRep χ)} {g : G} :
    g ∈ stabilizer G x ↔ ∀ i, x.1 i ≠ 0 → χ i g = 1 :=
  mem_stabilizer_iff.trans (Subtype.ext_iff.trans (diagonalRep_eq_self_iff g x.1))

/-- A point of the unit sphere has a nonzero coordinate. -/
theorem exists_apply_ne_zero (x : RepSphere (diagonalRep χ)) : ∃ i, x.1 i ≠ 0 := by
  by_contra! h
  have h₁ := mem_sphere_zero_iff_norm.mp x.2
  rw [show x.1 = 0 from PiLp.ext h, norm_zero] at h₁
  exact zero_ne_one h₁

end RepSphere

end TopComb.OrbitDegree
