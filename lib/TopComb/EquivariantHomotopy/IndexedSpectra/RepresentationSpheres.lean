module

public import TopComb.EquivariantHomotopy.IndexedSpectra.PointedClasses
public import TopComb.EquivariantHomotopy.StableStem.IndexMap

/-!
# Suspensions with representation spheres and homotopy classes

Let `G` be a group. For a representation `V` let `S^V` be the one-point compactification
(`TopComb.PointedGSpace.repSphere`).

* `TopComb.PointedGSpace.hasCollapse_repSphere`: if `G` has bounded orbits on `V`, then `S^V` has a
  self-map which is homotopic to the identity and constant in a neighbourhood of `∞`. The orbits are
  bounded for finite groups and for continuous actions of compact groups.
* `TopComb.ComplexRep.Iso`: isomorphisms of complex representations.
* `TopComb.PointedGSpace.stabHo`: the map `[S^V ∧ X, B]⁰_G → [S^W ∧ X, S^U ∧ B]⁰_G` of an
  isomorphism `U ⊕ V ≅ W`, which is suspension with `S^U`, preceded by `S^W ∧ X ≅ S^U ∧ S^V ∧ X`. It
  does not depend on the isomorphism (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987,
  (6.1), p. 140), and composites of such maps are again of this form.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval OnePoint TauCeti Module

universe v u u₁ u₂ u₃

namespace TopComb

/-! ### Invariant norms -/

/-- The condition that the orbits of `G` on the normed space `A` are bounded. -/
def HasBoundedOrbits (G : Type v) (A : Type*) [NormedAddCommGroup A] [SMul G A] : Prop :=
  ∀ a : A, BddAbove (range fun g : G ↦ ‖g • a‖)

theorem hasBoundedOrbits_of_finite (G : Type v) [Finite G] (A : Type*) [NormedAddCommGroup A]
    [SMul G A] : HasBoundedOrbits G A := fun _ ↦ (finite_range _).bddAbove

theorem hasBoundedOrbits_of_compactSpace (G : Type v) [TopologicalSpace G] [CompactSpace G]
    (A : Type*) [NormedAddCommGroup A] [SMul G A] [ContinuousSMul G A] : HasBoundedOrbits G A :=
  fun a ↦ (isCompact_range (by fun_prop : Continuous fun g : G ↦ ‖g • a‖)).bddAbove

theorem HasBoundedOrbits.prod {G : Type v} {A B : Type*} [NormedAddCommGroup A] [SMul G A]
    [NormedAddCommGroup B] [SMul G B] (hA : HasBoundedOrbits G A) (hB : HasBoundedOrbits G B) :
    HasBoundedOrbits G (A × B) := by
  rintro ⟨a, b⟩
  obtain ⟨C, hC⟩ := hA a
  obtain ⟨C', hC'⟩ := hB b
  refine ⟨max C C', ?_⟩
  rintro _ ⟨g, rfl⟩
  exact max_le_max (hC ⟨g, rfl⟩) (hC' ⟨g, rfl⟩)

/-- The representation `A` with the norm `a ↦ sup_g ‖g a‖`. -/
def InvariantlyNormed (_ : Type v) (A : Type*) : Type _ := A

namespace InvariantlyNormed

variable {G : Type v} [Group G] {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [DistribMulAction G A]

instance : AddCommGroup (InvariantlyNormed G A) := inferInstanceAs (AddCommGroup A)

instance : Module ℝ (InvariantlyNormed G A) := inferInstanceAs (Module ℝ A)

instance : DistribMulAction G (InvariantlyNormed G A) := inferInstanceAs (DistribMulAction G A)

instance [SMulCommClass G ℝ A] : SMulCommClass G ℝ (InvariantlyNormed G A) :=
  inferInstanceAs (SMulCommClass G ℝ A)

instance [FiniteDimensional ℝ A] : FiniteDimensional ℝ (InvariantlyNormed G A) :=
  inferInstanceAs (FiniteDimensional ℝ A)

/-- The norm `sup_g ‖g a‖`. -/
def supNorm (G : Type v) [Group G] {A : Type*} [NormedAddCommGroup A] [DistribMulAction G A]
    (a : A) : ℝ := ⨆ g : G, ‖g • a‖

theorem supNorm_real_smul [SMulCommClass G ℝ A] (c : ℝ) (a : A) :
    supNorm G (c • a) = ‖c‖ * supNorm G a := by
  rw [supNorm, supNorm, Real.mul_iSup_of_nonneg (norm_nonneg c)]
  exact iSup_congr fun g ↦ by rw [smul_comm g c, norm_smul]

omit [NormedSpace ℝ A] in
theorem supNorm_add_le (h : HasBoundedOrbits G A) (a b : A) :
    supNorm G (a + b) ≤ supNorm G a + supNorm G b :=
  ciSup_le fun g ↦ by
    rw [smul_add]
    exact (norm_add_le _ _).trans (add_le_add (le_ciSup (h a) g) (le_ciSup (h b) g))

omit [NormedSpace ℝ A] in
theorem supNorm_eq_zero_iff (h : HasBoundedOrbits G A) (a : A) : supNorm G a = 0 ↔ a = 0 := by
  constructor
  · intro ha
    have h1 : ‖(1 : G) • a‖ ≤ 0 := (le_ciSup (h a) (1 : G)).trans_eq ha
    rw [one_smul] at h1
    exact norm_le_zero_iff.1 h1
  · rintro rfl
    simp [supNorm]

/-- The norm `sup_g ‖g a‖` satisfies the axioms of a norm if the orbits are bounded. -/
theorem core [SMulCommClass G ℝ A] (h : HasBoundedOrbits G A) :
    letI : Norm (InvariantlyNormed G A) := ⟨supNorm G (A := A)⟩
    NormedSpace.Core ℝ (InvariantlyNormed G A) :=
  letI : Norm (InvariantlyNormed G A) := ⟨supNorm G (A := A)⟩
  { norm_nonneg := fun _ ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg (E := A) _
    norm_smul := fun c a ↦ supNorm_real_smul (A := A) c a
    norm_triangle := fun a b ↦ supNorm_add_le h a b
    norm_eq_zero_iff := fun a ↦ supNorm_eq_zero_iff h a }

omit [NormedSpace ℝ A] in
theorem supNorm_smul (g : G) (a : A) : supNorm G (g • a) = supNorm G a := by
  refine (Equiv.mulRight g).iSup_congr fun k ↦ ?_
  rw [Equiv.coe_mulRight, mul_smul]

end InvariantlyNormed

namespace PointedGSpace

variable {G : Type v} [Group G]

open scoped HoMap

open HoMap

/-! ### Representation spheres -/

section Sphere

variable (G) in
/-- **The sphere `S^V`** of a representation, with base point `∞`. -/
def repSphere (V : Type) [NormedAddCommGroup V] [DistribMulAction G V] : PointedGSpace.{0} G :=
  ⟨OnePoint V, ∞, onePoint_smul_infty⟩

variable (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [DistribMulAction G A]

instance : CompactSpace (repSphere G A) := inferInstanceAs (CompactSpace (OnePoint A))

omit [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
instance [ProperSpace A] : T2Space (repSphere G A) := inferInstanceAs (T2Space (OnePoint A))

instance : LocallyCompactSpace (repSphere G A) :=
  have : ProperSpace A := FiniteDimensional.proper_real A
  inferInstanceAs (LocallyCompactSpace (OnePoint A))

/-- The condition `HasCollapse` is invariant under pointed `G`-homeomorphisms. -/
theorem HasCollapse.of_homeomorph {S : PointedGSpace.{u₁} G} {S' : PointedGSpace.{u₂} G}
    (h : S.HasCollapse) (f : PointedEquivariantMap G S S' S.pt S'.pt)
    (f' : PointedEquivariantMap G S' S S'.pt S.pt) (hf : ∀ s, f.1 (f'.1 s) = s) :
    S'.HasCollapse := by
  obtain ⟨ρ, h1, N, hN, h2⟩ := h
  refine ⟨f.comp (ρ.comp f'), ?_, f'.1 ⁻¹' N, ?_, fun s hs ↦ (congrArg f.1 (h2 _ hs)).trans f.2⟩
  · have h3 := (PointedEquivariantHomotopic.refl f).comp (h1.comp (.refl f'))
    have h4 : f.comp ((PointedEquivariantMap.id G S.pt).comp f') = .id G S'.pt :=
      Subtype.ext (EquivariantMap.ext hf)
    rwa [h4] at h3
  · refine f'.1.continuous.continuousAt.preimage_mem_nhds ?_
    rwa [f'.2]

variable {A} in
/-- The sphere of a representation with invariant norm has a collapse map. -/
theorem hasCollapse_repSphere_of_norm [SMulCommClass G ℝ A]
    (h : ∀ (g : G) (a : A), ‖g • a‖ = ‖a‖) : (repSphere G A).HasCollapse := by
  have : ProperSpace A := FiniteDimensional.proper_real A
  have hc := continuous_sphereBallMap (v₀ := (0 : A)) (ε := 1) (by simp) one_pos le_rfl
  have hG : ∀ (t : I) (g : G) (x : OnePoint A),
      sphereBallMap (0 : A) 1 t (g • x) = g • sphereBallMap (0 : A) 1 t x := fun t g x ↦ by
    have h1 := sphereBallMap_smul_smul (v₀ := (0 : A)) (ε := 1) h g t x
    rwa [smul_zero] at h1
  let ρ : PointedEquivariantMap G (repSphere G A) (repSphere G A) (repSphere G A).pt
      (repSphere G A).pt := ⟨⟨⟨sphereBallMap (0 : A) 1 0,
    hc.comp (continuous_const.prodMk continuous_id)⟩, hG 0⟩, rfl⟩
  refine ⟨ρ, ⟨{
      toFun := fun p ↦ sphereBallMap (0 : A) 1 p.1 p.2
      continuous_toFun := hc
      map_zero_left := fun _ ↦ rfl
      map_one_left := sphereBallMap_one
      prop' := hG }, fun _ ↦ rfl⟩, (OnePoint.some '' Metric.closedBall (0 : A) 1)ᶜ, ?_,
    fun s hs ↦ ?_⟩
  · exact (OnePoint.isOpen_compl_image_coe.2 ⟨Metric.isClosed_closedBall,
      isCompact_closedBall _ _⟩).mem_nhds OnePoint.infty_notMem_image_coe
  · change sphereBallMap (0 : A) 1 0 s = ∞
    cases s using OnePoint.rec with
    | infty => rfl
    | coe a =>
      refine sphereBallMap_zero_eq_infty_iff.2 (le_of_not_ge fun h1 ↦ hs ⟨a, ?_, rfl⟩)
      exact Metric.mem_closedBall.2 (by rwa [dist_eq_norm])

/-- The map of spheres of an equivariant linear isomorphism. -/
def repSphereMap {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [DistribMulAction G A] [NormedAddCommGroup B] [NormedSpace ℝ B] [DistribMulAction G B]
    (e : A ≃ₗ[ℝ] B) (he : ∀ (g : G) a, e (g • a) = g • e a) :
    PointedEquivariantMap G (repSphere G A) (repSphere G B) (repSphere G A).pt
      (repSphere G B).pt :=
  ⟨⟨⟨OnePoint.map e, (e.toContinuousLinearEquiv.toHomeomorph.onePointCongr).continuous⟩,
    fun g u ↦ by
      induction u using OnePoint.rec with
      | infty => rfl
      | coe u => exact congrArg OnePoint.some (he g u)⟩, rfl⟩

/-- **The sphere of a representation with bounded orbits has a collapse map**: a pointed `G`-map
`S^A → S^A` which is homotopic to the identity and constant in a neighbourhood of `∞`. -/
theorem hasCollapse_repSphere [SMulCommClass G ℝ A] (h : HasBoundedOrbits G A) :
    (repSphere G A).HasCollapse := by
  let _ : Norm (InvariantlyNormed G A) := ⟨InvariantlyNormed.supNorm G (A := A)⟩
  let _ : NormedAddCommGroup (InvariantlyNormed G A) :=
    NormedAddCommGroup.ofCore (InvariantlyNormed.core h)
  let _ : NormedSpace ℝ (InvariantlyNormed G A) := NormedSpace.ofCore (InvariantlyNormed.core h)
  have h1 : (repSphere G (InvariantlyNormed G A)).HasCollapse :=
    hasCollapse_repSphere_of_norm fun g a ↦ InvariantlyNormed.supNorm_smul (A := A) g a
  let e : InvariantlyNormed G A ≃ₗ[ℝ] A := LinearEquiv.refl ℝ A
  refine h1.of_homeomorph (repSphereMap e fun _ _ ↦ rfl) (repSphereMap e.symm fun _ _ ↦ rfl)
    fun s ↦ ?_
  induction s using OnePoint.rec with
  | infty => rfl
  | coe a => rfl

end Sphere

end PointedGSpace

/-! ### Isomorphisms of complex representations -/

namespace ComplexRep

variable {G : Type v} [Group G]

/-- **An isomorphism of complex representations** of `G`. -/
structure Iso (U V : ComplexRep G) where
  /-- The linear isomorphism. -/
  toEquiv : U ≃ₗ[ℂ] V
  map_smul : ∀ (g : G) (u : U), toEquiv (g • u) = g • toEquiv u

namespace Iso

variable {U U' V V' W W' : ComplexRep G}

instance : CoeFun (Iso U V) fun _ ↦ U → V := ⟨fun e ↦ e.toEquiv⟩

/-- The identity. -/
protected def refl (U : ComplexRep G) : Iso U U := ⟨.refl ℂ U, fun _ _ ↦ rfl⟩

/-- The inverse isomorphism. -/
protected def symm (e : Iso U V) : Iso V U := ⟨e.toEquiv.symm, symm_smul_of_smul e.map_smul⟩

/-- The composite of two isomorphisms. -/
protected def trans (e : Iso U V) (e' : Iso V W) : Iso U W :=
  ⟨e.toEquiv.trans e'.toEquiv, fun g u ↦
    (congrArg e'.toEquiv (e.map_smul g u)).trans (e'.map_smul g _)⟩

@[simp] theorem refl_apply (u : U) : Iso.refl U u = u := rfl

@[simp] theorem trans_apply (e : Iso U V) (e' : Iso V W) (u : U) : e.trans e' u = e' (e u) := rfl

@[simp] theorem symm_apply_apply (e : Iso U V) (u : U) : e.symm (e u) = u :=
  e.toEquiv.symm_apply_apply u

@[simp] theorem apply_symm_apply (e : Iso U V) (v : V) : e (e.symm v) = v :=
  e.toEquiv.apply_symm_apply v

/-- The sum of two isomorphisms. -/
def prod (e : Iso U U') (e' : Iso V V') : Iso (U.prod V) (U'.prod V') :=
  ⟨e.toEquiv.prodCongr e'.toEquiv, fun g p ↦ Prod.ext (e.map_smul g p.1) (e'.map_smul g p.2)⟩

/-- The exchange `U ⊕ V ≅ V ⊕ U`. -/
def swap (U V : ComplexRep G) : Iso (U.prod V) (V.prod U) :=
  ⟨LinearEquiv.prodComm ℂ U V, fun _ _ ↦ rfl⟩

/-- The associativity `(U ⊕ V) ⊕ W ≅ U ⊕ (V ⊕ W)`. -/
def assoc (U V W : ComplexRep G) : Iso ((U.prod V).prod W) (U.prod (V.prod W)) :=
  ⟨LinearEquiv.prodAssoc ℂ U V W, fun _ _ ↦ rfl⟩

@[simp] theorem prod_apply (e : Iso U U') (e' : Iso V V') (u : U) (v : V) :
    e.prod e' (u, v) = (e u, e' v) := rfl

@[simp] theorem swap_apply (u : U) (v : V) : swap U V (u, v) = (v, u) := rfl

@[simp] theorem assoc_apply (u : U) (v : V) (w : W) : assoc U V W ((u, v), w) = (u, (v, w)) := rfl

@[simp] theorem assoc_symm_apply (u : U) (v : V) (w : W) :
    (assoc U V W).symm (u, (v, w)) = ((u, v), w) := rfl

/-- The isomorphism over the real numbers. -/
abbrev real (e : Iso U V) : U ≃ₗ[ℝ] V := e.toEquiv.restrictScalars ℝ

end Iso

end ComplexRep

/-- The representation on `ℂⁿ` as an element of the type of complex representations. -/
def ComplexModule.toRep {G : Type v} [Group G] (M : ComplexModule G) : ComplexRep G := ⟨M.Space⟩

theorem ComplexRep.exists_iso_toRep {G : Type v} [Group G] (V : ComplexRep G) :
    ∃ M : ComplexModule G, Nonempty (V.Iso M.toRep) := by
  obtain ⟨M, e, he⟩ := exists_complexModule G V
  exact ⟨M, ⟨⟨e, he⟩⟩⟩

namespace PointedGSpace

variable {G : Type v} [Group G]

open scoped HoMap

open HoMap

/-! ### The homeomorphisms `S^U ∧ S^V ∧ X ≅ S^W ∧ X` on homotopy classes -/

/-- The suspension `S^V ∧ X`. -/
abbrev susp (V : Type) [NormedAddCommGroup V] [DistribMulAction G V] (X : PointedGSpace.{u} G) :
    PointedGSpace.{u} G := (repSphere G V).smash X

section Real

variable {U V W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [DistribMulAction G U] [DistribMulAction G V] [DistribMulAction G W]
  (φ : (U × V) ≃ₗ[ℝ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (X : PointedGSpace.{u} G)

/-- The homeomorphism `S^U ∧ S^V ∧ X → S^W ∧ X` of an isomorphism `U ⊕ V ≅ W`. -/
def sumMap : PointedEquivariantMap G (susp U (susp V X)) (susp W X) (susp U (susp V X)).pt
    (susp W X).pt := sphereSumMap X.smul_pt φ hφ

/-- The homeomorphism `S^W ∧ X → S^U ∧ S^V ∧ X` of an isomorphism `U ⊕ V ≅ W`. -/
def sumInv : PointedEquivariantMap G (susp W X) (susp U (susp V X)) (susp W X).pt
    (susp U (susp V X)).pt := sphereSumInv X.smul_pt φ hφ

theorem sumMap_smk (u : OnePoint U) (v : OnePoint V) (x : X) :
    (sumMap φ hφ X).1 (smk (A := repSphere G U) (B := susp V X) u
      (smk (A := repSphere G V) v x)) = smk (A := repSphere G W) (sphereAdd φ (u, v)) x :=
  sphereSumHomeomorph_mk X.smul_pt φ u v x

theorem sumInv_sumMap (z) : (sumInv φ hφ X).1 ((sumMap φ hφ X).1 z) = z :=
  Homeomorph.symm_apply_apply (sphereSumHomeomorph X.smul_pt φ) z

theorem sumMap_sumInv (z) : (sumMap φ hφ X).1 ((sumInv φ hφ X).1 z) = z :=
  Homeomorph.apply_symm_apply (sphereSumHomeomorph X.smul_pt φ) z

@[simp]
theorem of_sumMap_comp_of_sumInv : of (sumMap φ hφ X) ⊚ of (sumInv φ hφ X) = HoMap.id _ :=
  congrArg of (Subtype.ext (EquivariantMap.ext (sumMap_sumInv φ hφ X)))

@[simp]
theorem of_sumInv_comp_of_sumMap : of (sumInv φ hφ X) ⊚ of (sumMap φ hφ X) = HoMap.id _ :=
  congrArg of (Subtype.ext (EquivariantMap.ext (sumInv_sumMap φ hφ X)))

/-- The homeomorphisms `S^U ∧ S^V ∧ X ≅ S^W ∧ X` are natural in `X`. -/
theorem of_sumMap_naturality {X : PointedGSpace.{u₁} G} {Y : PointedGSpace.{u₂} G}
    (c : HoMap X Y) : of (sumMap φ hφ Y) ⊚ hoRight (repSphere G U) (hoRight (repSphere G V) c) =
      hoRight (repSphere G W) c ⊚ of (sumMap φ hφ X) := by
  induction c using Quotient.inductionOn with
  | h f =>
    refine congrArg of (hom_ext₂ (T := susp W Y) fun u v x ↦ ?_)
    exact (sumMap_smk φ hφ Y u v (f.1 x)).trans
      (congrArg (mapRight (repSphere G W) f).1 (sumMap_smk φ hφ X u v x)).symm

theorem of_sumInv_naturality {X : PointedGSpace.{u₁} G} {Y : PointedGSpace.{u₂} G}
    (c : HoMap X Y) : hoRight (repSphere G U) (hoRight (repSphere G V) c) ⊚ of (sumInv φ hφ X) =
      of (sumInv φ hφ Y) ⊚ hoRight (repSphere G W) c := by
  have h := congrArg (fun d ↦ of (sumInv φ hφ Y) ⊚ d ⊚ of (sumInv φ hφ X))
    (of_sumMap_naturality φ hφ c)
  simp only [comp_assoc, of_sumMap_comp_of_sumInv, comp_id] at h
  rw [← h, ← comp_assoc, of_sumInv_comp_of_sumMap, id_comp]

/-- If two maps `S^U ∧ S^V ∧ X → S^W ∧ X` have the same class, then so do the inverse maps. -/
theorem of_sumInv_eq_of_sumMap_eq {φ φ' : (U × V) ≃ₗ[ℝ] W} {hφ : ∀ (g : G) p, φ (g • p) = g • φ p}
    {hφ' : ∀ (g : G) p, φ' (g • p) = g • φ' p} {X : PointedGSpace.{u} G}
    (h : of (sumMap φ hφ X) = of (sumMap φ' hφ' X)) :
    of (sumInv φ hφ X) = of (sumInv φ' hφ' X) := by
  rw [← comp_id (of (sumInv φ hφ X)), ← of_sumMap_comp_of_sumInv φ' hφ' X, ← h, ← comp_assoc,
    of_sumInv_comp_of_sumMap, id_comp]

/-- Isomorphisms `U ⊕ V ≅ W` which are connected by a path of equivariant isomorphisms define the
same class. -/
theorem of_sumMap_eq_of_path [FiniteDimensional ℝ W] {φ φ' : (U × V) ≃ₗ[ℝ] W}
    (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (hφ' : ∀ (g : G) p, φ' (g • p) = g • φ' p)
    (X : PointedGSpace.{u} G) (E : I → W ≃ₗ[ℝ] W) (hE : Continuous fun p : I × W ↦ E p.1 p.2)
    (hEG : ∀ t (g : G) w, E t (g • w) = g • E t w) (hE0 : ∀ w, E 0 w = w)
    (hE1 : ∀ p, E 1 (φ p) = φ' p) : of (sumMap φ hφ X) = of (sumMap φ' hφ' X) :=
  Quotient.sound (homotopic_sphereSumMap X.smul_pt φ φ' hφ hφ' E hE hEG hE0 hE1)

end Real

section Complex

open ComplexRep

variable {U U' V W W' : ComplexRep G}

/-- **Independence of the isomorphism** (T. tom Dieck, *Transformation Groups*, (6.1), p. 140): the
homotopy class of `S^U ∧ S^V ∧ X → S^W ∧ X` does not depend on the isomorphism `U ⊕ V ≅ W` of
complex representations. -/
theorem of_sumMap_eq (e e' : (U.prod V).Iso W) (X : PointedGSpace.{u} G) :
    of (sumMap (U := U) (V := V) e.real e.map_smul X) =
      of (sumMap (U := U) (V := V) e'.real e'.map_smul X) := by
  let ρ : Representation ℂ G W := Representation.ofDistribMulAction ℂ G W
  obtain ⟨H, H0, H1, H2⟩ := exists_equivariant_linearEquiv_homotopy ρ ρ (.refl ℂ W)
    (e.symm.trans e').toEquiv (fun _ _ ↦ rfl) (e.symm.trans e').map_smul
  choose E hE hEG using H2
  refine of_sumMap_eq_of_path _ _ X (fun t ↦ (E t).restrictScalars ℝ)
    (H.continuous.congr fun p ↦ hE p.1 p.2) hEG (fun w ↦ (hE 0 w).symm.trans (H0 w))
    fun p ↦ (hE 1 _).symm.trans ((H1 _).trans ?_)
  exact congrArg e'.toEquiv (e.toEquiv.symm_apply_apply p)

/-- The class of the homeomorphism `S^W ∧ X → S^U ∧ S^V ∧ X` for an isomorphism `U ⊕ V ≅ W` of
complex representations. -/
def splitHo (e : (U.prod V).Iso W) (X : PointedGSpace.{u} G) : HoMap (susp W X)
    (susp U (susp V X)) := of (sumInv (U := U) (V := V) e.real e.map_smul X)

/-- The class of the homeomorphism `S^U ∧ S^V ∧ X → S^W ∧ X` for an isomorphism `U ⊕ V ≅ W` of
complex representations. -/
def joinHo (e : (U.prod V).Iso W) (X : PointedGSpace.{u} G) : HoMap (susp U (susp V X))
    (susp W X) := of (sumMap (U := U) (V := V) e.real e.map_smul X)

theorem joinHo_eq (e e' : (U.prod V).Iso W) (X : PointedGSpace.{u} G) :
    joinHo e X = joinHo e' X := of_sumMap_eq e e' X

theorem splitHo_eq (e e' : (U.prod V).Iso W) (X : PointedGSpace.{u} G) :
    splitHo e X = splitHo e' X := of_sumInv_eq_of_sumMap_eq (of_sumMap_eq e e' X)

@[simp]
theorem joinHo_splitHo (e : (U.prod V).Iso W) (X : PointedGSpace.{u} G) :
    joinHo e X ⊚ splitHo e X = HoMap.id _ := of_sumMap_comp_of_sumInv _ _ _

@[simp]
theorem splitHo_joinHo (e : (U.prod V).Iso W) (X : PointedGSpace.{u} G) :
    splitHo e X ⊚ joinHo e X = HoMap.id _ := of_sumInv_comp_of_sumMap _ _ _

/-- The class of the homeomorphism `S^U → S^{U'}` of an isomorphism. -/
def isoHo (k : U.Iso U') : HoMap (repSphere G U) (repSphere G U') :=
  of (repSphereMap k.real k.map_smul)

/-- An isomorphism of the first summand. -/
theorem joinHo_isoHo (k : U.Iso U') (e : (U.prod V).Iso W) (e' : (U'.prod V).Iso W)
    (X : PointedGSpace.{u} G) : joinHo e' X ⊚ hoLeft (susp V X) (isoHo k) = joinHo e X := by
  rw [joinHo_eq e ((k.prod (.refl V)).trans e')]
  refine congrArg of (hom_ext₂ (T := susp W X) fun u v x ↦ ?_)
  refine (sumMap_smk (U := U') (V := V) e'.real e'.map_smul X _ v x).trans
    (Eq.trans ?_ (sumMap_smk (U := U) (V := V) _ _ X u v x).symm)
  refine congrArg (fun w : OnePoint W ↦ smk (A := repSphere G W) w x) ?_
  induction u using OnePoint.rec with
  | infty => rfl
  | coe u =>
    induction v using OnePoint.rec with
    | infty => rfl
    | coe v => rfl

theorem splitHo_isoHo (k : U.Iso U') (e : (U.prod V).Iso W) (e' : (U'.prod V).Iso W)
    (X : PointedGSpace.{u} G) : hoLeft (susp V X) (isoHo k) ⊚ splitHo e X = splitHo e' X := by
  rw [← id_comp (hoLeft (susp V X) (isoHo k)), ← splitHo_joinHo e' X, comp_assoc, comp_assoc,
    ← comp_assoc (joinHo e' X), joinHo_isoHo k e e', joinHo_splitHo, comp_id]

/-- **Associativity**: the identifications of `S^{U'} ∧ S^U ∧ S^V ∧ X` with `S^{W'} ∧ X` agree. -/
theorem joinHo_joinHo (ψ : (U'.prod W).Iso W') (φ : (U.prod V).Iso W)
    (χ : ((U'.prod U).prod V).Iso W') (X : PointedGSpace.{u} G) :
    joinHo ψ X ⊚ hoRight (repSphere G U') (joinHo φ X) =
      joinHo χ X ⊚ joinHo (.refl (U'.prod U)) (susp V X) := by
  rw [joinHo_eq χ (((Iso.assoc U' U V).trans ((Iso.refl U').prod φ)).trans ψ)]
  refine congrArg of (hom_ext₃ (T := susp W' X) fun u' u v x ↦ ?_)
  refine (congrArg (fun z ↦ (sumMap (U := U') (V := W) ψ.real ψ.map_smul X).1
    (smk (A := repSphere G U') u' z)) (sumMap_smk (U := U) (V := V) φ.real φ.map_smul X u v x)
      ).trans ?_
  refine (sumMap_smk (U := U') (V := W) ψ.real ψ.map_smul X u' _ x).trans ?_
  refine Eq.trans ?_ (congrArg (sumMap (U := U'.prod U) (V := V) (Iso.real (((Iso.assoc U' U
    V).trans ((Iso.refl U').prod φ)).trans ψ)) (Iso.map_smul (((Iso.assoc U' U V).trans
      ((Iso.refl U').prod φ)).trans ψ)) X).1 (sumMap_smk (U := U')
    (V := U) (Iso.refl (U'.prod U)).real (Iso.refl (U'.prod U)).map_smul (susp V X) u' u
      (smk (A := repSphere G V) v x))).symm
  refine Eq.trans ?_ (sumMap_smk (U := U'.prod U) (V := V) _ _ X _ v x).symm
  refine congrArg (fun w : OnePoint W' ↦ smk (A := repSphere G W') w x) ?_
  induction u' using OnePoint.rec with
  | infty => rfl
  | coe u' =>
    induction u using OnePoint.rec with
    | infty => rfl
    | coe u =>
      induction v using OnePoint.rec with
      | infty => rfl
      | coe v => rfl

/-! ### Stabilization of classes with values in an arbitrary space -/

variable {X : PointedGSpace.{u₁} G} {B : PointedGSpace.{u₂} G}

/-- **The suspension map** `[S^V ∧ X, B]⁰_G → [S^W ∧ X, S^U ∧ B]⁰_G` of an isomorphism
`U ⊕ V ≅ W`: suspension with `S^U`, preceded by the identification `S^W ∧ X ≅ S^U ∧ S^V ∧ X`. -/
def stabHo (e : (U.prod V).Iso W) (c : HoMap (susp V X) B) : HoMap (susp W X) (susp U B) :=
  hoRight (repSphere G U) c ⊚ splitHo e X

theorem stabHo_eq (e e' : (U.prod V).Iso W) (c : HoMap (susp V X) B) :
    stabHo e c = stabHo e' c := by
  rw [stabHo, splitHo_eq e e', stabHo]

theorem stabHo_comp {B' : PointedGSpace.{u₃} G} (e : (U.prod V).Iso W) (d : HoMap B B')
    (c : HoMap (susp V X) B) : stabHo e (d ⊚ c) = hoRight (repSphere G U) d ⊚ stabHo e c := by
  rw [stabHo, stabHo, hoRight_comp, comp_assoc]

theorem stabHo_comp_hoRight {X' : PointedGSpace.{u₃} G} (e : (U.prod V).Iso W)
    (c : HoMap (susp V X) B) (α : HoMap X' X) :
    stabHo e (c ⊚ hoRight (repSphere G V) α) = stabHo e c ⊚ hoRight (repSphere G W) α := by
  rw [stabHo, stabHo, hoRight_comp, comp_assoc, comp_assoc]
  exact congrArg _ (of_sumInv_naturality _ _ α)

theorem hoLeft_isoHo_stabHo (k : U.Iso U') (e : (U.prod V).Iso W) (e' : (U'.prod V).Iso W)
    (c : HoMap (susp V X) B) : hoLeft B (isoHo k) ⊚ stabHo e c = stabHo e' c := by
  rw [stabHo, ← comp_assoc, hoLeft_hoRight, comp_assoc, splitHo_isoHo k e e', stabHo]

/-- **Composites of suspension maps.** -/
theorem joinHo_stabHo_stabHo (ψ : (U'.prod W).Iso W') (φ : (U.prod V).Iso W)
    (χ : ((U'.prod U).prod V).Iso W') (c : HoMap (susp V X) B) :
    joinHo (.refl (U'.prod U)) B ⊚ stabHo ψ (stabHo φ c) = stabHo χ c := by
  have h1 : joinHo (.refl (U'.prod U)) (susp V X) ⊚ hoRight (repSphere G U') (splitHo φ X) ⊚
      splitHo ψ X = splitHo χ X := by
    rw [← id_comp (joinHo (.refl (U'.prod U)) (susp V X) ⊚ _), ← splitHo_joinHo χ X, comp_assoc,
      ← comp_assoc (joinHo χ X), ← joinHo_joinHo ψ φ χ X, comp_assoc,
      ← comp_assoc (hoRight (repSphere G U') (joinHo φ X)), ← hoRight_comp, joinHo_splitHo,
      hoRight_id, id_comp, joinHo_splitHo, comp_id]
  rw [stabHo, stabHo, hoRight_comp, comp_assoc, ← comp_assoc (joinHo _ B)]
  have h2 : joinHo (.refl (U'.prod U)) B ⊚ hoRight (repSphere G U') (hoRight (repSphere G U) c) =
      hoRight (repSphere G (U'.prod U)) c ⊚ joinHo (.refl (U'.prod U)) (susp V X) :=
    of_sumMap_naturality _ _ c
  rw [h2, comp_assoc, h1, stabHo]

end Complex

end PointedGSpace

end TopComb
