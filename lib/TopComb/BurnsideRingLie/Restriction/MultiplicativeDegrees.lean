module

public import TopComb.BurnsideRingLie.Restriction.IndexDegrees
public import TopComb.EquivariantHomotopy.StableStemInduction.StemMulInduction

/-!
# The degrees of the maps `m f` for subgroups of finite index

T. tom Dieck, *Transformation Groups*, IV (2.17) (p. 245). Let `K` be a subgroup of finite index in
a group `G` and `V` a complex representation of `K`. The representation `m V = Hom_K(G, V)` is
`FiniteIndexRep K V`, the vector space `V^{K\G}` with the action which comes from the bijection
`Hom_K(G, V) → V^{K\G}` given by the values at representatives of the right cosets.

* `finiteIndexSphereMap f`: the map `m f : S^{m V} → S^{m V}` of a pointed `K`-map `f : S^V → S^V`,
  the smash product of copies of `f`. On functions `y : G → S^V` it is `y ↦ f ∘ y`.
* `sphereFixedDegree_finiteIndexSphereMap`: `deg (m f)^H = ∏ deg f^{K(i)}`, the product over the
  `K`-orbits `K/K(i)` of `G/H`.
* `LieBurnsideRing.HasMarkDegrees.mulInd`: for a compact Lie group `G` and a closed subgroup `K` of
  finite index, if the degrees of `f` are the marks of `x ∈ A(K)`, then the degrees of `m f` are the
  marks of `m_K^G(x) ∈ A(G)`.

For finite groups see `mulIndSphereMap` and `sphereFixedDegree_mulIndSphereMap`.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint MulAction TauCeti

namespace TopComb

attribute [local instance] realSMulCommClass_of_complex Fintype.ofFinite

/-! ### The representation `m V` -/

section Rep

variable {G : Type*} [Group G] (K : Subgroup G) (V : Type*) [NormedAddCommGroup V]
  [DistribMulAction K V]

/-- **The induced representation** `m V = Hom_K(G, V)` for a subgroup `K` of finite index, as the
vector space `V^{K\G}`: a function is given by its values at the representatives. -/
def FiniteIndexRep : Type _ := Coinduced.RightCosets K → V

namespace FiniteIndexRep

section

variable [K.FiniteIndex]

instance : NormedAddCommGroup (FiniteIndexRep K V) :=
  inferInstanceAs (NormedAddCommGroup (Coinduced.RightCosets K → V))

instance [NormedSpace ℂ V] : NormedSpace ℂ (FiniteIndexRep K V) :=
  inferInstanceAs (NormedSpace ℂ (Coinduced.RightCosets K → V))

instance [NormedSpace ℂ V] [FiniteDimensional ℂ V] : FiniteDimensional ℂ (FiniteIndexRep K V) :=
  inferInstanceAs (FiniteDimensional ℂ (Coinduced.RightCosets K → V))

end

variable {K V}

/-- The `K`-map `G → V` given by an element of `m V`. -/
def toFun (v : FiniteIndexRep K V) : Coinduced K V := Coinduced.ofCoords v

theorem toFun_injective : Function.Injective (toFun : FiniteIndexRep K V → Coinduced K V) :=
  Coinduced.equivCoords.symm.injective

theorem toFun_coords (y : Coinduced K V) :
    toFun (Coinduced.coords y : FiniteIndexRep K V) = y := Coinduced.equivCoords.symm_apply_apply y

variable [K.FiniteIndex]

instance : DistribMulAction G (FiniteIndexRep K V) where
  smul g v := Coinduced.coords (g • toFun v)
  one_smul v := toFun_injective ((toFun_coords _).trans (one_smul G _))
  mul_smul g g' v := toFun_injective ((toFun_coords _).trans ((mul_smul g g' _).trans
    ((congrArg (g • ·) (toFun_coords _).symm).trans (toFun_coords _).symm)))
  smul_zero g := funext fun q => (Coinduced.coords_smul g _ q).trans
    ((congrArg _ (congrFun (Coinduced.equivCoords.apply_symm_apply _) _)).trans (smul_zero _))
  smul_add g v w := funext fun q => by
    have h (u : FiniteIndexRep K V) : Coinduced.coords (g • toFun u) q =
        Coinduced.cosetFactor K (q.out * g) • u (Quotient.mk _ (q.out * g)) :=
      (Coinduced.coords_smul g _ q).trans
        (congrArg _ (congrFun (Coinduced.equivCoords.apply_symm_apply _) _))
    exact (h (v + w)).trans ((smul_add _ _ _).trans (congrArg₂ (· + ·) (h v) (h w)).symm)

theorem toFun_smul (g : G) (v : FiniteIndexRep K V) : (g • v).toFun = g • v.toFun :=
  toFun_coords _

theorem toFun_add (v w : FiniteIndexRep K V) (a : G) :
    (v + w).toFun a = v.toFun a + w.toFun a := smul_add _ _ _

variable [NormedSpace ℂ V] [SMulCommClass K ℂ V]

theorem toFun_smul_complex (c : ℂ) (v : FiniteIndexRep K V) (a : G) :
    (c • v).toFun a = c • v.toFun a := smul_comm _ _ _

instance : SMulCommClass G ℂ (FiniteIndexRep K V) := ⟨fun g c v =>
  toFun_injective (Coinduced.ext fun a => by
    rw [toFun_smul_complex, toFun_smul, toFun_smul]
    exact toFun_smul_complex c v (a * g))⟩

end FiniteIndexRep

end Rep

/-! ### The map `m f` -/

section Map

variable {G : Type*} [Group G] {K : Subgroup G} {V : Type*} [NormedAddCommGroup V]
  [DistribMulAction K V]

omit [DistribMulAction K V] [NormedAddCommGroup V] in
theorem nonempty_rightCosets (K : Subgroup G) : Nonempty (Coinduced.RightCosets K) :=
  ⟨Quotient.mk _ 1⟩

/-- The projection `Hom_K(G, S^V) → S^{m V}`: a function with values in `V` is sent to itself, and a
function which takes the value `∞` is sent to `∞`. -/
def finiteIndexProj (y : Coinduced K (OnePoint V)) : OnePoint (FiniteIndexRep K V) :=
  spherePiProj (E := fun _ : Coinduced.RightCosets K => V) (Coinduced.coords y)

theorem finiteIndexProj_coe {y : Coinduced K (OnePoint V)} {v : FiniteIndexRep K V}
    (h : ∀ a, y a = (v.toFun a : OnePoint V)) : finiteIndexProj y = v := by
  refine Eq.trans (congrArg spherePiProj (funext fun q => (h q.out).trans ?_)) (spherePiProj_coe v)
  exact congrArg OnePoint.some (congrFun (Coinduced.equivCoords.apply_symm_apply v) q)

theorem finiteIndexProj_infty {y : Coinduced K (OnePoint V)} (h : ∃ a, y a = ∞) :
    finiteIndexProj y = ∞ := by
  obtain ⟨a, ha⟩ := h
  refine spherePiProj_infty ⟨Quotient.mk _ a, ?_⟩
  rw [y.apply_eq a] at ha
  exact (eq_inv_smul_iff.2 ha).trans (onePoint_smul_infty _)

/-- A function in `Hom_K(G, S^V)` takes the value `∞`, or it is an element of `m V`. -/
theorem exists_infty_or_exists_finiteIndexRep (y : Coinduced K (OnePoint V)) :
    (∃ a, y a = ∞) ∨ ∃ v : FiniteIndexRep K V, ∀ a, y a = (v.toFun a : OnePoint V) := by
  rcases exists_infty_or_exists_pi (Coinduced.coords y) with ⟨q, hq⟩ | ⟨v, hv⟩
  · exact .inl ⟨_, hq⟩
  · refine .inr ⟨v, fun a => (y.apply_eq a).trans ?_⟩
    exact congrArg (Coinduced.cosetFactor K a • ·) (congrFun hv (Quotient.mk _ a))

variable [K.FiniteIndex]

theorem finiteIndexProj_smul (g : G) (y : Coinduced K (OnePoint V)) :
    finiteIndexProj (g • y) = g • finiteIndexProj y := by
  rcases exists_infty_or_exists_finiteIndexRep y with ⟨a, ha⟩ | ⟨v, hv⟩
  · rw [finiteIndexProj_infty ⟨a, ha⟩]
    refine finiteIndexProj_infty ⟨a * g⁻¹, ?_⟩
    exact (congrArg y (inv_mul_cancel_right a g)).trans ha
  · rw [finiteIndexProj_coe hv]
    exact finiteIndexProj_coe (v := g • v) fun a => (hv (a * g)).trans
      (congrArg (fun u : Coinduced K V => (u a : OnePoint V)) (v.toFun_smul g).symm)

omit [K.FiniteIndex] in
theorem finiteIndexProj_surjective : Function.Surjective
    (finiteIndexProj : Coinduced K (OnePoint V) → OnePoint (FiniteIndexRep K V)) := fun z => by
  cases z with
  | infty => exact ⟨⟨fun _ => ∞, fun _ _ => (onePoint_smul_infty _).symm⟩,
      finiteIndexProj_infty ⟨1, rfl⟩⟩
  | coe v => exact ⟨⟨fun a => (v.toFun a : OnePoint V), fun k a =>
      congrArg OnePoint.some (v.toFun.map_mul k a)⟩, finiteIndexProj_coe fun _ => rfl⟩

variable [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- **The map `m f : S^{m V} → S^{m V}`** of a pointed `K`-map `f : S^V → S^V`, for a subgroup `K`
of finite index: the smash product of copies of `f` over the right cosets of `K`. -/
def finiteIndexSphereMap (f : SphereSelfMap K V) : SphereSelfMap G (FiniteIndexRep K V) :=
  have := nonempty_rightCosets K
  let F : SphereSelfMap (⊥ : Subgroup K) (Coinduced.RightCosets K → V) :=
    spherePiMap fun _ => f.res ⊥
  have hF (y : Coinduced K (OnePoint V)) :
      F.1 (finiteIndexProj y) = finiteIndexProj (SmashInduced.post f.1 f.1.map_smul y) :=
    spherePiMap_proj _ _
  ⟨⟨⟨F.1, F.1.continuous⟩, fun g z => by
    obtain ⟨y, rfl⟩ := finiteIndexProj_surjective z
    exact (congrArg F.1 (finiteIndexProj_smul g y).symm).trans ((hF (g • y)).trans
      ((finiteIndexProj_smul g (SmashInduced.post f.1 f.1.map_smul y)).trans
        (congrArg (g • ·) (hF y).symm)))⟩, F.2⟩

/-- The map `m f` is `y ↦ f ∘ y` on the functions `y : G → S^V`. -/
theorem finiteIndexSphereMap_proj (f : SphereSelfMap K V) (y : Coinduced K (OnePoint V)) :
    (finiteIndexSphereMap f).1 (finiteIndexProj y) =
      finiteIndexProj (SmashInduced.post f.1 f.1.map_smul y) :=
  have := nonempty_rightCosets K
  spherePiMap_proj (fun _ : Coinduced.RightCosets K => f.res (⊥ : Subgroup K)) (Coinduced.coords y)

end Map

/-! ### The degrees of `m f` -/

section Degree

variable {G : Type} [Group G] {K : Subgroup G} [K.FiniteIndex] (H : Subgroup G) {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [DistribMulAction K V] [SMulCommClass K ℂ V]

/-- An element of `m V` as a function `G → S^V`. -/
def FiniteIndexRep.toSphere (v : FiniteIndexRep K V) : Coinduced K (OnePoint V) :=
  ⟨fun a => (v.toFun a : OnePoint V), fun k a => congrArg OnePoint.some (v.toFun.map_mul k a)⟩

variable {H} in
omit [NormedSpace ℂ V] [SMulCommClass K ℂ V] in
theorem FiniteIndexRep.smul_toSphere {v : FiniteIndexRep K V} (hv : ∀ h ∈ H, h • v = v) :
    ∀ h ∈ H, h • v.toSphere = v.toSphere := fun h hh => Coinduced.ext fun a =>
  congrArg (fun u : Coinduced K V => (u a : OnePoint V))
    ((v.toFun_smul h).symm.trans (congrArg FiniteIndexRep.toFun (hv h hh)))

variable (K V)

/-- The evaluation of the `H`-fixed vectors of `m V` at the representatives of the orbits. -/
def FiniteIndexRep.fixedEval : repFixed (FiniteIndexRep K V) H →ₗ[ℝ]
    ∀ ω : CosetOrbits K H, repFixed V (stabilizer K ω.out) where
  toFun v ω := ⟨v.1.toFun ω.out.out, fun _ hh ↦ OnePoint.coe_injective
    (Coinduced.smul_apply_out (FiniteIndexRep.smul_toSphere v.2) ω hh)⟩
  map_add' v w := funext fun _ => Subtype.ext (FiniteIndexRep.toFun_add v.1 w.1 _)
  map_smul' c v := funext fun _ => Subtype.ext (FiniteIndexRep.toFun_smul_complex (c : ℂ) v.1 _)

variable [FiniteDimensional ℂ V]

theorem FiniteIndexRep.bijective_fixedEval :
    Function.Bijective (FiniteIndexRep.fixedEval K H V) := by
  have := continuousConstSMul_of_complex (G := K) V
  have := FiniteDimensional.proper ℂ V
  refine ⟨fun v w h ↦ Subtype.ext (FiniteIndexRep.toFun_injective (Coinduced.ext fun a ↦
    OnePoint.coe_injective ?_)), fun x ↦ ?_⟩
  · refine congrArg (fun y : Coinduced K (OnePoint V) ↦ y a) (Coinduced.ext_out
      (FiniteIndexRep.smul_toSphere v.2) (FiniteIndexRep.smul_toSphere w.2) fun ω ↦ ?_)
    exact congrArg (fun x ↦ ((x ω).1 : OnePoint V)) h
  · obtain ⟨e, he⟩ := Coinduced.exists_homeomorph_fixedPoints K H (X := OnePoint V)
    let z (ω : CosetOrbits K H) : fixedSubMulAction (stabilizer K ω.out) (OnePoint V) :=
      ⟨((x ω).1 : OnePoint V), fun h hh ↦ congrArg OnePoint.some ((x ω).2 h hh)⟩
    have hy (ω : CosetOrbits K H) : (e.symm z).1 ω.out.out = ((x ω).1 : OnePoint V) := by
      rw [← he, e.apply_symm_apply]
    have hfix : ∀ k ∈ H, k • (e.symm z).1 = (e.symm z).1 := (e.symm z).2
    rcases exists_infty_or_exists_finiteIndexRep (e.symm z).1 with ⟨a, ha⟩ | ⟨v, hv⟩
    · obtain ⟨ω, b, k, rfl⟩ := exists_eq_mul_out_mul K H a
      rw [Coinduced.apply_mul_of_fixed hfix _ k.2, Coinduced.map_mul, hy] at ha
      exact absurd ha (OnePoint.coe_ne_infty _)
    · refine ⟨⟨v, fun k hk ↦ FiniteIndexRep.toFun_injective (Coinduced.ext fun a ↦
        OnePoint.coe_injective ?_)⟩, funext fun ω ↦
        Subtype.ext (OnePoint.coe_injective ((hv _).symm.trans (hy ω)))⟩
      rw [FiniteIndexRep.toFun_smul]
      exact (hv (a * k)).symm.trans ((Coinduced.apply_mul_of_fixed hfix a hk).trans (hv a))

variable {K V}

/-- **The degrees of `m f`** for a pointed `K`-map `f : S^V → S^V` and a subgroup `K` of finite
index: if `V^{K(i)} ≠ 0` for all orbits `K/K(i)` of `K` on `G/H`, then
`deg (m f)^H = ∏ deg f^{K(i)}`. -/
theorem sphereFixedDegree_finiteIndexSphereMap (f : SphereSelfMap K V)
    (hV : ∀ ω : CosetOrbits K H, 0 < finrank ℝ (repFixed V (stabilizer K ω.out))) :
    0 < finrank ℝ (repFixed (FiniteIndexRep K V) H) ∧
      sphereFixedDegree (finiteIndexSphereMap f) H =
        ∏ᶠ ω : CosetOrbits K H, sphereFixedDegree f (stabilizer K ω.out) := by
  classical
  have := continuousConstSMul_of_complex (G := K) V
  have : Finite (CosetOrbits K H) := finite_orbitRel_quotient_of_finiteIndex K H
  have : Nonempty (CosetOrbits K H) := ⟨Quotient.mk _ ((1 : G) : G ⧸ H)⟩
  let T := Equiv.Perm Empty
  choose n hn using fun ω : CosetOrbits K H ↦
    even_finrank_repFixed (E := V) (stabilizer K ω.out)
  let M (ω : CosetOrbits K H) : ComplexModule T := ⟨n ω, 1⟩
  have hM (ω) : finrank ℝ (M ω).Space = finrank ℝ (repFixed V (stabilizer K ω.out)) := by
    change finrank ℝ (Fin (n ω) → ℂ) = _
    rw [finrank_real_of_complex, finrank_fin_fun, hn, two_mul]
  let e (ω) : (M ω).Space ≃ₗ[ℝ] repFixed V (stabilizer K ω.out) :=
    LinearEquiv.ofFinrankEq _ _ (hM ω)
  let E₀ := LinearEquiv.ofBijective (FiniteIndexRep.fixedEval K H V)
    (FiniteIndexRep.bijective_fixedEval K H V)
  let L : (∀ ω, (M ω).Space) ≃ₗ[ℝ] repFixed (FiniteIndexRep K V) H :=
    (LinearEquiv.piCongrRight e).trans E₀.symm
  have hL (u : ∀ ω, (M ω).Space) (ω : CosetOrbits K H) :
      (L u).1.toFun ω.out.out = (e ω (u ω)).1 :=
    congrArg (fun x ↦ (x ω).1) (E₀.apply_symm_apply (fun ω => e ω (u ω)))
  have key (y : ∀ ω, OnePoint (M ω).Space) (y' : Coinduced K (OnePoint V))
      (hy' : ∀ k ∈ H, k • y' = y')
      (h : ∀ ω : CosetOrbits K H, y' ω.out.out = (fixedSphereOfEquiv (e ω) (y ω)).1) :
      (fixedSphereOfEquiv L (spherePiProj y)).1 = finiteIndexProj y' := by
    rcases exists_infty_or_exists_pi y with ⟨ω, hω⟩ | ⟨u, rfl⟩
    · rw [spherePiProj_infty ⟨ω, hω⟩, fixedSphereOfEquiv_infty]
      refine (finiteIndexProj_infty ⟨ω.out.out, ?_⟩).symm
      rw [h, hω, fixedSphereOfEquiv_infty]
    · rw [spherePiProj_coe, fixedSphereOfEquiv_coe]
      refine (finiteIndexProj_coe fun a ↦ ?_).symm
      refine congrArg (fun y : Coinduced K (OnePoint V) ↦ y a) (Coinduced.ext_out hy'
        (FiniteIndexRep.smul_toSphere (L u).2) fun ω ↦ ?_)
      rw [h, fixedSphereOfEquiv_coe, ← hL]
      rfl
  have hmap : restrictSphere T L (finiteIndexSphereMap f) =
      spherePiMap fun ω ↦ restrictSphere T (e ω) f := by
    refine spherePi_ext fun y ↦ (fixedSphereOfEquiv L).injective (Subtype.ext ?_)
    have := FiniteDimensional.proper ℂ V
    obtain ⟨E, hE⟩ := Coinduced.exists_homeomorph_fixedPoints K H (X := OnePoint V)
    let z (ω : CosetOrbits K H) : fixedSubMulAction (stabilizer K ω.out) (OnePoint V) :=
      ⟨(fixedSphereOfEquiv (e ω) (y ω)).1, fun h hh ↦
        (fixedSphereOfEquiv (e ω) (y ω)).2 ⟨h, hh⟩⟩
    have hz (ω : CosetOrbits K H) :
        (E.symm z).1 ω.out.out = (fixedSphereOfEquiv (e ω) (y ω)).1 := by
      rw [← hE, E.apply_symm_apply]
    have hfix : ∀ k ∈ H, k • (E.symm z).1 = (E.symm z).1 := (E.symm z).2
    rw [fixedSphereOfEquiv_restrictSphere, key y _ hfix hz, finiteIndexSphereMap_proj,
      spherePiMap_proj]
    refine (key _ _ (fun k hk ↦ Coinduced.ext fun a ↦ ?_) fun ω ↦ ?_).symm
    · exact congrArg f.1 (Coinduced.apply_mul_of_fixed hfix a hk)
    · rw [fixedSphereOfEquiv_restrictSphere, SmashInduced.post_apply, hz]
  have htriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [DistribMulAction T E] [SMulCommClass T ℝ E] :
      finrank ℝ (repFixed E (⊤ : Subgroup T)) = finrank ℝ E := by
    refine LinearEquiv.finrank_eq (LinearEquiv.ofTop _ (Submodule.eq_top_iff'.2 fun v g _ ↦ ?_))
    obtain rfl : g = 1 := Subsingleton.elim _ _
    exact one_smul _ v
  obtain ⟨h1, h2⟩ := sphereFixedDegree_spherePiMap (fun ω ↦ restrictSphere T (e ω) f)
    (H := ⊤) fun ω ↦ by
      rw [htriv, hM]
      exact hV ω
  refine ⟨by rwa [htriv, L.finrank_eq] at h1, ?_⟩
  rw [← sphereFixedDegree_restrictSphere (T := T) L, hmap, h2, finprod_eq_prod_of_fintype]
  exact Finset.prod_congr rfl fun ω _ ↦ sphereFixedDegree_restrictSphere (T := T) (e ω) f

end Degree

/-! ### The comparison with the Burnside ring -/

namespace LieBurnsideRing

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **`I_G` and the multiplicative induction** (tom Dieck, *Transformation Groups*, IV (2.17)), for
a closed subgroup `K` of finite index in a compact Lie group `G`: if the pointed `K`-map
`f : S^V → S^V` has the degrees of `x ∈ A(K)`, then `m f : S^{m V} → S^{m V}` has the degrees of
`m_K^G(x) ∈ A(G)`. -/
theorem HasMarkDegrees.mulInd (K : SubgroupSpace G) [K.toSubgroup.FiniteIndex] {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [DistribMulAction K.toSubgroup V] [SMulCommClass K.toSubgroup ℂ V]
    {x : LieBurnsideRing K.toSubgroup} {f : SphereSelfMap K.toSubgroup V}
    (hx : HasMarkDegrees x f) :
    HasMarkDegrees (LieBurnsideRing.mulInd K x) (finiteIndexSphereMap f) := fun H => by
  have hω (ω : CosetOrbits K.toSubgroup H.toSubgroup) :
      0 < finrank ℝ (repFixed V (stabilizer K.toSubgroup ω.out)) ∧
        sphereFixedDegree f (stabilizer K.toSubgroup ω.out) = mark (orbitStabilizer K H ω.out) x :=
    hx (orbitStabilizer K H ω.out)
  obtain ⟨h1, h2⟩ := sphereFixedDegree_finiteIndexSphereMap H.toSubgroup f fun ω => (hω ω).1
  refine ⟨h1, ?_⟩
  rw [h2, mark_mulInd]
  exact finprod_congr fun ω => (hω ω).2

end LieBurnsideRing

end TopComb
