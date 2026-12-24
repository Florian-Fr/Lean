module

public import TopComb.EquivariantHomotopy.DegreeCongruences.LineBundleNaturality
public import TopComb.KTheory.EquivariantPeriodicity.SphereProduct

/-!
# Naturality of the Bott classes of unitary representations

Let `G` be a finite group.

* A class of `K_G(S^V)` with restriction zero to the point at infinity is a multiple `r b_V` of the
  Bott class with a unique `r ∈ R(G)` (`TopComb.EquivariantThom.exists_smul_repBottK_eq`,
  `TopComb.EquivariantThom.smul_repBottK_injective`).
* Let `φ : H → G` be a homomorphism of finite groups and let `e : V → V'` be a linear isometric
  isomorphism of a unitary representation of `H` onto one of `G` which is equivariant along `φ`.
  Then the pullback of `b_{V'}` along `S^V → S^{V'}` is `b_V`
  (`TopComb.EquivariantThom.resK_repBottK`).

Compare G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §3.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology Filter Module
open scoped Classical MonoidalCategory OnePoint

namespace TopComb.EquivariantThom

open BurnsideRing ContinuousBundle PointedGSpace UnitSphere ExteriorCharacters

universe u u' v w

/-! ### Equivariant classes over a point -/

section Points

variable {G : Type u} [Group G] [Finite G]

/-- The coefficients in `R(G)` are determined over a space with a fixed point. -/
theorem productBundleK_injective_of_fixed {X : Type v} [TopologicalSpace X] [MulAction G X] (x : X)
    (hx : ∀ g : G, g • x = x) : Function.Injective (productBundleK G X) := by
  intro r s h
  have h1 := congrArg (fun a ↦ fibreK ℂ G x (forgetContinuousK G X a)) h
  simp only [forgetContinuousK_productBundleK, fibreK_fromPointK] at h1
  refine repRingCharacter_injective (funext fun g ↦ ?_)
  have h2 := congrArg (fun a ↦ repRingCharacter ℂ _ a ⟨g, hx g⟩) h1
  exact (repRingCharacter_repRingRes_apply ..).symm.trans
    (h2.trans (repRingCharacter_repRingRes_apply ..))

/-- Each class of a point with trivial action comes from `R(G)`. -/
theorem exists_productBundleK_punit_eq (a : ContinuousK G (TrivialGSpace G PUnit.{1})) :
    ∃ r : repRing ℂ G, productBundleK G _ r = a := by
  suffices h : ∀ E : ContinuousBundle G (TrivialGSpace G PUnit.{1}),
      ∃ r : repRing ℂ G, productBundleK G _ r = SplitK0.of E by
    obtain ⟨E, F, rfl⟩ := SplitK0.exists_eq_sub a
    obtain ⟨r, hr⟩ := h E
    obtain ⟨s, hs⟩ := h F
    exact ⟨r - s, by rw [map_sub, hr, hs]⟩
  intro E
  let _ : Fintype (SimpleClasses (FDRep ℂ G)) := Fintype.ofFinite _
  obtain ⟨b, hb⟩ := exists_sum_smul_inflateK E
  choose n hn using fun S ↦ exists_complexK_punit_eq (b S)
  refine ⟨∑ S, SplitK0.of S.repr * (n S : repRing ℂ G), ?_⟩
  rw [hb, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [hn S, map_intCast, map_mul, map_intCast, Algebra.smul_def]
  rfl

end Points

/-! ### The classes of a representation sphere -/

section Sphere

variable {G : Type u} [Group G] [Finite G] {V : Type} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V]
  [IsIsometricSMul G V]

omit [Finite G] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [SMulCommClass G ℂ V]
  [IsIsometricSMul G V] in
/-- The restriction to `X × ∞` is natural. -/
theorem pull_inftyIncl_prodMap {X : Type v} {Z : Type w} [TopologicalSpace X] [MulAction G X]
    [TopologicalSpace Z] [MulAction G Z] (f : Z →[G] X) (hf : Continuous f)
    (y : ContinuousK G (X × OnePoint V)) :
    pullContinuousK (inftyIncl V Z) (continuous_inftyIncl V Z)
      (pullContinuousK (prodMap (OnePoint V) f) (continuous_prodMap f hf) y) =
        pullContinuousK f hf (pullContinuousK (inftyIncl V X) (continuous_inftyIncl V X) y) :=
  (pullContinuousK_comp (inftyIncl V Z) (continuous_inftyIncl V Z) (prodMap (OnePoint V) f)
    (continuous_prodMap f hf) y).symm.trans
      (pullContinuousK_comp f hf (inftyIncl V X) (continuous_inftyIncl V X) y)

/-- A class of `X × S^V` with restriction zero to `X × ∞` is the external product of a class of `X`
with the Bott class. -/
theorem exists_thomProd_eq {X : Type v} [TopologicalSpace X] [MulAction G X] [CompactSpace X]
    [T2Space X] [ContinuousConstSMul G X] {u : ContinuousK G (X × OnePoint V)}
    (hu : pullContinuousK (inftyIncl V X) (continuous_inftyIncl V X) u = 0) :
    ∃ a, thomProd G V X a = u := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  have : ContinuousConstSMul G V := continuousConstSMul_rep
  let Y := withBasepoint G X
  have hY : IsCompactT2 Y := isCompactT2_withBasepoint G X
  have hd := isClopenDecomposition_withBasepoint G X
  have hp (Z : Type v) [MulAction G Z] (f : Z →[G] Y) :
      Set.range (prodMap (OnePoint V) f) = Prod.fst ⁻¹' Set.range f := by
    ext p
    exact ⟨fun ⟨q, hq⟩ ↦ ⟨q.1, congrArg Prod.fst hq⟩, fun ⟨z, hz⟩ ↦ ⟨(z, p.2), Prod.ext hz rfl⟩⟩
  have hd' : IsClopenDecomposition (prodMap (OnePoint V) (basepointIncl G X))
      (prodMap (OnePoint V) (baseMap Y)) := by
    refine ⟨hd.left.prodMap .id, hd.right.prodMap .id, ?_⟩
    have h : IsCompl (Prod.fst ⁻¹' Set.range (basepointIncl G X) : Set (Y × OnePoint V))
        (Prod.fst ⁻¹' Set.range (baseMap Y)) := by
      rw [← hd.isCompl.compl_eq, Set.preimage_compl]
      exact isCompl_compl
    convert h using 1
    · exact hp X _
    · ext p
      exact ⟨fun ⟨q, hq⟩ ↦ ⟨q.1, congrArg Prod.fst hq⟩,
        fun ⟨z, hz⟩ ↦ ⟨(z, p.2), Prod.ext hz rfl⟩⟩
  obtain ⟨y, h1, h2⟩ := exists_extension_by_zero hd' u
  have h3 : pullContinuousK (inftyIncl V Y) (continuous_inftyIncl V Y) y = 0 := by
    refine eq_of_pull_eq hd ?_ ?_
    · exact (pull_inftyIncl_prodMap (basepointIncl G X) hd.left.continuous y).symm.trans
        ((congrArg _ h1).trans (hu.trans (map_zero _).symm))
    · exact (pull_inftyIncl_prodMap (baseMap Y) hd.right.continuous y).symm.trans
        ((congrArg _ h2).trans ((map_zero _).trans (map_zero _).symm))
  obtain ⟨z, rfl⟩ := exists_pull_repQuot_eq hY h3 h2
  obtain ⟨w, rfl⟩ := thomMap_surjective V hY z
  refine ⟨pullContinuousK (basepointIncl G X) hd.left.continuous w.1, ?_⟩
  rw [← h1, pull_thomMap, pull_prodMap_thomProd]

/-- **The classes of `S^V`**: a class with restriction zero to the point at infinity is a multiple
of the Bott class. -/
theorem exists_smul_repBottK_eq {u : ContinuousK G (OnePoint V)}
    (hu : pullContinuousK (constInfty V (TrivialGSpace G PUnit.{1})) continuous_const u = 0) :
    ∃ r : repRing ℂ G, u = r • repBottK G V := by
  let X := TrivialGSpace G PUnit.{1}
  have : ContinuousConstSMul G X := ⟨fun _ ↦ continuous_id⟩
  let k : OnePoint V →[G] X × OnePoint V := ⟨fun s ↦ (PUnit.unit, s), fun _ _ ↦ rfl⟩
  have hk : Continuous k := (continuous_const.prodMk continuous_id :
    Continuous fun s : OnePoint V ↦ ((PUnit.unit : X), s))
  have h (c : ContinuousK G (OnePoint V)) :
      pullContinuousK k hk (pullContinuousK (baseSnd G X (OnePoint V)) continuous_baseSnd c) = c :=
    (pullContinuousK_comp k hk (baseSnd G X (OnePoint V)) continuous_baseSnd c).symm.trans
      (pullContinuousK_id c)
  obtain ⟨a, ha⟩ := exists_thomProd_eq (V := V) (X := X)
    (u := pullContinuousK (baseSnd G X (OnePoint V)) continuous_baseSnd u)
    ((pullContinuousK_comp (inftyIncl V X) (continuous_inftyIncl V X) (baseSnd G X (OnePoint V))
      continuous_baseSnd u).symm.trans hu)
  obtain ⟨r, rfl⟩ := exists_productBundleK_punit_eq a
  refine ⟨r, ?_⟩
  rw [← h u, ← ha, thomProd_apply, map_mul, pullContinuousK_productBundleK,
    pullContinuousK_productBundleK, repThomClass, h, Algebra.smul_def]
  rfl

/-- The multiple `r b_V` determines `r`: this is the index of the pullback to the space of lines. -/
theorem eq_one_of_pull_chartHom {r : repRing ℂ G}
    (h : pullContinuousK (chartHom G V) continuous_chartHom (r • repBottK G V) = projThomK G V) :
    r = 1 := by
  let X := TrivialGSpace G PUnit.{1}
  have h1 := indexK_projThomK (G := G) (V := V) (X := X)
  rw [← h, Algebra.smul_def, map_mul, map_mul] at h1
  have h2 : pullContinuousK (baseSnd G X (ProjSpace (ExtRep V))) continuous_baseSnd
      (pullContinuousK (chartHom G V) continuous_chartHom (productBundleK G _ r)) =
        pullContinuousK (baseFst G X (ProjSpace (ExtRep V))) continuous_baseFst
          (productBundleK G X r) := by
    rw [pullContinuousK_productBundleK, pullContinuousK_productBundleK,
      pullContinuousK_productBundleK]
  have h3 := (indexK_mul (P := UnitSphere (ExtRep V)) (productBundleK G X r)
    (pullContinuousK (baseSnd G X (ProjSpace (ExtRep V))) continuous_baseSnd (projThomK G V)))
  rw [indexK_projThomK] at h3
  replace h3 := h3.trans (mul_one ((productBundleK G X r : ContinuousK G X) :
    Germ (atTop : Filter ℕ) (ContinuousK G X)))
  refine productBundleK_injective_of_fixed (X := X) PUnit.unit (fun _ ↦ rfl) ?_
  rw [map_one]
  refine Germ.const_inj.1 (h3.symm.trans (Eq.trans ?_ h1))
  refine congrArg _ (congrArg₂ (· * ·) h2.symm ?_)
  rw [pull_chartHom_repBottK]

theorem smul_repBottK_injective : Function.Injective fun r : repRing ℂ G ↦ r • repBottK G V := by
  let X := TrivialGSpace G PUnit.{1}
  intro r s hrs
  let Q (r : repRing ℂ G) : thomProd G V X (productBundleK G X r) =
      pullContinuousK (baseSnd G X (OnePoint V)) continuous_baseSnd (r • repBottK G V) := by
    rw [thomProd_apply, Algebra.smul_def, map_mul, pullContinuousK_productBundleK, repThomClass]
    exact congrArg (· * _) (pullContinuousK_productBundleK _ _ r).symm
  refine productBundleK_injective_of_fixed (X := X) PUnit.unit (fun _ ↦ rfl)
    (thomProd_injective (V := V) ?_)
  rw [Q, Q]
  exact congrArg _ hrs

/-- **The characterization of the Bott class.** -/
theorem eq_repBottK {u : ContinuousK G (OnePoint V)}
    (hu : pullContinuousK (constInfty V (TrivialGSpace G PUnit.{1})) continuous_const u = 0)
    (h : pullContinuousK (chartHom G V) continuous_chartHom u = projThomK G V) :
    u = repBottK G V := by
  obtain ⟨r, rfl⟩ := exists_smul_repBottK_eq hu
  rw [eq_one_of_pull_chartHom h, one_smul]

end Sphere

/-! ### Isometries along homomorphisms of groups -/

section Naturality

variable {G : Type u} [Group G] {H : Type u'} [Group H] {φ : H →* G} {V V' : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup V'] [InnerProductSpace ℂ V']
  (e : V ≃ₗᵢ[ℂ] V')

/-- The isometry `V ⊕ ℂ → V' ⊕ ℂ`. -/
def extIso : ExtRep V ≃ₗᵢ[ℂ] ExtRep V' where
  toFun x := ExtRep.mk (e (ExtRep.fst V x)) (ExtRep.snd V x)
  invFun x := ExtRep.mk (e.symm (ExtRep.fst V' x)) (ExtRep.snd V' x)
  map_add' x y := ExtRep.ext ((congrArg e (map_add (ExtRep.fst V) x y)).trans (map_add e _ _))
    (map_add (ExtRep.snd V) x y)
  map_smul' c x := ExtRep.ext ((congrArg e (map_smul (ExtRep.fst V) c x)).trans (map_smul e _ _))
    (map_smul (ExtRep.snd V) c x)
  left_inv x := ExtRep.ext (e.symm_apply_apply _) rfl
  right_inv x := ExtRep.ext (e.apply_symm_apply _) rfl
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ExtRep.norm_sq_eq, ExtRep.norm_sq_eq x]
    exact congrArg (· ^ 2 + _) (e.norm_map _)

theorem fst_extIso (x : ExtRep V) : ExtRep.fst V' (extIso e x) = e (ExtRep.fst V x) := rfl

theorem snd_extIso (x : ExtRep V) : ExtRep.snd V' (extIso e x) = ExtRep.snd V x := rfl

/-- The map `S^V → S^{V'}` of the one-point compactifications. -/
def isoSphereMap : OnePoint V → OnePoint V' := OnePoint.map e

theorem continuous_isoSphereMap : Continuous (isoSphereMap e) :=
  OnePoint.continuous_map e.continuous (by
    rw [Filter.coclosedCompact_eq_cocompact, Filter.coclosedCompact_eq_cocompact]
    exact e.toHomeomorph.isClosedEmbedding.tendsto_cocompact)

theorem chart_isoProj (x : ProjSpace (ExtRep V)) :
    chart (isoProj (extIso e) x) = isoSphereMap e (chart x) := by
  obtain ⟨s, rfl⟩ := ProjSpace.mk_surjective x
  rw [isoProj_mk, chart_mk, chart_mk]
  by_cases hs : ExtRep.snd V s = 0
  · rw [chartFun_of_eq hs, chartFun_of_eq (s := isoSphere (extIso e) s) hs]
    rfl
  · rw [chartFun_of_ne hs, chartFun_of_ne (s := isoSphere (extIso e) s) hs]
    exact congrArg (fun v : V' ↦ (v : OnePoint V')) (map_smul e _ _).symm

variable [DistribMulAction H V] [SMulCommClass H ℂ V] [IsIsometricSMul H V]
  [DistribMulAction G V'] [SMulCommClass G ℂ V'] [IsIsometricSMul G V']
  (he : ∀ (h : H) (v : V), e (h • v) = φ h • e v)

omit [SMulCommClass H ℂ V] [IsIsometricSMul H V] [SMulCommClass G ℂ V']
  [IsIsometricSMul G V'] in
include he in
theorem extIso_smul (h : H) (x : ExtRep V) : extIso e (h • x) = φ h • extIso e x :=
  ExtRep.ext (he h _) rfl

/-- The equivariant map of the representation spheres. -/
def isoSphereHom : OnePoint V →ₑ[φ] OnePoint V' := ⟨isoSphereMap e, fun h x ↦ by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe v => exact congrArg (fun v : V' ↦ (v : OnePoint V')) (he h v)⟩

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ V'] [Finite H]

omit [IsIsometricSMul H V] [IsIsometricSMul G V'] in
include e he in
theorem repRingRes_power (i : ℕ) : repRingRes ℂ φ (SplitK0.of (power (repObj G V') i)) =
    SplitK0.of (power (repObj H V) i) := by
  refine repRingCharacter_injective (funext fun h ↦ ?_)
  rw [repRingCharacter_repRingRes_apply, repRingCharacter_of, repRingCharacter_of]
  change LinearMap.trace ℂ (⋀[ℂ]^i V') (Representation.exteriorPower
      (Representation.ofDistribMulAction ℂ G V') i (φ h)) =
    LinearMap.trace ℂ (⋀[ℂ]^i V) (Representation.exteriorPower
      (Representation.ofDistribMulAction ℂ H V) i h)
  rw [Representation.exteriorPower_apply, Representation.exteriorPower_apply]
  let A := Representation.ofDistribMulAction ℂ H V h
  let E : V →ₗ[ℂ] V' := e.toLinearEquiv.toLinearMap
  let E' : V' →ₗ[ℂ] V := e.symm.toLinearEquiv.toLinearMap
  have h1 : Representation.ofDistribMulAction ℂ G V' (φ h) = E ∘ₗ A ∘ₗ E' := by
    ext v
    change φ h • v = e (h • e.symm v)
    rw [he, e.apply_symm_apply]
  have h2 : (A ∘ₗ E') ∘ₗ E = A := by
    ext v
    change h • e.symm (e v) = h • v
    rw [e.symm_apply_apply]
  rw [h1, exteriorPower.map_comp, LinearMap.trace_comp_comm', ← exteriorPower.map_comp, h2]

/-- Naturality of the class of the space of lines. -/
theorem resK_projThomK : resK (projMap (extIso e) (extIso_smul e he)) (continuous_projMap _ _)
    (projThomK G V') = projThomK H V := by
  rw [projThomK, projThomK, map_sum, e.toLinearEquiv.finrank_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_mul, map_pow, map_neg, map_one, resK_productBundleK, repRingRes_power e he,
    resK_of]
  congr 2
  obtain ⟨a⟩ := nonempty_iso_resPull_lineBundle (extIso e) (extIso_smul e he) i
  exact SplitK0.of_congr a

variable [Finite G]

/-- **Naturality of the Bott class** for isometries along homomorphisms of groups. -/
theorem resK_repBottK :
    resK (isoSphereHom e he) (continuous_isoSphereMap e) (repBottK G V') = repBottK H V := by
  refine eq_repBottK ?_ ?_
  · let X := TrivialGSpace H PUnit.{1}
    let q : TrivialGSpace H PUnit.{1} →ₑ[φ] TrivialGSpace G PUnit.{1} := ⟨id, fun _ _ ↦ rfl⟩
    let k : X →ₑ[φ] OnePoint V' := ⟨fun _ ↦ ∞, fun _ _ ↦ rfl⟩
    let i : X →ₑ[MonoidHom.id H] OnePoint V := ⟨fun _ ↦ ∞, fun _ _ ↦ rfl⟩
    let j : TrivialGSpace G PUnit.{1} →ₑ[MonoidHom.id G] OnePoint V' :=
      ⟨fun _ ↦ ∞, fun _ _ ↦ rfl⟩
    have hk : Continuous k := continuous_const
    have hi : Continuous i := continuous_const
    have hj : Continuous j := continuous_const
    have hq : Continuous q := continuous_id
    refine (resK_id (constInfty V X) continuous_const i hi (fun _ ↦ rfl) _).symm.trans ?_
    refine (resK_resK (isoSphereHom e he) (continuous_isoSphereMap e) i hi k hk (fun _ ↦ rfl)
      (fun _ ↦ rfl) _).trans ?_
    refine (resK_resK j hj q hq k hk (fun _ ↦ rfl) (fun _ ↦ rfl) _).symm.trans ?_
    refine (congrArg _ ((resK_id (constInfty V' _) continuous_const j hj (fun _ ↦ rfl) _).trans
      (pull_infty_repBottK _))).trans (map_zero _)
  · let k : ProjSpace (ExtRep V) →ₑ[φ] OnePoint V' :=
      ⟨fun x ↦ isoSphereHom e he (chartHom H V x), fun h x ↦ by
        rw [map_smul, map_smulₛₗ]⟩
    have hk : Continuous k := (continuous_isoSphereMap e).comp continuous_chartHom
    let i : ProjSpace (ExtRep V) →ₑ[MonoidHom.id H] OnePoint V := chartHom H V
    let j : ProjSpace (ExtRep V') →ₑ[MonoidHom.id G] OnePoint V' := chartHom G V'
    have hi : Continuous i := continuous_chartHom
    have hj : Continuous j := continuous_chartHom
    refine (resK_id (chartHom H V) continuous_chartHom i hi (fun _ ↦ rfl) _).symm.trans ?_
    refine (resK_resK (isoSphereHom e he) (continuous_isoSphereMap e) i hi k hk (fun _ ↦ rfl)
      (fun _ ↦ rfl) _).trans ?_
    refine (resK_resK j hj (projMap (extIso e) (extIso_smul e he)) (continuous_projMap _ _) k hk
      (fun _ ↦ rfl) (fun x ↦ (chart_isoProj e x).symm) _).symm.trans ?_
    refine (congrArg _ ((resK_id (chartHom G V') continuous_chartHom j hj (fun _ ↦ rfl) _).trans
      pull_chartHom_repBottK)).trans (resK_projThomK e he)

end Naturality

end TopComb.EquivariantThom
