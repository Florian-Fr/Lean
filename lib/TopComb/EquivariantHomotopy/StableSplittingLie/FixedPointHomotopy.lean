module

public import TopComb.EquivariantHomotopy.StableSplittingLie.NormalizerExpansion
public import TopComb.EquivariantHomotopy.StableSplitting.FixedPointInjective
public import TopComb.EquivariantHomotopy.FamilyHomology.FixedPointBijection
public import TopComb.EquivariantRetracts.StrataExtension.SphereExtension

/-!
# `G`-maps from representation spheres with given `H`-fixed points

Let `H` be a closed subgroup of a compact Lie group `G`, `N = NH`, `W = N/H`.

* `TopComb.IsRepresentationSphere`: a pointed `G`-space which is `G`-homeomorphic to the one-point
  compactification of a continuous representation.
* `TopComb.homotopic_of_fixedPoints_homotopy`: let `M` be a representation sphere and let `Y` be a
  pointed `G`-space such that `Y^K` is contractible for the closed subgroups `K` which do not
  contain a conjugate of `H`. Then two pointed `G`-maps `M → Y` are homotopic if there is a homotopy
  `h` between their restrictions to `M^H` with `h(t, g x) = g h(t, x)` whenever `x, g x ∈ M^H`.
* `TopComb.homotopic_repSmashMap_of_fixedPoints`: let the pointed `G`-space `Y` be such that only
  the base point is fixed by closed subgroups which are larger than `H`, with the preceding
  condition for `S^B ∧ Y`, and let `B` contain a vector with isotropy group `N`. If the restrictions
  `Z^H → Y^H` of two `G`-maps `f, f' : Z → Y` are pointed `W`-homotopic, then `S^B ∧ f` and
  `S^B ∧ f'` are pointed `G`-homotopic.

For finite groups the corresponding statement is `TopComb.homotopic_of_fixedPoints`. The statement
is used for the case of adjacent families in the splitting theorem of T. tom Dieck, *Transformation
Groups*, de Gruyter, 1987, II.(7.7).
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval OnePoint Module TopologicalSpace

namespace TopComb

universe u v

/-! ### Extension of homotopies from the fixed point set -/

/-- The pointed `G`-space `M` is a representation sphere: it is `G`-homeomorphic to `S^V` for a
finite-dimensional continuous real representation `V` of `G`, with base point `∞`. -/
def IsRepresentationSphere (G : Type v) [Group G] [TopologicalSpace G] {M : Type*}
    [TopologicalSpace M] [MulAction G M] (m₀ : M) : Prop :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : FiniteDimensional ℝ V)
    (_ : DistribMulAction G V) (_ : SMulCommClass G ℝ V) (_ : ContinuousSMul G V)
    (e : M ≃ₜ OnePoint V), (∀ (g : G) m, e (g • m) = g • e m) ∧ e m₀ = ∞

section Extension

variable {G : Type v} [Group G] [TopologicalSpace G] [CompactSpace G]

/-- The saturation `G (S^V)^H` of the fixed point set of a closed subgroup is a `G`-ENR. -/
theorem isGENR_fixedSaturation_onePoint (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (H : Subgroup G) (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V] [ContinuousSMul G V] :
    IsClosed (fixedSaturation H (OnePoint V) : Set (OnePoint V)) ∧
      IsGENR G (fixedSaturation H (OnePoint V)) := by
  have := hG.isTopologicalGroup
  have h := (isGENR_onePoint G V).withTypesIn hG (A := inftySubMulAction G V)
    isClosed_infty (isGENR_inftySubMulAction hG V) (Φ := Set.Ici (OrbitType.mk H))
    (IsUpperSet.Ici _)
  have h1 : withTypesIn (inftySubMulAction G V) (Set.Ici (OrbitType.mk H)) =
      fixedSaturation H (OnePoint V) := by
    ext x
    rw [mem_withTypesIn, mem_fixedSaturation]
    constructor
    · rintro (hx | hx)
      · obtain rfl : x = ∞ := hx
        exact ⟨1, fun k ↦ (congrArg (k • ·) (one_smul G _)).trans
          ((onePoint_smul_infty (k : G)).trans (one_smul G _).symm)⟩
      · obtain ⟨a, ha⟩ := orbitType_mk_le_mk_iff.1 (Set.mem_Ici.1 hx)
        refine ⟨a⁻¹, fun k ↦ ?_⟩
        have h2 : (a * k * a⁻¹) • x = x := ha ⟨k, k.2, rfl⟩
        change (k : G) • a⁻¹ • x = a⁻¹ • x
        rw [eq_inv_smul_iff, smul_smul, smul_smul]
        exact h2
    · rintro ⟨g, hg⟩
      refine .inr (Set.mem_Ici.2 (orbitType_mk_le_mk_iff.2 ⟨g⁻¹, ?_⟩))
      rintro _ ⟨k, hk, rfl⟩
      have h2 : k • g • x = g • x := hg ⟨k, hk⟩
      change (g⁻¹ * k * g⁻¹⁻¹) • x = x
      rw [inv_inv, mul_smul, mul_smul, h2, inv_smul_smul]
  rwa [h1] at h

/-- **Extension of a homotopy from the `H`-fixed points.** Let `M` be a representation sphere of the
compact Lie group `G` and `Y` a pointed `G`-space such that `Y^K` is contractible for each closed
subgroup `K` which does not contain a conjugate of `H`. Two pointed `G`-maps `M → Y` are homotopic
if there is a pointed homotopy `h` between their restrictions to `M^H` such that
`h(t, g x) = g h(t, x)` whenever `x` and `g x` belong to `M^H`. -/
theorem homotopic_of_fixedPoints_homotopy (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {H : Subgroup G} {M Y : Type*} [TopologicalSpace M] [MulAction G M]
    {m₀ : M} (hM : IsRepresentationSphere G m₀) (hm₀ : ∀ g : G, g • m₀ = m₀)
    [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y}
    (hY : ∀ K : Subgroup G, IsClosed (K : Set G) →
      (∀ g : G, ¬ H.map (MulAut.conj g).toMonoidHom ≤ K) →
        ContractibleSpace (MulAction.fixedPoints K Y))
    (f₀ f₁ : PointedEquivariantMap G M Y m₀ y₀) (h : C(I × MulAction.fixedPoints H M, Y))
    (h0 : ∀ x, h (0, x) = f₀.1 x) (h1 : ∀ x, h (1, x) = f₁.1 x)
    (hb : ∀ t, h (t, ⟨m₀, fun k ↦ hm₀ k⟩) = y₀)
    (hh : ∀ t (x x' : MulAction.fixedPoints H M) (g : G), g • (x : M) = x' →
      h (t, x') = g • h (t, x)) : PointedEquivariantHomotopic f₀ f₁ := by
  have := hG.isTopologicalGroup
  obtain ⟨V, _, _, _, _, _, _, e, he, heb⟩ := hM
  have he' : ∀ (g : G) x, e.symm (g • x) = g • e.symm x := fun g x ↦ e.injective (by
    rw [he, e.apply_symm_apply, e.apply_symm_apply])
  have : T2Space (OnePoint V) := inferInstance
  have hc : ContinuousSMul G (OnePoint V) := (isGENR_onePoint G V).continuousSMul
  obtain ⟨hA, hAG⟩ := isGENR_fixedSaturation_onePoint hG H V
  let r : C(MulAction.fixedPoints H (OnePoint V), MulAction.fixedPoints H M) :=
    ⟨fun x ↦ ⟨e.symm x, fun k ↦ (he' k x).symm.trans (congrArg e.symm (x.2 k))⟩,
      (e.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨F, hF, hFh⟩ := exists_saturation_extension (H := H) (X := OnePoint V)
    (h.comp ((ContinuousMap.id I).prodMap r)) fun t x x' g hg ↦
      hh t (r x) (r x') g ((he' g x).symm.trans (congrArg e.symm hg))
  have hsat : ∀ x : fixedSaturation H (OnePoint V), ∃ (g : G)
      (y : MulAction.fixedPoints H (OnePoint V)),
        x = g • (⟨y, fixedPoints_subset_fixedSaturation y.2⟩ : fixedSaturation H (OnePoint V)) := by
    rintro ⟨x, hx⟩
    obtain ⟨g, hg⟩ := mem_fixedSaturation.1 hx
    exact ⟨g⁻¹, ⟨g • x, hg⟩, Subtype.ext (inv_smul_smul g x).symm⟩
  have hsatF : ∀ (f : PointedEquivariantMap G M Y m₀ y₀) (t : I), (∀ x, h (t, x) = f.1 x) →
      ∀ x : fixedSaturation H (OnePoint V), F (t, x) = f.1 (e.symm x) := fun f t hf x ↦ by
    obtain ⟨g, y, rfl⟩ := hsat x
    rw [hF, hFh]
    exact (congrArg (g • ·) (hf (r y))).trans ((f.1.map_smul g _).symm.trans
      (congrArg f.1 (he' g y).symm))
  obtain ⟨K, hK, hK0, hK1, hKA⟩ := exists_homotopy_extension_onePoint hG
    (fixedSaturation H (OnePoint V)) hA hAG (Y := Y) (fun x hx ↦ by
      have := hY (MulAction.stabilizer G x) (isClosed_stabilizer_of_continuousSMul x)
        fun g hg ↦ hx (mem_fixedSaturation.2 ⟨g⁻¹, fun k ↦ by
          have h2 : (g * k * g⁻¹) • x = x := hg ⟨k, k.2, rfl⟩
          change (k : G) • g⁻¹ • x = g⁻¹ • x
          rw [eq_inv_smul_iff, smul_smul, smul_smul]
          exact h2⟩)
      exact IsConnBelow.of_contractibleSpace _)
    (f₀.1.toContinuousMap.comp ⟨e.symm, e.symm.continuous⟩)
    (f₁.1.toContinuousMap.comp ⟨e.symm, e.symm.continuous⟩)
    (fun g x ↦ (congrArg f₀.1 (he' g x)).trans (f₀.1.map_smul g _))
    (fun g x ↦ (congrArg f₁.1 (he' g x)).trans (f₁.1.map_smul g _))
    (F.comp .prodSwap) (fun g a t ↦ hF t g a) (fun a ↦ hsatF f₀ 0 h0 a)
    (fun a ↦ hsatF f₁ 1 h1 a)
  have hinf : (∞ : OnePoint V) ∈ MulAction.fixedPoints H (OnePoint V) :=
    fun k ↦ onePoint_smul_infty (k : G)
  refine ⟨⟨⟨⟨fun p ↦ K (e p.2, p.1), by fun_prop⟩, fun x ↦ ?_, fun x ↦ ?_⟩, fun t g x ↦ ?_⟩,
    fun t ↦ ?_⟩
  · exact (hK0 (e x)).trans (congrArg f₀.1 (e.symm_apply_apply x))
  · exact (hK1 (e x)).trans (congrArg f₁.1 (e.symm_apply_apply x))
  · exact (congrArg (fun y ↦ K (y, t)) (he g x)).trans (hK g (e x) t)
  · change K (e m₀, t) = y₀
    rw [heb]
    refine (hKA ⟨∞, fixedPoints_subset_fixedSaturation hinf⟩ t).trans ((hFh t ⟨∞, hinf⟩).trans ?_)
    exact (congrArg (fun x ↦ h (t, x)) (Subtype.ext (e.injective
      ((e.apply_symm_apply _).trans heb.symm)))).trans (hb t)

end Extension

/-! ### Homotopies of the fixed point maps -/

/-- The parameter of the first factor in the proof of `homotopic_repSmashMap_of_fixedPoints`: it is
`0` at the ends and `1` in the middle third of the interval. -/
def outerTime : C(I, I) where
  toFun t := ⟨min 1 (min (3 * t) (3 * (1 - t))), le_min zero_le_one (le_min
    (mul_nonneg zero_le_three t.2.1) (mul_nonneg zero_le_three (sub_nonneg.2 t.2.2))),
      min_le_left _ _⟩
  continuous_toFun := by fun_prop

/-- The parameter of the second factor in the proof of `homotopic_repSmashMap_of_fixedPoints`: it
runs from `0` to `1` in the middle third of the interval. -/
def innerTime : C(I, I) where
  toFun t := Set.projIcc 0 1 zero_le_one (3 * t - 1)
  continuous_toFun := by fun_prop

/-- The first parameter is `0` at the time `0`. -/
theorem outerTime_zero : outerTime 0 = 0 := Subtype.ext (by simp [outerTime])

/-- The first parameter is `0` at the time `1`. -/
theorem outerTime_one : outerTime 1 = 0 := Subtype.ext (by simp [outerTime])

/-- The second parameter is `0` at the time `0`. -/
theorem innerTime_zero : innerTime 0 = 0 := Set.projIcc_of_le_left zero_le_one (by simp)

/-- The second parameter is `1` at the time `1`. -/
theorem innerTime_one : innerTime 1 = 1 := Set.projIcc_of_right_le zero_le_one (by simp; norm_num)

/-- At each time one of the two parameters is at an end point. -/
theorem outerTime_or_innerTime (t : I) : outerTime t = 1 ∨ innerTime t = 0 ∨ innerTime t = 1 := by
  by_cases h1 : 3 * (t : ℝ) ≤ 1
  · exact .inr (.inl (Set.projIcc_of_le_left zero_le_one (by linarith)))
  by_cases h2 : 2 ≤ 3 * (t : ℝ)
  · exact .inr (.inr (Set.projIcc_of_right_le zero_le_one (by linarith)))
  · exact .inl (Subtype.ext (min_eq_left (le_min (by linarith) (by linarith))))

section Smash

variable {G : Type v} [Group G] [TopologicalSpace G] [CompactSpace G] {H : Subgroup G}

local notation "𝒩" => Subgroup.normalizer (H : Set G)

variable {Z₀ Y₀ Z Y : Type*} [TopologicalSpace Z₀] [MulAction (NormalizerQuotient H) Z₀] {z₀' : Z₀}
  [TopologicalSpace Y₀] [MulAction (NormalizerQuotient H) Y₀] {y₀' : Y₀} [TopologicalSpace Z]
  [MulAction G Z] {z₀ : Z} (hz₀ : ∀ g : G, g • z₀ = z₀) [TopologicalSpace Y] [MulAction G Y]
  {y₀ : Y} (hy₀ : ∀ g : G, g • y₀ = y₀)
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [DistribMulAction G B] [SMulCommClass G ℂ B] [ContinuousSMul G B]

/-- **Uniqueness of a `G`-map with given map of `H`-fixed points** up to suspension with `S^B`. Let
`H` be a closed subgroup of the compact Lie group `G`, and let the representation `B` contain a
vector with isotropy group `N = NH`. Suppose that `S^B ∧ Z` is a representation sphere, that only
the base point of `Y` is fixed by a closed subgroup which is larger than `H`, and that
`(S^B ∧ Y)^K` is contractible for each closed subgroup `K` which does not contain a conjugate of
`H`. If the restrictions `Z^H → Y^H` of the pointed `G`-maps `f` and `f'` are pointed
`W`-homotopic, `W = N/H`, then `S^B ∧ f` and `S^B ∧ f'` are pointed `G`-homotopic. -/
theorem homotopic_repSmashMap_of_fixedPoints (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) {v : B} (hv : ∀ g : G, g • v = v ↔ g ∈ 𝒩)
    (hz : ∀ w : NormalizerQuotient H, w • z₀' = z₀')
    (hy : ∀ w : NormalizerQuotient H, w • y₀' = y₀')
    (j : FixedModel (weylProj H) z₀' z₀) (i : FixedModel (weylProj H) y₀' y₀)
    (hM : IsRepresentationSphere G (Smash.base : RepSuspension G B hz₀))
    [ContinuousSMul G (RepSuspension G B hz₀)] [T2Space (RepSuspension G B hz₀)]
    [ContinuousSMul G (RepSuspension G B hy₀)]
    (hY1 : ∀ K : Subgroup G, IsClosed (K : Set G) → H < K → ∀ y : Y, (∀ k ∈ K, k • y = y) → y = y₀)
    (hY2 : ∀ K : Subgroup G, IsClosed (K : Set G) →
      (∀ g : G, ¬ H.map (MulAut.conj g).toMonoidHom ≤ K) →
        ContractibleSpace (MulAction.fixedPoints K (RepSuspension G B hy₀)))
    {f f' : PointedEquivariantMap G Z Y z₀ y₀}
    {f₀ f₀' : PointedEquivariantMap (NormalizerQuotient H) Z₀ Y₀ z₀' y₀'}
    (hf : ∀ z, i.toMap (f₀.1 z) = f.1 (j.toMap z)) (hf' : ∀ z, i.toMap (f₀'.1 z) = f'.1 (j.toMap z))
    (h : PointedEquivariantHomotopic f₀ f₀') :
    PointedEquivariantHomotopic (repSmashMap hz₀ hy₀ B f) (repSmashMap hz₀ hy₀ B f') := by
  have : SMulCommClass G ℝ B := ⟨fun g r v ↦ by
    rw [← Complex.coe_smul r v, ← Complex.coe_smul r (g • v), smul_comm]⟩
  obtain ⟨A, ιA, hA⟩ := exists_fixedRep (weylProj_surjective H) (K := 𝒩) B
  obtain ⟨ρ, hρ0, hρb, hρN, hρ1⟩ := exists_normalizerExpansion hG hH hv
  obtain ⟨F, hFb⟩ := h
  -- the expansion on the fixed points
  have hιN : ∀ (n : 𝒩) (x : OnePoint A.Space),
      hA.model.toMap (weylProj H n • x) = (n : G) • hA.model.toMap x := fun n x ↦
    hA.model.map_smul n x
  have hιH : ∀ (k : H) (x : OnePoint A.Space), (k : G) • hA.model.toMap x = hA.model.toMap x :=
    fun k x ↦ hA.model.smul_toMap (k := ⟨k, Subgroup.le_normalizer k.2⟩)
      (weylProj_eq_one_iff.2 k.2) x
  obtain ⟨a, ha⟩ := exists_continuous_lift_of_isEmbedding hA.model.isClosedEmbedding.isEmbedding
    (u := fun p : I × OnePoint A.Space ↦ ρ (outerTime p.1, hA.model.toMap p.2)) (by fun_prop)
    fun p ↦ by
      obtain ⟨x, hx⟩ := hA.model.exists_eq (ρ (outerTime p.1, hA.model.toMap p.2)) fun k hk ↦ by
        refine (hρN _ k k.2 _).symm.trans ?_
        exact congrArg (fun x ↦ ρ (outerTime p.1, x)) (hA.model.smul_toMap hk p.2)
      exact ⟨x, hx⟩
  have hab : ∀ t, a (t, ∞) = ∞ := fun t ↦ hA.model.injective ((ha _).trans (hρb _))
  have haG : ∀ t (w : NormalizerQuotient H) x, a (t, w • x) = w • a (t, x) := fun t w x ↦ by
    obtain ⟨n, rfl⟩ := weylProj_surjective H w
    refine hA.model.injective ((ha _).trans (Eq.trans ?_ (hιN n _).symm))
    rw [ha]
    exact (congrArg (fun x ↦ ρ (outerTime t, x)) (hιN n x)).trans (hρN _ n n.2 _)
  let b : C(I × Z₀, Y₀) := F.toContinuousMap.comp (innerTime.prodMap (.id _))
  let L : C(I × RepSuspension (NormalizerQuotient H) A.Space hz,
    RepSuspension (NormalizerQuotient H) A.Space hy) :=
      smashFamily hz hy a b hab fun t ↦ hFb (innerTime t)
  have hLmk : ∀ t x z, L (t, Smash.mk x z) = Smash.mk (a (t, x)) (F (innerTime t, z)) :=
    fun _ _ _ ↦ rfl
  have hLb : ∀ t, L (t, Smash.base) = Smash.base := fun _ ↦ rfl
  have hLG : ∀ t (w : NormalizerQuotient H) p, L (t, w • p) = w • L (t, p) := fun t w p ↦ by
    induction p using Smash.mk_induction with
    | h x z => exact congrArg₂ (fun x z ↦ Smash.mk x z) (haG t w x) (F.map_smul _ w z)
  let lam := hA.susp hz (resFix 𝒩 hz₀) j
  let kap := hA.susp hy (resFix 𝒩 hy₀) i
  let l : RepSuspension (NormalizerQuotient H) A.Space hz → RepSuspension G B hz₀ := fun s ↦
    (ofRes 𝒩 hz₀ B).1 (lam.toMap s)
  let k : RepSuspension (NormalizerQuotient H) A.Space hy → RepSuspension G B hy₀ := fun s ↦
    (ofRes 𝒩 hy₀ B).1 (kap.toMap s)
  have hlc : IsClosedEmbedding l :=
    (ofResHomeomorph 𝒩 hz₀ B).isClosedEmbedding.comp lam.isClosedEmbedding
  have hkc : Continuous k := (ofRes 𝒩 hy₀ B).1.continuous.comp kap.toMap.continuous
  have hkb : k Smash.base = Smash.base := rfl
  have hkinj : Function.Injective k := (ofResHomeomorph 𝒩 hy₀ B).injective.comp kap.injective
  have hlmk : ∀ x z, l (Smash.mk x z) = Smash.mk (hA.model.toMap x) (j.toMap z) := fun _ _ ↦ rfl
  have hkmk : ∀ x z, k (Smash.mk x z) = Smash.mk (hA.model.toMap x) (i.toMap z) := fun _ _ ↦ rfl
  have hlG : ∀ (n : 𝒩) s, l (weylProj H n • s) = (n : G) • l s := fun n s ↦
    (congrArg _ (lam.map_smul n s)).trans ((ofRes 𝒩 hz₀ B).1.map_smul n _)
  have hkG : ∀ (n : 𝒩) s, k (weylProj H n • s) = (n : G) • k s := fun n s ↦
    (congrArg _ (kap.map_smul n s)).trans ((ofRes 𝒩 hy₀ B).1.map_smul n _)
  have hlH : ∀ s, H ≤ MulAction.stabilizer G (l s) := fun s h hh ↦ by
    have h1 := hlG ⟨h, Subgroup.le_normalizer hh⟩ s
    rw [weylProj_eq_one_iff.2 hh, one_smul] at h1
    exact h1.symm
  have hlex : ∀ e : MulAction.fixedPoints H (RepSuspension G B hz₀),
      (e : RepSuspension G B hz₀) ∈ range l := fun e ↦ by
    obtain ⟨s, hs⟩ := lam.exists_eq ((toRes 𝒩 hz₀ B).1 e) fun n hn ↦
      ((toRes 𝒩 hz₀ B).1.map_smul n e).symm.trans
        (congrArg _ (e.2 ⟨n, weylProj_eq_one_iff.1 hn⟩))
    exact ⟨s, (congrArg _ hs).trans (ofRes_toRes 𝒩 hz₀ _)⟩
  -- the homotopy is constant at the points with larger isotropy group
  have hstar : ∀ t s, MulAction.stabilizer G (l s) ≠ H → L (t, s) = Smash.base := by
    intro t s hs
    have hJ : H < MulAction.stabilizer G (l s) := lt_of_le_of_ne (hlH s) (Ne.symm hs)
    have hJc := isClosed_stabilizer_of_continuousSMul (G := G) (l s)
    generalize hJdef : MulAction.stabilizer G (l s) = J at hJ hJc
    have hfix : J ≤ 𝒩 → L (t, s) = Smash.base := fun hJN ↦ by
      refine hkinj ((Smash.eq_base_of_fixed (hY1 J hJc hJ) fun g hg ↦ ?_).trans hkb.symm)
      have h1 : weylProj H ⟨g, hJN hg⟩ • s = s := hlc.injective
        ((hlG ⟨g, hJN hg⟩ s).trans (show g ∈ MulAction.stabilizer G (l s) from hJdef ▸ hg))
      rw [← hkG ⟨g, hJN hg⟩, ← hLG, h1]
    induction s using Smash.mk_induction with
    | h x z =>
      by_cases hw : hA.model.toMap x = ∞ ∨ j.toMap z = z₀
      · rcases hw with hw | hw
        · rw [show x = ∞ from hA.model.eq_base_iff.1 hw, Smash.mk_left]
          exact hLb t
        · rw [j.eq_base_iff.1 hw, Smash.mk_right]
          exact hLb t
      have h1 : ∀ g ∈ J, g • hA.model.toMap x = hA.model.toMap x ∧ g • j.toMap z = j.toMap z :=
        fun g hg ↦ by
          have hg' : g • l (Smash.mk x z) = l (Smash.mk x z) :=
            show g ∈ MulAction.stabilizer G (l (Smash.mk x z)) from hJdef ▸ hg
          have h2 := (Collapse.mk_eq_mk_iff (E := wedgeSubMulAction onePoint_smul_infty hz₀)
            (x := (hA.model.toMap x, j.toMap z)) hw).1 hg'.symm
          exact ⟨(congrArg Prod.fst h2).symm, (congrArg Prod.snd h2).symm⟩
      have hbad : ∀ (g : PointedEquivariantMap G Z Y z₀ y₀) (g₀ : PointedEquivariantMap
          (NormalizerQuotient H) Z₀ Y₀ z₀' y₀'), (∀ z, i.toMap (g₀.1 z) = g.1 (j.toMap z)) →
          g₀.1 z = y₀' := fun g g₀ hg ↦ i.eq_base_iff.1 ((hg z).trans (hY1 J hJc hJ _ fun k hk ↦
            (g.1.map_smul k _).symm.trans (congrArg _ (h1 k hk).2)))
      rcases outerTime_or_innerTime t with ht | ht | ht
      · by_cases hx : ρ (1, hA.model.toMap x) = ∞
        · have h3 : a (t, x) = ∞ := hA.model.injective ((ha _).trans (by
            change ρ (outerTime t, hA.model.toMap x) = _
            rw [ht, hx]
            rfl))
          rw [hLmk, h3, Smash.mk_left]
        · exact hfix fun g hg ↦ hρ1 _ (fun k hk ↦ hιH ⟨k, hk⟩ x) hx (h1 g hg).1
      · rw [hLmk, ht, show F (0, z) = y₀' from (F.apply_zero z).trans (hbad f f₀ hf),
          Smash.mk_right]
      · rw [hLmk, ht, show F (1, z) = y₀' from (F.apply_one z).trans (hbad f' f₀' hf'),
          Smash.mk_right]
  have hwd : ∀ t (g : G) s s', g • l s = l s' → k (L (t, s')) = g • k (L (t, s)) := by
    intro t g s s' hgs
    have h2 := MulAction.stabilizer_smul_eq_stabilizer_map_conj g (l s)
    rw [hgs] at h2
    have key : ∀ g : G, H ≤ H.map (MulAut.conj g).toMonoidHom → g ∈ 𝒩 := fun g hg ↦
      mem_normalizer_of_le_conjPreimage hG hH fun m hm ↦ by
        obtain ⟨m', hm', h3⟩ := hg hm
        have h4 : g⁻¹ * m * g = m' := by
          rw [← h3]
          simp [mul_assoc]
        change g⁻¹ * m * g⁻¹⁻¹ ∈ H
        rwa [inv_inv, h4]
    by_cases hs : MulAction.stabilizer G (l s) = H
    · have h3 : g ∈ 𝒩 := key g (by
        have := hlH s'
        rwa [h2, hs] at this)
      have h4 : s' = weylProj H ⟨g, h3⟩ • s := hlc.injective (hgs.symm.trans (hlG ⟨g, h3⟩ s).symm)
      rw [h4, hLG, hkG]
    · have h3 : MulAction.stabilizer G (l s') ≠ H := fun h ↦ hs (by
        have h7 : g⁻¹ • l s' = l s := by rw [← hgs, inv_smul_smul]
        have h5 := MulAction.stabilizer_smul_eq_stabilizer_map_conj g⁻¹ (l s')
        rw [h7, h] at h5
        have h6 := key g⁻¹ (h5 ▸ hlH s)
        rw [h5]
        exact Subgroup.mem_normalizer_iff_map_conj_eq.1 h6)
      rw [hstar t s hs, hstar t s' h3, hkb]
      exact (Smash.smul_base g).symm
  obtain ⟨r, hr⟩ := exists_continuous_lift_of_isEmbedding hlc.isEmbedding
    (continuous_subtype_val (p := (· ∈ MulAction.fixedPoints H (RepSuspension G B hz₀)))) hlex
  have hends : ∀ (t : I) (g : PointedEquivariantMap G Z Y z₀ y₀) (g₀ : PointedEquivariantMap
      (NormalizerQuotient H) Z₀ Y₀ z₀' y₀'), (∀ z, i.toMap (g₀.1 z) = g.1 (j.toMap z)) →
      outerTime t = 0 → (∀ z, F (innerTime t, z) = g₀.1 z) →
      ∀ s, k (L (t, s)) = (repSmashMap hz₀ hy₀ B g).1 (l s) := by
    intro t g g₀ hg ht hF s
    induction s using Smash.mk_induction with
    | h x z =>
      rw [hLmk, hF, hkmk, hlmk, ha, hg]
      change Smash.mk (ρ (outerTime t, hA.model.toMap x)) _ = _
      rw [ht, hρ0]
      rfl
  refine homotopic_of_fixedPoints_homotopy hG hM Smash.smul_base hY2 _ _
    ⟨fun p ↦ k (L (p.1, r p.2)), by fun_prop⟩ (fun x ↦ ?_) (fun x ↦ ?_) (fun t ↦ ?_)
    fun t x x' g hg ↦ ?_
  · refine (hends 0 f f₀ hf outerTime_zero (fun z ↦ ?_) (r x)).trans (congrArg _ (hr x))
    rw [innerTime_zero]
    exact F.apply_zero z
  · refine (hends 1 f' f₀' hf' outerTime_one (fun z ↦ ?_) (r x)).trans (congrArg _ (hr x))
    rw [innerTime_one]
    exact F.apply_one z
  · change k (L (t, r _)) = _
    rw [show r ⟨Smash.base, fun k ↦ Smash.smul_base (k : G)⟩ = Smash.base from
      hlc.injective ((hr _).trans rfl), hLb, hkb]
  · exact hwd t g (r x) (r x') (by rw [hr, hr, hg])

end Smash

end TopComb
