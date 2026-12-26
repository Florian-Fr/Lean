module

public import TopComb.ChernCharacter.NormalCycles
public import TopComb.ChernCharacter.StableSeries
public import TopComb.SpinorBundles.TangentBundles
public import TopComb.StiefelWhitney.Dual

/-!
# The index of an almost framed manifold

Let `C` be a closed connected oriented smooth manifold of dimension `4k`, `k ≥ 1`, and `P` an open
subset with a stable framing such that `Hⁱ(C; ℝ) → Hⁱ(P; ℝ)` is injective for `0 < i < 4k`. Let `T`
be the tangent bundle, as a real tangent model in a Euclidean space, and `s_i` the power sums of
`T ⊗ ℂ`.

* `TopComb.RealTangentModel.powerSum_eq_zero_of_framing`: `s_i = 0` for `0 < i < 2k`;
* `TopComb.RealTangentModel.cupIndex_eq_powerSum`: the index of `C` is
  `2^{2k} (2^{2k-1} - 1) λ_k ⟨s_{2k}, [C]⟩`, for the coefficient `λ_k` of `x^{2k}` in the logarithm
  of `sinh(x/2) / (x/2)`;
* `TopComb.StageTangent.TangentModel.cupIndex_eq_powerSum`: the same formula for the bundle of a
  complex tangent model.

The proof embeds `C` in a Euclidean space of large dimension. The index is the value of the stable
class of the normal bundle `ν`, the square of the stable class of `ν` is that of `ν ⊗ ℂ`, and this
class is a multiplicative class of the Chern classes of `ν ⊗ ℂ`.
-/

@[expose] public section

noncomputable section

open Topology Module Set Function TauCeti Manifold TopologicalSpace
open TopComb.FramedManifolds TopComb.BaseBordism TopComb.ChernCharacter
open TopComb.ComplexProjectionBundle (thomScale thomScale_ne_zero)

open scoped ContDiff

namespace TopComb

namespace IndexClasses

section Square

variable {K V ι : Type} [TopologicalSpace K] [CompactSpace K] [PathConnectedSpace K]
  [∀ q, FiniteDimensional ℝ (AbsH ℝ K q)] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fintype ι]

/-- The first class of the double of a bundle. -/
theorem OrBundle.cls_sum_self (ξ : OrBundle K) {D : ℕ} (hD : 0 < D)
    (h : ∀ j, 0 < j → j < D → ξ.cls j = 0) : (ξ.sum ξ).cls D = (2 : ℝ) • ξ.cls D := by
  rw [cls_sum, Finset.sum_eq_add (⟨(0, D), zero_add D⟩ : {p : ℕ × ℕ // p.1 + p.2 = D})
    ⟨(D, 0), add_zero D⟩ (fun h ↦ hD.ne (congrArg (fun p ↦ p.1.1) h)), two_smul]
  · congr 1
    · rw [cls_zero]
      exact cohomologyCup_one_right _ _
    · rw [cls_zero]
      exact cohomologyCup_one_left _ _
  · rintro ⟨⟨a, b⟩, hab⟩ - ⟨h₁, h₂⟩
    have hab' : a + b = D := hab
    have ha : a ≠ 0 := by
      rintro rfl
      exact h₁ (Subtype.ext (Prod.ext rfl ((zero_add b).symm.trans hab')))
    have hb : b ≠ 0 := by
      rintro rfl
      exact h₂ (Subtype.ext (Prod.ext ((add_zero a).symm.trans hab') rfl))
    rw [h a (by omega) (by omega)]
    exact map_zero _
  · exact fun h ↦ (h (Finset.mem_univ _)).elim
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- The complexification of `V` is `V × V`, by the real and the imaginary parts. -/
def partsEquiv (b : OrthonormalBasis ι ℝ V) : (V × V) ≃L[ℝ] EuclideanSpace ℂ ι :=
  haveI := b.toBasis.finiteDimensional_of_finite
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ Complexify.mkVec b v.1 v.2
      invFun := fun u ↦ (Complexify.re b u, Complexify.im b u)
      map_add' := fun v w ↦ by
        apply Complexify.ext_parts b <;>
          simp only [Complexify.re_mkVec, Complexify.im_mkVec, map_add, Prod.fst_add, Prod.snd_add]
      map_smul' := fun a v ↦ by
        apply Complexify.ext_parts b <;>
          simp only [Complexify.re_mkVec, Complexify.im_mkVec, map_smul, Prod.smul_fst,
            Prod.smul_snd, RingHom.id_apply]
      left_inv := fun v ↦ Prod.ext (Complexify.re_mkVec b _ _) (Complexify.im_mkVec b _ _)
      right_inv := fun u ↦ Complexify.ext_parts b (Complexify.re_mkVec b _ _)
        (Complexify.im_mkVec b _ _) }

/-- **The complexification is the double**: `ξ ⊕ ξ = ν ⊗ ℂ` as real bundles. -/
theorem OrBundle.cls_sum_self_eq_ccls {ξ : OrBundle K} {ν : ProjectionBundle K V}
    (M : FibreIso ξ.P ν.pr (.id K)) (b : OrthonormalBasis ι ℝ V) (D : ℕ) :
    (ξ.sum ξ).cls D = ccls (ν.complexify b).pr (ν.complexify b).isIdempotentElem_pr D := by
  let N : V × V →L[ℝ] EuclideanSpace ℂ ι := partsEquiv b
  let N' : EuclideanSpace ℂ ι →L[ℝ] V × V := (partsEquiv b).symm
  refine cls_eq_ccls (ν.complexify b).isIdempotentElem_pr
    { T := (⟨fun x ↦ N.comp (FibreIso.prodMapC M.T M.T x), by fun_prop⟩ :
        C(K, ξ.E × ξ.E →L[ℝ] EuclideanSpace ℂ ι))
      T' := (⟨fun x ↦ (FibreIso.prodMapC M.T' M.T' x).comp N', by fun_prop⟩ :
        C(K, EuclideanSpace ℂ ι →L[ℝ] ξ.E × ξ.E))
      proj_apply := fun x u ↦ ?_
      inv_apply := fun x v h ↦ ?_
      bounded := exists_bound_of_compact _ } D
  · refine Complexify.ext_parts b ?_ ?_
    · exact (ν.re_complexify_pr b x u).trans ((M.proj_apply x _).trans
        (Complexify.re_mkVec b _ _).symm)
    · exact (ν.im_complexify_pr b x u).trans ((M.proj_apply x _).trans
        (Complexify.im_mkVec b _ _).symm)
  · refine Prod.ext ?_ ?_
    · exact (congrArg (M.T' x) (Complexify.re_mkVec b _ _)).trans
        (M.inv_apply x v.1 (congrArg Prod.fst h))
    · exact (congrArg (M.T' x) (Complexify.im_mkVec b _ _)).trans
        (M.inv_apply x v.2 (congrArg Prod.snd h))

/-- **The first class of a real bundle.** Let `ν` be a real vector bundle such that the power sums
`s_i` of `ν ⊗ ℂ` vanish for `0 < i < 2k`. Then the class of degree `4k` of `ν` is
`-σ^{-2k} 2^{2k} (2^{2k-1} - 1) λ_k s_{2k}(ν ⊗ ℂ)`. -/
theorem OrBundle.evenClass_cls_of_powerSum_eq_zero {ξ : OrBundle K} {ν : ProjectionBundle K V}
    (M : FibreIso ξ.P ν.pr (.id K)) (b : OrthonormalBasis ι ℝ V) {r : ℕ}
    (hr : (ν.complexify b).HasRank r) {k : ℕ} (hk : k ≠ 0)
    (h : ∀ i, 0 < i → i < 2 * k → hr.powerSum ℝ i = 0) :
    evenClass (Nat.even_mul.2 (.inr even_two)) (ξ.cls (2 * k * 2)) =
      -((thomScale ^ (2 * k))⁻¹ * (2 ^ (2 * k) * (2 ^ (2 * k - 1) - 1) * logSinhCoeff ℝ k)) •
        hr.evenPowerSum ℝ (2 * k) := by
  obtain ⟨h₁, h₂⟩ := evenClass_ccls_of_powerSum_eq_zero hr hk h
  have h₃ (j : ℕ) (h₀ : 0 < j) (hj : j < 2 * k * 2) : ξ.cls j = 0 := by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      have h₄ := ξ.cls_sum_self h₀ fun i hi hij ↦ ih i hij hi (hij.trans hj)
      rw [cls_sum_self_eq_ccls M b] at h₄
      have h₅ : ccls (ν.complexify b).pr (ν.complexify b).isIdempotentElem_pr j = 0 := by
        by_cases hd : 4 ∣ j
        · obtain ⟨i, rfl⟩ : ∃ i, j = i * 2 := ⟨j / 2, by omega⟩
          exact h₁ i (by omega) (by omega)
        · exact ccls_eq_zero _ hd
      exact (smul_eq_zero.1 (h₄.symm.trans h₅)).resolve_left two_ne_zero
  have h₄ := ξ.cls_sum_self (D := 2 * k * 2) (by omega) h₃
  rw [cls_sum_self_eq_ccls M b] at h₄
  rw [h₄, map_smul] at h₂
  have h₅ := congrArg ((2 : ℝ)⁻¹ • ·) h₂
  simp only [smul_smul] at h₅
  rw [inv_mul_cancel₀ two_ne_zero, one_smul] at h₅
  rw [h₅]
  congr 1
  ring

end Square

end IndexClasses

section PowerSums

variable {X V W ι κ : Type} [TopologicalSpace X] (K : Type) [CommRing K]

/-- The power sums of complementary bundles. -/
theorem ComplexProjectionBundle.HasRank.evenPowerSum_add_eq_zero [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {E F : ComplexProjectionBundle X V} {r s : ℕ}
    (hr : E.HasRank r) (hs : F.HasRank s) (h : ∀ x, ∀ w ∈ F.fiber x, E.pr x w = 0)
    (hd : r + s = finrank ℂ V) {k : ℕ} (hk : 0 < k) :
    hr.evenPowerSum K k + hs.evenPowerSum K k = 0 := by
  let φ : ComplexProjectionBundle.FiberMap (.id X) (E.sum F) (.trivial X V) :=
    { op := .const X ((ContinuousLinearMap.fst ℂ V V + ContinuousLinearMap.snd ℂ V V).comp
        (WithLp.prodContinuousLinearEquiv 2 ℂ V V).toContinuousLinearMap)
      mem := fun x v _ ↦ ⟨_, rfl⟩
      inj := fun x v hv h₀ ↦ by
        obtain ⟨h₁, h₂⟩ := E.mem_fiber_sum.1 hv
        have h₃ : v.fst + v.snd = 0 := h₀
        have h₄ : v.fst = 0 := by
          have h₅ := congrArg (E.pr x) h₃
          rwa [map_add, E.mem_fiber.1 h₁, h x _ h₂, add_zero, map_zero] at h₅
        rw [h₄, zero_add] at h₃
        exact WithLp.ofLp_injective 2 (Prod.ext h₄ h₃) }
  have ht : (ComplexProjectionBundle.trivial X V).HasRank (r + s) :=
    hd ▸ ComplexProjectionBundle.hasRank_trivial
  rw [← hr.evenPowerSum_sum K hs, φ.evenPowerSum_eq_of_id K (hr.sum hs) ht]
  exact ht.evenPowerSum_eq_zero K (fun i hi ↦
    ComplexProjectionBundle.chernClass_trivial K ht hd.symm hi) hk

/-- The complexification of a trivial bundle is trivial. -/
theorem ProjectionBundle.complexify_trivial [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype ι] (b : OrthonormalBasis ι ℝ V) :
    (ProjectionBundle.trivial X V).complexify b = .trivial X (EuclideanSpace ℂ ι) :=
  IndexClasses.ext_pr (ContinuousMap.ext fun x ↦ ContinuousLinearMap.ext fun u ↦
    Complexify.ext_parts b ((ProjectionBundle.re_complexify_pr _ b x u).trans rfl)
    ((ProjectionBundle.im_complexify_pr _ b x u).trans rfl))

/-- The power sums of the complexification of a trivial bundle vanish. -/
theorem ProjectionBundle.evenPowerSum_complexify_trivial [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Fintype ι] (b : OrthonormalBasis ι ℝ V) {r : ℕ}
    (hr : ((ProjectionBundle.trivial X V).complexify b).HasRank r) {k : ℕ} (hk : 0 < k) :
    hr.evenPowerSum K k = 0 := by
  have := b.toBasis.finiteDimensional_of_finite
  have h := ProjectionBundle.hasRank_trivial (X := X) (V := V) |>.complexify b
  rw [hr.evenPowerSum_congr K h]
  have ht : (ComplexProjectionBundle.trivial X (EuclideanSpace ℂ ι)).HasRank (finrank ℝ V) :=
    ProjectionBundle.complexify_trivial (X := X) b ▸ h
  refine (ComplexProjectionBundle.FiberMap.evenPowerSum_eq_of_id
    ⟨.const X (.id ℂ _), fun _ _ _ ↦ ⟨_, rfl⟩, fun _ _ _ h ↦ h⟩ K h ht k).trans ?_
  exact ht.evenPowerSum_eq_zero K (fun i hi ↦ ComplexProjectionBundle.chernClass_trivial K ht
    (by rw [finrank_euclideanSpace, finrank_eq_card_basis b.toBasis]) hi) hk

end PowerSums

namespace RealTangentModel

variable {F H M V W ι κ : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [Fintype ι] [Fintype κ]

/-- Two tangent models of a manifold are isomorphic. -/
def comparison [FiniteDimensional ℝ V] [IsManifold I 1 M] {T : ProjectionBundle M V}
    {T' : ProjectionBundle M W} (R : RealTangentModel I T) (R' : RealTangentModel I T') :
    ProjectionBundle.FiberMap (.id M) T T' where
  op := ⟨fun x ↦ LinearMap.toContinuousLinearMap (R'.fiberMap x ∘ₗ R.toTangent x),
    continuous_clm_apply.2 fun w ↦ R'.map.continuous.comp (R.continuous_toTangent w)⟩
  mem x v _ := (R'.mem_fiber x _).2 ⟨R.toTangent x v, rfl⟩
  inj x v hv h := by
    have h₁ : R.toTangent x v = 0 := R'.eq_zero x _ h
    rw [← T.mem_fiber.1 hv, ← R.map_toTangent, h₁]
    exact (R.isLinearMap x).map_zero

/-- **The power sums of the tangent bundle vanish over framed subsets.** Let `P` be an open subset
of the manifold `M` with a stable framing. If `H^{2i}(M; K) → H^{2i}(P; K)` is injective, `i > 0`,
then `s_i(TM ⊗ ℂ) = 0`. -/
theorem powerSum_eq_zero_of_framing (K : Type) [CommRing K] [IsManifold I ∞ M]
    [FiniteDimensional ℝ V] {T : ProjectionBundle M V}
    (R : haveI : IsManifold I 1 M := .of_le (n := ∞) (by simp); RealTangentModel I T)
    {P : Opens M} {F' W' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
    (h : haveI : IsManifold I 1 P := .of_le (n := ∞) (by simp); HasFraming I P F' W')
    (b : OrthonormalBasis ι ℝ V) {r : ℕ} (hr : (T.complexify b).HasRank r) {i : ℕ} (hi : 0 < i)
    (hinj : Injective (cohomologyMap (K := K) (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ :
      C(P, M))) (2 * i))) : hr.powerSum K i = 0 := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  obtain ⟨j, hj⟩ := R.exists_fiberMap h
  obtain ⟨φ⟩ := hj j le_rfl
  let ε := EuclideanSpace ℝ (Fin j)
  let c := stdOrthonormalBasis ℝ (WithLp 2 (V × ε))
  let b' := stdOrthonormalBasis ℝ ε
  let g : C((P : Set M), M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hT := R.hasRank
  have hs := hT.sum (ProjectionBundle.hasRank_trivial (X := M) (V := ε))
  have hε : finrank ℝ ε = j := finrank_euclideanSpace_fin
  -- the power sums of the sum
  have h₁ : (hs.complexify c).evenPowerSum K i = hr.evenPowerSum K i := by
    have ht := (ProjectionBundle.hasRank_trivial (X := M) (V := ε)).complexify b'
    have hc := (hT.complexify b).sum ht
    rw [← (ProjectionBundle.complexifySum T b (.trivial M ε) b' c).evenPowerSum_eq_of_id K hc,
      (hT.complexify b).evenPowerSum_sum K ht,
      ProjectionBundle.evenPowerSum_complexify_trivial K b' ht hi, add_zero]
    exact (hT.complexify b).evenPowerSum_congr K hr i
  -- over `P` the sum is trivial
  have h₂ : ((hs.complexify c).pullback g).evenPowerSum K i = 0 := by
    let b₀ := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin (finrank ℝ F + j)))
    have h₃ : ((ProjectionBundle.trivial (P : Set M) (EuclideanSpace ℝ (Fin (finrank ℝ F + j)))
        ).complexify b₀).HasRank (finrank ℝ F + finrank ℝ ε) :=
      (show (ProjectionBundle.trivial (P : Set M) _).HasRank _ from fun x ↦
        (ProjectionBundle.hasRank_trivial x).trans (by
          rw [finrank_euclideanSpace_fin, hε])).complexify b₀
    rw [← ProjectionBundle.evenPowerSum_complexify_trivial K b₀ h₃ hi]
    exact ((φ.complexify b₀ c).evenPowerSum_eq_of_id K h₃ ((hs.complexify c).pullback g) i).symm
  have h₃ : ((hs.complexify c).pullback g).powerSum K i = 0 := by
    rw [ComplexProjectionBundle.HasRank.powerSum, h₂]
    rfl
  have h₄ : (hs.complexify c).powerSum K i = hr.powerSum K i := by
    rw [ComplexProjectionBundle.HasRank.powerSum, h₁]
    rfl
  rw [(hs.complexify c).powerSum_pullback K g, h₄] at h₃
  exact hinj (h₃.trans (map_zero _).symm)

end RealTangentModel

section Index

variable {F C : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace C] [T2Space C] [CompactSpace C] [ConnectedSpace C] [ChartedSpace F C]
  [IsManifold 𝓘(ℝ, F) ∞ C]

omit [ConnectedSpace C] [FiniteDimensional ℝ F] in
/-- Compact manifolds embed smoothly in all Euclidean spaces of large dimension. -/
theorem exists_isSmoothEmbedding_of_le [FiniteDimensional ℝ F] :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ θ : C(C, EuclideanSpace ℝ (Fin n)),
      IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ θ := by
  obtain ⟨n₀, e, he, hemb, hinj⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, F)) (M := C)
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨j⟩ : Nonempty (EuclideanSpace ℝ (Fin n₀) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :=
    EuclideanSpace.nonempty_linearIsometry_iff_finrank_le.2 (by simpa using hn)
  have h₁ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (j ∘ e) :=
    j.toContinuousLinearMap.contMDiff.comp he
  refine ⟨⟨j ∘ e, h₁.continuous⟩, h₁.isImmersion_of_injective_mfderiv (by simp) fun x ↦ ?_,
    j.isometry.isEmbedding.comp hemb.isEmbedding⟩
  have h₂ := (j.toContinuousLinearMap.hasMFDerivAt (x := e x)).comp x
    ((he x).mdifferentiableAt (by simp)).hasMFDerivAt
  change Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (j ∘ e) x)
  rw [show mfderiv 𝓘(ℝ, F) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (j ∘ e) x = _ from h₂.mfderiv]
  exact j.injective.comp (hinj x)

variable {V ι : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι]

/-- **The index in terms of the last power sum.** Let `C` be a closed connected oriented manifold of
dimension `4k`, `k ≥ 1`, with the tangent bundle `T`, such that the power sums `s_i(T ⊗ ℂ)` in the
real cohomology vanish for `0 < i < 2k`. Then the index of `C` is
`2^{2k} (2^{2k-1} - 1) λ_k ⟨s_{2k}(T ⊗ ℂ), [C]⟩`. -/
theorem RealTangentModel.cupIndex_eq_of_powerSum_eq_zero {k d : ℕ} (hk : k ≠ 0)
    (h : 2 * k + 2 * k = d) (o : HomologicalOrientation C F d) (hF : finrank ℝ F = d)
    {T : ProjectionBundle C V}
    (R : haveI : IsManifold 𝓘(ℝ, F) 1 C := .of_le (n := ∞) (by simp); RealTangentModel 𝓘(ℝ, F) T)
    (b : OrthonormalBasis ι ℝ V) {r : ℕ} (hr : (T.complexify b).HasRank r)
    (h₀ : ∀ i, 0 < i → i < 2 * k → hr.powerSum ℝ i = 0) :
    (cupIndex h (topEval (k := ℝ) o hF) : ℝ) = 2 ^ (2 * k) * (2 ^ (2 * k - 1) - 1) *
      logSinhCoeff ℝ k * topEval (k := ℝ) o hF ((hr.evenPowerSum ℝ (2 * k)).val d) := by
  subst h
  obtain ⟨p⟩ : Nonempty C := inferInstance
  obtain rfl : r = finrank ℝ F := (hr p).symm.trans (by
    have : IsManifold 𝓘(ℝ, F) 1 C := .of_le (n := ∞) (by simp)
    exact R.hasRank.complexify b p)
  have : IsManifold 𝓘(ℝ, F) 1 C := .of_le (n := ∞) (by simp)
  have := b.toBasis.finiteDimensional_of_finite
  have := ChartedSpace.locallyPathConnectedSpace F C
  have : PathConnectedSpace C := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : ∀ q, FiniteDimensional ℝ (AbsH ℝ C q) := finiteDimensional_absH ℝ C F
  obtain ⟨n₀, hn₀⟩ := exists_isSmoothEmbedding_of_le (F := F) (C := C)
  let N := 2 * k + 2 * k + 2 * (n₀ + 2 * k + 1)
  obtain ⟨θ, hθ⟩ := hn₀ N (by omega)
  obtain ⟨T₀, R₀, hR₀⟩ := exists_realTangentModel 𝓘(ℝ, F) hθ.contMDiff
    (hθ.isImmersion.mfderiv_injective (by simp))
  have hmem (x) (v : TangentSpace 𝓘(ℝ, F) x) : mvfderiv 𝓘(ℝ, F) θ x v ∈ T₀.fiber x :=
    (R₀.mem_fiber x _).2 ⟨v, hR₀ x v⟩
  obtain ⟨ξ, ⟨M⟩, hξ⟩ := IndexClasses.exists_normalBundle_cupIndex_eq o hF (even_two_mul k)
    (by omega) hθ (finrank_euclideanSpace_fin) (k := n₀ + 2 * k) (by omega) T₀.compl.pr
    (fun x v ↦ by rw [T₀.compl_pr, T₀.mem_fiber.1 (hmem x v), sub_self]) fun x a ha ↦ by
      obtain ⟨u, hu⟩ := (R₀.mem_fiber x _).1 (T₀.pr_mem x a)
      have h₁ : inner ℝ (T₀.pr x a) (T₀.pr x a) = 0 := by
        rw [T₀.symm, T₀.idem, ← hu, hR₀]
        exact ha u
      rw [T₀.compl_pr, inner_self_eq_zero.1 h₁, sub_zero]
  -- the power sums of the tangent bundle and of the normal bundle
  let b₀ := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin N))
  have hT₀ := R₀.hasRank.complexify b₀
  have hν := R₀.hasRank.compl.complexify b₀
  have h₁ (i : ℕ) (hi : 0 < i) : hν.evenPowerSum ℝ i = -hr.evenPowerSum ℝ i := by
    have h₂ := ((R.comparison R₀).complexify b b₀).evenPowerSum_eq_of_id ℝ hr hT₀ i
    rw [h₂]
    refine eq_neg_of_add_eq_zero_right (hT₀.evenPowerSum_add_eq_zero ℝ hν (fun x w hw ↦ ?_) ?_ hi)
    · obtain ⟨h₃, h₄⟩ := (T₀.compl.mem_fiber_complexify b₀).1 hw
      exact Complexify.ext_parts b₀
        ((T₀.re_complexify_pr b₀ x w).trans ((T₀.mem_fiber_compl.1 h₃).trans (map_zero _).symm))
        ((T₀.im_complexify_pr b₀ x w).trans ((T₀.mem_fiber_compl.1 h₄).trans (map_zero _).symm))
    · have h₃ : finrank ℝ F ≤ finrank ℝ (EuclideanSpace ℝ (Fin N)) := by
        rw [hF, finrank_euclideanSpace_fin]
        omega
      rw [finrank_euclideanSpace (𝕜 := ℂ), Fintype.card_fin]
      omega
  have h₂ := IndexClasses.OrBundle.evenClass_cls_of_powerSum_eq_zero M b₀ hν hk fun i hi hik ↦ by
    have h₃ := h₀ i hi hik
    rw [ComplexProjectionBundle.HasRank.powerSum] at h₃ ⊢
    rw [h₁ i hi, map_neg]
    exact neg_eq_zero.2 h₃
  rw [h₁ _ (by omega), neg_smul_neg] at h₂
  have h₃ (e : ℕ) (he : e = 2 * k * 2) : ξ.cls e =
      ((ComplexProjectionBundle.thomScale ^ (2 * k))⁻¹ * (2 ^ (2 * k) * (2 ^ (2 * k - 1) - 1) *
        logSinhCoeff ℝ k)) • (hr.evenPowerSum ℝ (2 * k)).val e := by
    subst he
    exact (DirectSum.of_eq_same _ _).symm.trans (congrArg (fun y ↦ y.val (2 * k * 2)) h₂)
  rw [hξ, h₃ _ (by ring), map_smul, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel_left₀ (pow_ne_zero _ ComplexProjectionBundle.thomScale_ne_zero)]

/-- **The index of an almost framed manifold.** Let `C` be a closed connected oriented manifold of
dimension `4k`, `k ≥ 1`, with the tangent bundle `T`, and `P` an open subset with a stable framing,
such that `Hⁱ(C; ℝ) → Hⁱ(P; ℝ)` is injective for `0 < i < 4k`. Then the power sums `s_i(T ⊗ ℂ)` in
the real cohomology vanish for `0 < i < 2k`, and the index of `C` is
`2^{2k} (2^{2k-1} - 1) λ_k ⟨s_{2k}(T ⊗ ℂ), [C]⟩`, for the coefficient `λ_k` of `x^{2k}` in
`log (sinh(x/2) / (x/2))`. -/
theorem RealTangentModel.cupIndex_eq_powerSum {k d : ℕ} (hk : k ≠ 0)
    (h : 2 * k + 2 * k = d) (o : HomologicalOrientation C F d) (hF : finrank ℝ F = d)
    {T : ProjectionBundle C V}
    (R : haveI : IsManifold 𝓘(ℝ, F) 1 C := .of_le (n := ∞) (by simp); RealTangentModel 𝓘(ℝ, F) T)
    (b : OrthonormalBasis ι ℝ V) {r : ℕ} (hr : (T.complexify b).HasRank r)
    {P : Opens C} {F' W' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
    (hP : haveI : IsManifold 𝓘(ℝ, F) 1 P := .of_le (n := ∞) (by simp); HasFraming 𝓘(ℝ, F) P F' W')
    (hinj : ∀ i, 0 < i → i < d → Injective
      (absPull (k := ℝ) (⟨Subtype.val, continuous_subtype_val⟩ : C(P, C)) i)) :
    (∀ i, 0 < i → i < 2 * k → hr.powerSum ℝ i = 0) ∧
      (cupIndex h (topEval (k := ℝ) o hF) : ℝ) = 2 ^ (2 * k) * (2 ^ (2 * k - 1) - 1) *
        logSinhCoeff ℝ k * topEval (k := ℝ) o hF ((hr.evenPowerSum ℝ (2 * k)).val d) := by
  have := b.toBasis.finiteDimensional_of_finite
  have h₀ (i : ℕ) (hi : 0 < i) (hik : i < 2 * k) : hr.powerSum ℝ i = 0 :=
    R.powerSum_eq_zero_of_framing ℝ hP b hr hi (hinj (2 * i) (by omega) (by omega))
  exact ⟨h₀, R.cupIndex_eq_of_powerSum_eq_zero hk h o hF b hr h₀⟩

/-- The power sums of a complex tangent model are those of `T ⊗ ℂ`, for each real tangent model
`T`. -/
theorem StageTangent.TangentModel.evenPowerSum_eq (K : Type) [CommRing K] [FiniteDimensional ℝ V]
    {H M : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [MulAction Circle M] {n : ℕ}
    {E : StageTangent.CircleBundle M n}
    (S : haveI : IsManifold I 1 M := .of_le (n := ∞) (by simp); StageTangent.TangentModel I E)
    {T : ProjectionBundle M V}
    (R : haveI : IsManifold I 1 M := .of_le (n := ∞) (by simp); RealTangentModel I T)
    (b : OrthonormalBasis ι ℝ V) {r r' : ℕ} (hr : (T.complexify b).HasRank r)
    (hE : E.bundle.HasRank r') {i : ℕ} (hi : 0 < i) :
    hE.evenPowerSum K i = hr.evenPowerSum K i := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have h₀ := StageTangent.hasRank_trivial_fin (M := M) 0
  have h₁ := (R.hasRank.complexify b).evenPowerSum_congr K hr i
  let φ := StageTangent.complexifyFiberMap (m := 0) b S.map.continuous S.isLinearMap
    (fun x a b ↦ S.eq_zero_of_add) S.map_mem (s := fun x ↦ (R.toTangent x).prod 0)
    (R := T) (fun x v hv h ↦ by
      have h₂ : R.toTangent x v = 0 := congrArg Prod.fst h
      rw [← T.mem_fiber.1 hv, ← R.map_toTangent, h₂]
      exact (R.isLinearMap x).map_zero) (fun w ↦ R.continuous_toTangent w)
    fun w ↦ continuous_const
  rw [← h₁, φ.evenPowerSum_eq_of_id K (R.hasRank.complexify b) (S.hasRank.sum h₀),
    S.hasRank.evenPowerSum_sum K h₀, h₀.evenPowerSum_eq_zero K (fun i hi ↦
      ComplexProjectionBundle.chernClass_trivial K h₀ (by simp) hi) hi, add_zero]
  exact hE.evenPowerSum_congr K S.hasRank i

/-- **The index of an almost framed manifold**, for the power sums of the bundle `E` of a complex
tangent model of `C`. -/
theorem StageTangent.TangentModel.cupIndex_eq_powerSum [MulAction Circle C] {k d n : ℕ}
    (hk : k ≠ 0) (h : 2 * k + 2 * k = d) (o : HomologicalOrientation C F d)
    (hF : finrank ℝ F = d) {E : StageTangent.CircleBundle C n}
    (S : haveI : IsManifold 𝓘(ℝ, F) 1 C := .of_le (n := ∞) (by simp);
      StageTangent.TangentModel 𝓘(ℝ, F) E) {r : ℕ} (hE : E.bundle.HasRank r)
    {P : Opens C} {F' W' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
    (hP : haveI : IsManifold 𝓘(ℝ, F) 1 P := .of_le (n := ∞) (by simp); HasFraming 𝓘(ℝ, F) P F' W')
    (hinj : ∀ i, 0 < i → i < d → Injective
      (absPull (k := ℝ) (⟨Subtype.val, continuous_subtype_val⟩ : C(P, C)) i)) :
    (∀ i, 0 < i → i < 2 * k → hE.powerSum ℝ i = 0) ∧
      (cupIndex h (topEval (k := ℝ) o hF) : ℝ) = 2 ^ (2 * k) * (2 ^ (2 * k - 1) - 1) *
        logSinhCoeff ℝ k * topEval (k := ℝ) o hF ((hE.evenPowerSum ℝ (2 * k)).val d) := by
  obtain ⟨n₀, hn₀⟩ := exists_isSmoothEmbedding_of_le (F := F) (C := C)
  obtain ⟨θ, hθ⟩ := hn₀ n₀ le_rfl
  obtain ⟨T, R, -⟩ := exists_realTangentModel 𝓘(ℝ, F) hθ.contMDiff
    (hθ.isImmersion.mfderiv_injective (by simp))
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n₀))
  have hr : (T.complexify b).HasRank (finrank ℝ F) := by
    have : IsManifold 𝓘(ℝ, F) 1 C := .of_le (n := ∞) (by simp)
    exact R.hasRank.complexify b
  obtain ⟨h₁, h₂⟩ := R.cupIndex_eq_powerSum hk h o hF b hr hP hinj
  rw [← S.evenPowerSum_eq ℝ R b hr hE (by omega : 0 < 2 * k)] at h₂
  refine ⟨fun i hi hik ↦ ?_, h₂⟩
  rw [ComplexProjectionBundle.HasRank.powerSum, S.evenPowerSum_eq ℝ R b hr hE hi]
  exact h₁ i hi hik

end Index

end TopComb
