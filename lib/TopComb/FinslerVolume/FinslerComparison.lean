module

public import TopComb.FinslerVolume.FinslerFunctional
public import TopComb.FinslerVolume.BallVolumes
import TauCeti.Geometry.Manifold.ChartedSpace
import TopComb.MetricVolume.VolumeFunctional

/-!
# Finsler volume functionals and volumes of norms

Local Finsler volume functionals (`IsFinslerVolume`, `IsLocalFinslerVolume`) correspond to volumes
of norms on `ℝⁿ` (`IsNormVolume`).

## Main results

* `isFinslerVolume_volume`, `isLocalFinslerVolume_volume`, `normVolumeOf_volume`: every volume of
  norms `ν` defines a local Finsler volume functional, and `ν` is its volume of norms.
* `IsFinslerVolume.le_mul`: an inequality `ν ≤ K ν'` between the volumes of norms of two local
  Finsler volume functionals implies `V ≤ K V'` on all Finsler manifolds.
* `IsFinslerVolume.eq_volume`: a local Finsler volume functional is determined by its volume of
  norms. In local parametrizations it is the integral of `ν(Φₓ)`
  (`IsFinslerVolume.apply_image`).
* `IsFinslerVolume.le_sqrt_pow_mul`: any two local Finsler volume functionals differ at most by the
  factor `n^{n/2}`.

For the uniqueness, the norms near a point `x` are compared in a chart with the norm `Φₓ`, up to a
factor `c > 1`. So on small sets `V` is `ν(Φₓ)` times Lebesgue measure in the chart, up to the
factor `cⁿ`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Sections 5.5.3 and 5.5.4
-/

@[expose] public section

open Bundle Manifold MeasureTheory Set Filter Module TauCeti TopologicalSpace
open scoped ENNReal NNReal Manifold Topology ContDiff

namespace TopComb.FinslerVolume

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

open FinslerSpace

variable {n : ℕ} {V V' : ∀ M : FinslerSpace n, Measure M} {ν : Seminorm ℝ (𝔼 n) → ℝ}

/-! ### The functional of a volume of norms -/

/-- The differentials of a diffeomorphism are injective. -/
theorem injective_mfderiv_diffeomorph {M N : FinslerSpace n} (f : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N) (x : M) :
    Function.Injective (mfderiv (𝓡 n) (𝓡 n) f x) := by
  have h1 := f.contMDiff.mdifferentiable (by simp) x
  have h2 := f.symm.contMDiff.mdifferentiable (by simp) (f x)
  have h3 := mfderiv_comp x h2 h1
  have h4 : (f.symm ∘ f : M → M) = id := funext f.symm_apply_apply
  intro v w hvw
  have h5 (u : TangentSpace (𝓡 n) x) :
      (mfderiv (𝓡 n) (𝓡 n) f.symm (f x) (mfderiv (𝓡 n) (𝓡 n) f x u) : 𝔼 n) = u := by
    have h6 : (mfderiv (𝓡 n) (𝓡 n) (f.symm ∘ f) x u : 𝔼 n) = u := by
      rw [h4, mfderiv_id]
      rfl
    exact (DFunLike.congr_fun h3 u).symm.trans h6
  exact (h5 v).symm.trans ((congrArg (mfderiv (𝓡 n) (𝓡 n) f.symm (f x)) hvw).trans (h5 w))

/-- The functional defined by a volume of norms, on a normed space. -/
theorem volume_normed (hν : IsNormVolume ν) {p : Seminorm ℝ (𝔼 n)} (hp : IsDefinite p)
    {s : Set (𝔼 n)} (hs : MeasurableSet s) :
    (normed p hp).finsler.volume ν s = ENNReal.ofReal (ν p) * MeasureTheory.volume s := by
  have h1 (x : 𝔼 n) : mfderiv (𝓡 n) (𝓡 n) (id : 𝔼 n → normed p hp) x =
      ContinuousLinearMap.id ℝ (𝔼 n) := mfderiv_id (I := 𝓡 n) (M := 𝔼 n)
  have h2 (x : 𝔼 n) : (normed p hp).finsler.read (id : 𝔼 n → normed p hp) x = p := by
    ext v
    exact congrArg (fun T : 𝔼 n →L[ℝ] 𝔼 n ↦ p (T v)) (h1 x)
  have h4 (x : 𝔼 n) : Function.Injective
      (mfderiv (𝓡 n) (𝓡 n) (id : 𝔼 n → normed p hp) x : 𝔼 n →L[ℝ] 𝔼 n) := by
    rw [h1]
    exact Function.injective_id
  have h3 := (normed p hp).finsler.volume_image hν (φ := (id : 𝔼 n → normed p hp)) hs
    Function.injective_id.injOn (fun x _ ↦ mdifferentiableAt_id (I := 𝓡 n) (M := 𝔼 n))
    fun x _ ↦ h4 x
  simp only [h2, setLIntegral_const] at h3
  rw [← h3]
  exact congrArg _ (image_id s).symm

/-- **A volume of norms defines a Finsler volume functional.** -/
theorem isFinslerVolume_volume (hν : IsNormVolume ν) :
    IsFinslerVolume fun M : FinslerSpace n ↦ M.finsler.volume ν where
  euclidean s hs := by
    refine (volume_normed hν (IsDefinite.normSeminorm (𝔼 n)) hs).trans ?_
    rw [hν.euclidean, ENNReal.ofReal_one, one_mul]
  mono {M N} f hf s hs := by
    have hd := f.contMDiff.mdifferentiable (by simp)
    exact M.finsler.volume_image_le hν N.finsler hd f.toHomeomorph.measurableEmbedding
      (injective_mfderiv_diffeomorph f)
      (fun x v ↦ M.finsler.norm_mfderiv_le N.finsler (hd x) (hf x) v) hs

/-- The functional defined by a volume of norms is local. -/
theorem isLocalFinslerVolume_volume (hν : IsNormVolume ν) :
    IsLocalFinslerVolume fun M : FinslerSpace n ↦ M.finsler.volume ν := by
  intro M U s hs
  let f : M.openSubset U → M := Subtype.val
  have hd : MDifferentiable (𝓡 n) (𝓡 n) f :=
    (contMDiff_subtype_val (I := 𝓡 n) (U := U) (n := 1)).mdifferentiable one_ne_zero
  have hf : Topology.IsOpenEmbedding f := U.isOpen.isOpenEmbedding_subtypeVal
  have hemb : MeasurableEmbedding f := hf.measurableEmbedding
  have hinj (x : M.openSubset U) : Function.Injective (mfderiv (𝓡 n) (𝓡 n) f x) :=
    TauCeti.Manifold.mfderiv_subtype_val_injective (I := 𝓡 n) (U := U) x
  exact ((M.openSubset U).finsler.le_volume_image hν M.finsler hd hemb hinj
    (fun x v ↦ le_rfl) hs).antisymm
    ((M.openSubset U).finsler.volume_image_le hν M.finsler hd hemb hinj (fun x v ↦ le_rfl) hs)

/-- The volume of norms of the functional defined by `ν` is `ν`. -/
theorem normVolumeOf_volume (hν : IsNormVolume ν) {p : Seminorm ℝ (𝔼 n)} (hp : IsDefinite p) :
    normVolumeOf (fun M : FinslerSpace n ↦ M.finsler.volume ν) p = ν p := by
  rw [normVolumeOf, dite_eq_left hp, volume_normed hν hp (measurableSet_unitCube n),
    volume_unitCube, mul_one, ENNReal.toReal_ofReal (hν.pos hp).le]

/-! ### Comparison in charts -/

/-- A diffeomorphism whose differentials do not decrease norms does not decrease volumes. -/
theorem IsFinslerVolume.mono_of_le_norm (hV : IsFinslerVolume V) {M N : FinslerSpace n}
    (f : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N)
    (hf : ∀ x v, M.finsler.norm x v ≤ N.finsler.norm (f x) (mfderiv (𝓡 n) (𝓡 n) f x v))
    {s : Set M} (hs : MeasurableSet s) : V M s ≤ V N (f '' s) := by
  have hfs : MeasurableSet (f '' s) := f.toHomeomorph.measurableEmbedding.measurableSet_image.2 hs
  have h1 := hV.mono_of_norm f.symm (fun y w ↦ ?_) hfs
  · have h2 : f.symm '' (f '' s) = s := f.toEquiv.symm_image_image s
    rwa [h2] at h1
  · refine (hf _ _).trans_eq ?_
    have h3 := mfderiv_comp y (f.contMDiff.mdifferentiable (by simp) (f.symm y))
      (f.symm.contMDiff.mdifferentiable (by simp) y)
    have h4 : (f ∘ f.symm : N → N) = id := funext f.apply_symm_apply
    have h5 : (mfderiv (𝓡 n) (𝓡 n) (f ∘ f.symm) y w : 𝔼 n) = w := by
      rw [h4, mfderiv_id]
      rfl
    exact congrArg₂ (fun (x : N) (v : 𝔼 n) ↦ N.finsler.norm x v) (f.apply_symm_apply y)
      ((DFunLike.congr_fun h3 w).symm.trans h5)

section PartialDiffeo

variable {M : FinslerSpace n} {q : Seminorm ℝ (𝔼 n)} (hq : IsDefinite q)
  (Θ : PartialDiffeomorph (𝓡 n) (𝓡 n) M (𝔼 n) ∞)

/-- A partial diffeomorphism from a Finsler manifold to a normed space, as a diffeomorphism of open
subsets. -/
noncomputable def sourceTarget :
    M.openSubset ⟨Θ.source, Θ.open_source⟩ ≃ₘ⟮𝓡 n, 𝓡 n⟯
      (normed q hq).openSubset ⟨Θ.target, Θ.open_target⟩ :=
  Θ.toDiffeomorphSourceTarget

theorem norm_openSubset (U : Opens M) (x : M.openSubset U) (v : TangentSpace (𝓡 n) x) :
    (M.openSubset U).finsler.norm x v = M.finsler.norm (Subtype.val x)
      (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x v) := rfl

theorem norm_mfderiv_sourceTarget (x : M.openSubset ⟨Θ.source, Θ.open_source⟩)
    (v : TangentSpace (𝓡 n) x) :
    ((normed q hq).openSubset ⟨Θ.target, Θ.open_target⟩).finsler.norm (sourceTarget hq Θ x)
      (mfderiv (𝓡 n) (𝓡 n) (sourceTarget hq Θ) x v) =
      q (mfderiv (𝓡 n) (𝓡 n) Θ (Subtype.val x)
        (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : (⟨Θ.source, Θ.open_source⟩ : Opens M) → M) x v)) := by
  let U : Opens M := ⟨Θ.source, Θ.open_source⟩
  let W : Opens (𝔼 n) := ⟨Θ.target, Θ.open_target⟩
  let θ : U ≃ₘ⟮𝓡 n, 𝓡 n⟯ W := Θ.toDiffeomorphSourceTarget
  let y : U := x
  have hcomp : (Subtype.val : W → 𝔼 n) ∘ θ = Θ ∘ (Subtype.val : U → M) :=
    funext Θ.toDiffeomorphSourceTarget_apply_coe
  have h1 := mfderiv_comp y ((contMDiff_subtype_val (n := 1) (θ y)).mdifferentiableAt one_ne_zero)
    (θ.contMDiff.mdifferentiable (by simp) y)
  have h2 := mfderiv_comp y (Θ.mdifferentiableAt (by simp) y.2)
    ((contMDiff_subtype_val (I := 𝓡 n) (n := 1) y).mdifferentiableAt one_ne_zero)
  have h3 : mfderiv (𝓡 n) (𝓡 n) ((Subtype.val : W → 𝔼 n) ∘ θ) y =
      mfderiv (𝓡 n) (𝓡 n) (Θ ∘ (Subtype.val : U → M)) y := by rw [hcomp]
  exact congrArg q ((DFunLike.congr_fun h1 v).symm.trans
    ((DFunLike.congr_fun h3 v).trans (DFunLike.congr_fun h2 v)))

/-- Volumes of a set in a Finsler manifold and of its image in a normed space, as volumes in open
subsets. -/
theorem exists_preimage_of_isFinslerVolume (hV : IsFinslerVolume V) (hloc : IsLocalFinslerVolume V)
    {s : Set M} (hs : MeasurableSet s) (hsource : s ⊆ Θ.source) :
    ∃ t : Set (M.openSubset ⟨Θ.source, Θ.open_source⟩), MeasurableSet t ∧
      V (M.openSubset ⟨Θ.source, Θ.open_source⟩) t = V M s ∧
      V ((normed q hq).openSubset ⟨Θ.target, Θ.open_target⟩) (sourceTarget hq Θ '' t) =
        ENNReal.ofReal (normVolumeOf V q) * MeasureTheory.volume (Θ '' s) := by
  let θ := sourceTarget hq Θ
  let W : Opens (normed q hq) := ⟨Θ.target, Θ.open_target⟩
  let U : Opens M := ⟨Θ.source, Θ.open_source⟩
  let t : Set (M.openSubset U) := Subtype.val ⁻¹' s
  have ht : MeasurableSet t := MetricVolume.RiemannianSpace.measurableSet_borel_preimage
    (continuous_subtype_val : Continuous (Subtype.val : U → M)) hs
  have htval : Subtype.val '' t = s :=
    Subset.antisymm (image_preimage_subset _ _) fun x hx ↦ ⟨⟨x, hsource hx⟩, hx, rfl⟩
  have hθt : MeasurableSet (α := (normed q hq).openSubset W) (θ '' t) :=
    θ.toHomeomorph.measurableEmbedding.measurableSet_image.2 ht
  have hθval : (Subtype.val : (normed q hq).openSubset W → 𝔼 n) '' (θ '' t) = Θ '' s := by
    refine (image_image _ _ _).trans ((image_congr fun x _ ↦
      Θ.toDiffeomorphSourceTarget_apply_coe x).trans ?_)
    exact (image_image Θ (Subtype.val : U → M) t).symm.trans (congrArg (Θ '' ·) htval)
  refine ⟨t, ht, ?_, ?_⟩
  · rw [hloc M U t ht]
    exact congrArg (V M) htval
  · rw [hloc (normed q hq) W _ hθt]
    have h := MetricVolume.RiemannianSpace.measurableSet_borel_image
      W.isOpen.isOpenEmbedding_subtypeVal hθt
    refine (hV.apply_normedSpace hq ?_).trans (congrArg _ (congrArg _ hθval))
    exact (borel_euclideanSpace_eq n).ge _ h

include hq

/-- If the norms of a Finsler manifold are at most the norm `q`, read in a partial diffeomorphism to
`ℝⁿ`, then volumes are at most `ν(q)` times the Lebesgue measure of the image. -/
theorem IsFinslerVolume.le_volume_image (hV : IsFinslerVolume V) (hloc : IsLocalFinslerVolume V)
    (h : ∀ x ∈ Θ.source, ∀ v : TangentSpace (𝓡 n) x,
      M.finsler.norm x v ≤ q (mfderiv (𝓡 n) (𝓡 n) Θ x v))
    {s : Set M} (hs : MeasurableSet s) (hsource : s ⊆ Θ.source) :
    V M s ≤ ENNReal.ofReal (normVolumeOf V q) * MeasureTheory.volume (Θ '' s) := by
  obtain ⟨t, ht, h1, h2⟩ := exists_preimage_of_isFinslerVolume hq Θ hV hloc hs hsource
  rw [← h1, ← h2]
  refine hV.mono_of_le_norm (sourceTarget hq Θ) (fun x v ↦ ?_) ht
  rw [norm_mfderiv_sourceTarget, norm_openSubset]
  exact h _ x.2 _

/-- If the norms of a Finsler manifold are at least the norm `q`, read in a partial diffeomorphism
to `ℝⁿ`, then volumes are at least `ν(q)` times the Lebesgue measure of the image. -/
theorem IsFinslerVolume.volume_image_le (hV : IsFinslerVolume V) (hloc : IsLocalFinslerVolume V)
    (h : ∀ x ∈ Θ.source, ∀ v : TangentSpace (𝓡 n) x,
      q (mfderiv (𝓡 n) (𝓡 n) Θ x v) ≤ M.finsler.norm x v)
    {s : Set M} (hs : MeasurableSet s) (hsource : s ⊆ Θ.source) :
    ENNReal.ofReal (normVolumeOf V q) * MeasureTheory.volume (Θ '' s) ≤ V M s := by
  obtain ⟨t, ht, h1, h2⟩ := exists_preimage_of_isFinslerVolume hq Θ hV hloc hs hsource
  rw [← h1, ← h2]
  refine hV.mono_of_norm (sourceTarget hq Θ) (fun x v ↦ ?_) ht
  rw [norm_mfderiv_sourceTarget, norm_openSubset]
  exact h _ x.2 _

end PartialDiffeo

/-- The preferred chart at `p`, as a partial diffeomorphism. -/
noncomputable def chartDiffeomorph (M : FinslerSpace n) (p : M) :
    PartialDiffeomorph (𝓡 n) (𝓡 n) M (𝔼 n) ∞ where
  __ := (chartAt (𝔼 n) p).toPartialEquiv
  open_source := (chartAt (𝔼 n) p).open_source
  open_target := (chartAt (𝔼 n) p).open_target
  contMDiffOn_toFun := contMDiffOn_chart (I := 𝓡 n)
  contMDiffOn_invFun := contMDiffOn_chart_symm (I := 𝓡 n)

/-- Near every point `p` a local Finsler volume functional is, up to a factor close to one, the
Lebesgue measure in a chart multiplied by the volume of the norm at `p`. -/
theorem exists_isFinslerVolume_bounds (M : FinslerSpace n) (p : M) {c : ℝ≥0} (hc : 1 < c) :
    ∃ U ∈ 𝓝 p, ∃ q : Seminorm ℝ (𝔼 n), IsDefinite q ∧ ∀ V : ∀ M : FinslerSpace n, Measure M,
      IsFinslerVolume V → IsLocalFinslerVolume V → ∀ s ⊆ U, MeasurableSet s →
        V M s ≤ (c : ℝ≥0∞) ^ n * (ENNReal.ofReal (normVolumeOf V q) *
          MeasureTheory.volume (chartAt (𝔼 n) p '' s)) ∧
        ENNReal.ofReal (normVolumeOf V q) * MeasureTheory.volume (chartAt (𝔼 n) p '' s) ≤
          (c : ℝ≥0∞) ^ n * V M s := by
  have hc' : (1 : ℝ) < c := hc
  have hc0 : 0 < c := one_pos.trans hc
  set ψ := chartAt (𝔼 n) p with hψ
  have hp : p ∈ ψ.source := mem_chart_source (𝔼 n) p
  have hpt : ψ p ∈ ψ.target := ψ.map_source hp
  set q := M.finsler.read ψ.symm (ψ p) with hqdef
  have hq : IsDefinite q := M.finsler.isDefinite_read
    (FinslerStructure.injective_mfderiv_chartAt_symm p hpt)
  have hU0 := (ψ.continuousAt hp).preimage_mem_nhds
    ((M.finsler.isFinsler_read_chartAt_symm p).eventually_le_mul ψ.open_target hpt hc')
  obtain ⟨U, hUsub, hUo, hpU⟩ := mem_nhds_iff.1 (inter_mem (ψ.open_source.mem_nhds hp) hU0)
  let Θ := (chartDiffeomorph M p).restrOpen U hUo
  have hΘs : Θ.source = U := by
    rw [PartialDiffeomorph.restrOpen_source]
    exact inter_eq_right.2 fun x hx ↦ (hUsub hx).1
  have hΘ : (Θ : M → 𝔼 n) = ψ := PartialDiffeomorph.coe_restrOpen _ _
  have hread {x : M} (hx : x ∈ U) (v : TangentSpace (𝓡 n) x) :
      M.finsler.read ψ.symm (ψ x) (mfderiv (𝓡 n) (𝓡 n) ψ x v) = M.finsler.norm x v :=
    M.finsler.read_chartAt_symm_mfderiv (hUsub hx).1 v
  refine ⟨U, hUo.mem_nhds hpU, q, hq, fun V hV hloc s hs hsm ↦ ?_⟩
  have hν := hV.isNormVolume_normVolumeOf
  have hdef {a : ℝ≥0} (ha : 0 < a) : IsDefinite (a • q) := fun v hv ↦ by
    have h1 : (a : ℝ) * q v = 0 := hv
    exact hq v ((mul_eq_zero.1 h1).resolve_left (by exact_mod_cast ha.ne'))
  have hpow (a : ℝ≥0) (ha : 0 < a) : ENNReal.ofReal (normVolumeOf V (a • q)) =
      (a : ℝ≥0∞) ^ n * ENNReal.ofReal (normVolumeOf V q) := by
    rw [hν.smul hq ha, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_coe_nnreal]
  constructor
  · have h := hV.le_volume_image (hdef hc0) Θ hloc (fun x hx v ↦ ?_) hsm (hs.trans hΘs.ge)
    · rwa [hpow c hc0, hΘ, mul_assoc] at h
    · rw [hΘs] at hx
      rw [← hread hx v, hΘ]
      exact ((hUsub hx).2 _).1
  · have h := hV.volume_image_le (hdef (inv_pos.2 hc0)) Θ hloc (fun x hx v ↦ ?_) hsm
      (hs.trans hΘs.ge)
    · rw [hpow _ (inv_pos.2 hc0), hΘ, mul_assoc] at h
      calc _ = (c : ℝ≥0∞) ^ n * (((c⁻¹ : ℝ≥0) : ℝ≥0∞) ^ n *
            (ENNReal.ofReal (normVolumeOf V q) * MeasureTheory.volume (ψ '' s))) := by
            rw [← mul_assoc, ← mul_pow, ← ENNReal.coe_mul, mul_inv_cancel₀ hc0.ne',
              ENNReal.coe_one, one_pow, one_mul]
        _ ≤ _ := by gcongr
    · rw [hΘs] at hx
      rw [← hread hx v, hΘ]
      change ((c⁻¹ : ℝ≥0) : ℝ) * _ ≤ _
      rw [NNReal.coe_inv, inv_mul_le_iff₀ (by exact_mod_cast hc0)]
      exact ((hUsub hx).2 _).2

/-- **Comparison of Finsler volume functionals.** An inequality between the volumes of norms of two
local Finsler volume functionals holds for the functionals on all Finsler manifolds. -/
theorem IsFinslerVolume.le_mul (hV : IsFinslerVolume V) (hloc : IsLocalFinslerVolume V)
    (hV' : IsFinslerVolume V') (hloc' : IsLocalFinslerVolume V') {K : ℝ≥0}
    (h : ∀ q : Seminorm ℝ (𝔼 n), IsDefinite q → normVolumeOf V q ≤ K * normVolumeOf V' q)
    (M : FinslerSpace n) : V M ≤ K • V' M := by
  refine MetricVolume.measure_le_of_locally_le_pow (2 * n) fun c hc p ↦ ?_
  obtain ⟨U, hU, q, hq, hb⟩ := exists_isFinslerVolume_bounds M p hc
  refine ⟨U, hU, fun s hs hsm ↦ ?_⟩
  have h1 : ENNReal.ofReal (normVolumeOf V q) ≤ K * ENNReal.ofReal (normVolumeOf V' q) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (h q hq)
  calc V M s ≤ (c : ℝ≥0∞) ^ n * (ENNReal.ofReal (normVolumeOf V q) *
        MeasureTheory.volume (chartAt (𝔼 n) p '' s)) := (hb V hV hloc s hs hsm).1
    _ ≤ (c : ℝ≥0∞) ^ n * (K * ENNReal.ofReal (normVolumeOf V' q) *
        MeasureTheory.volume (chartAt (𝔼 n) p '' s)) := by gcongr
    _ = (c : ℝ≥0∞) ^ n * K * (ENNReal.ofReal (normVolumeOf V' q) *
        MeasureTheory.volume (chartAt (𝔼 n) p '' s)) := by ring
    _ ≤ (c : ℝ≥0∞) ^ n * K * ((c : ℝ≥0∞) ^ n * V' M s) := by
        exact mul_le_mul_right (hb V' hV' hloc' s hs hsm).2 _
    _ = (c : ℝ≥0∞) ^ (2 * n) * (K * V' M s) := by ring

/-- **A local Finsler volume functional is determined by its volume of norms** (D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Proposition 5.5.11). -/
theorem IsFinslerVolume.eq_volume (hV : IsFinslerVolume V) (hloc : IsLocalFinslerVolume V)
    (M : FinslerSpace n) : V M = M.finsler.volume (normVolumeOf V) := by
  have hν := hV.isNormVolume_normVolumeOf
  have h1 := hV.le_mul hloc (isFinslerVolume_volume hν) (isLocalFinslerVolume_volume hν) (K := 1)
    (fun q hq ↦ by rw [normVolumeOf_volume hν hq, NNReal.coe_one, one_mul]) M
  have h2 := (isFinslerVolume_volume hν).le_mul (isLocalFinslerVolume_volume hν) hV hloc (K := 1)
    (fun q hq ↦ by rw [normVolumeOf_volume hν hq, NNReal.coe_one, one_mul]) M
  rw [one_smul] at h1 h2
  exact h1.antisymm h2

/-- **The general form of a Finsler volume.** In a local parametrization `φ` a local Finsler volume
functional is the integral of `ν(Φ ∘ dφₓ)`, where `ν` is its volume of norms (D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Proposition 5.5.11). -/
theorem IsFinslerVolume.apply_image (hV : IsFinslerVolume V) (hloc : IsLocalFinslerVolume V)
    (M : FinslerSpace n) {φ : 𝔼 n → M} {s : Set (𝔼 n)} (hs : MeasurableSet s) (hinj : InjOn φ s)
    (hφ : ∀ x ∈ s, MDifferentiableAt (𝓡 n) (𝓡 n) φ x)
    (hd : ∀ x ∈ s, Function.Injective (mfderiv (𝓡 n) (𝓡 n) φ x)) :
    V M (φ '' s) = ∫⁻ x in s, ENNReal.ofReal (normVolumeOf V (M.finsler.read φ x)) := by
  rw [hV.eq_volume hloc M]
  exact M.finsler.volume_image hV.isNormVolume_normVolumeOf hs hinj hφ hd

/-- **Two Finsler volumes differ at most by a factor that depends only on the dimension.** For local
Finsler volume functionals of dimension `n` the factor is `n^{n/2}` (compare D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 5.5.18, where the factor is
`n^{3n/2}`). -/
theorem IsFinslerVolume.le_sqrt_pow_mul (hV : IsFinslerVolume V) (hloc : IsLocalFinslerVolume V)
    (hV' : IsFinslerVolume V') (hloc' : IsLocalFinslerVolume V') (M : FinslerSpace n) (s : Set M) :
    V M s ≤ ENNReal.ofReal (√n ^ n) * V' M s := by
  have h := hV.le_mul hloc hV' hloc' (K := (√n ^ n).toNNReal) (fun q hq ↦ by
    rw [Real.coe_toNNReal _ (by positivity)]
    exact hV.isNormVolume_normVolumeOf.le_sqrt_pow_mul hV'.isNormVolume_normVolumeOf hq) M s
  exact h

end TopComb.FinslerVolume
