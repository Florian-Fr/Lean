module

public import TopComb.CliffordClasses.LineClasses

/-!
# Clifford modules over a point

* `CliffordBundle.comap`: a Clifford bundle for `ν'` gives one for each bundle `ν` with a fibrewise
  isometric map `ν → ν'`;
* `CliffordBundle.symbol_comap`: its class is the pullback along the map of the sphere bundles;
* `CliffordBundle.exists_isClass_point`: **every real vector space of dimension `2m > 0` has a
  complex Clifford module with a normalized class**.
-/

@[expose] public section

noncomputable section

open Matrix Module PowerSeries CategoryTheory

attribute [local instance] InnerProductSpace.complexToReal

namespace TopComb.CliffordBundle

open KTheory ProjectionBundle

section Comap

variable {B V V' : Type} [TopologicalSpace B] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] {ν : ProjectionBundle B V}
  {ν' : ProjectionBundle B V'} {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι]

/-- **The Clifford bundle for `ν`** with the multiplication `c(φ v)`, for a linear map `φ` that is
isometric on the fibres. -/
def comap (H : CliffordBundle 𝕜 ν' ι) (φ : V →L[ℝ] V')
    (h : ∀ x v, ‖ν'.pr x (φ v)‖ = ‖ν.pr x v‖) : CliffordBundle 𝕜 ν ι where
  pr := H.pr
  gr := H.gr
  cl x := H.cl x ∘ₗ φ.toLinearMap
  continuous_pr := H.continuous_pr
  continuous_gr := H.continuous_gr
  continuous_cl := H.continuous_cl.comp (continuous_fst.prodMk (φ.continuous.comp continuous_snd))
  pr_conjTranspose := H.pr_conjTranspose
  gr_conjTranspose := H.gr_conjTranspose
  cl_conjTranspose _ _ := H.cl_conjTranspose _ _
  pr_mul_pr := H.pr_mul_pr
  gr_mul_gr := H.gr_mul_gr
  pr_mul_gr := H.pr_mul_gr
  pr_mul_cl _ _ := H.pr_mul_cl _ _
  gr_mul_cl _ _ := H.gr_mul_cl _ _
  cl_mul_self x v := (H.cl_mul_self x (φ v)).trans (by rw [h])

variable {φ : V →L[ℝ] V'} (h : ∀ x v, ‖ν'.pr x (φ v)‖ = ‖ν.pr x v‖)
  (h' : ∀ x v, ν.pr x v = v → ν'.pr x (φ v) = φ v)

include h h' in
theorem comap_pos (z : ν.Cap) : 0 < z.ht ^ 2 + ‖φ z.fst‖ ^ 2 := by
  rw [← h' _ _ z.pr_fst, h, z.pr_fst, add_comm, z.norm_sq]
  exact one_pos

/-- The map `S(ν ⊕ ℝ) → S(ν' ⊕ ℝ)`, `(v, s) ↦ (φ v, s)`. -/
def capMap : C(ν.Cap, ν'.Cap) :=
  Cap.lift (Cap.toBase ν) (.comp ⟨φ, φ.continuous⟩ ⟨Cap.fst, Cap.continuous_fst⟩)
    ⟨Cap.ht, Cap.continuous_ht⟩ (fun z ↦ h' _ _ z.pr_fst) (comap_pos h h')

include h h' in
theorem capMap_len (z : ν.Cap) : Cap.len (φ z.fst) z.ht = 1 :=
  Cap.len_eq_one (by rw [← h' _ _ z.pr_fst, h, z.pr_fst, z.norm_sq])

theorem fst_capMap (z : ν.Cap) : (capMap h h' z).fst = φ z.fst := by
  change (Cap.len (φ z.fst) z.ht)⁻¹ • φ z.fst = _
  rw [capMap_len h h', inv_one, one_smul]

theorem ht_capMap (z : ν.Cap) : (capMap h h' z).ht = z.ht := by
  change (Cap.len (φ z.fst) z.ht)⁻¹ * z.ht = _
  rw [capMap_len h h', inv_one, one_mul]

/-- The class of `σ` for the bundle `ν` is the pullback of the class for `ν'`. -/
theorem symbol_comap [CompactSpace B] [FiniteDimensional ℝ V] [DecidableEq ι]
    (H : CliffordBundle ℂ ν' ι) : (H.comap φ h).symbol = pull (capMap h h') H.symbol := by
  have hp (z : ν.Cap) : 0 < z.ht ^ 2 + ‖ν'.pr z.pt (φ z.fst)‖ ^ 2 := by
    rw [h' _ _ z.pr_fst]
    exact comap_pos h h' z
  have h₁ : (H.comap φ h).capFamily = H.oddFamily (Cap.toBase ν)
      (.comp ⟨φ, φ.continuous⟩ ⟨Cap.fst, Cap.continuous_fst⟩) ⟨Cap.ht, Cap.continuous_ht⟩ hp := by
    unfold capFamily oddFamily
    congr 1
    exact funext fun z ↦ (congrArg (· ^ 2) (h z.pt z.fst)).symm
  rw [symbol, h₁]
  exact H.toK_oddFamily (fun z ↦ h' _ _ z.pr_fst) (comap_pos h h') hp

end Comap

section Point

variable {K : Type} [Field K] [CharZero K] {V V' : Type} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
  {ν : ProjectionBundle PUnit V} {ν' : ProjectionBundle PUnit V'} {ι : Type} [Fintype ι]
  [DecidableEq ι]

/-- The identification of `S(ν ⊕ ℝ)` with its pullback along a map of the point. -/
def pointMap (ν : ProjectionBundle PUnit V) (b : PUnit) :
    C(ν.Cap, (ν.pullback (.const PUnit b)).Cap) :=
  ⟨fun z ↦ .of z.pt z.vec z.vec_mem z.norm_vec,
    Sph.continuous_iff.2 ⟨Sph.continuous_pt, Sph.continuous_vec⟩⟩

omit [CharZero K] in
/-- A class whose restriction to the fibre is zero is zero. -/
theorem eq_zero_of_evenPull_pullMap {u : EvenCohomology K (TopCat.of ν.Cap)} (b : PUnit)
    (h : evenPull (Cap.pullMap (.const PUnit b)) u = 0) : u = 0 := by
  have hj : (Cap.pullMap (.const PUnit b)).comp (pointMap ν b) = .id ν.Cap := rfl
  have h₁ := congrArg (evenPull (pointMap ν b)) h
  rw [evenPull_evenPull, hj, map_zero] at h₁
  exact (evenMap_id u).symm.trans h₁

/-- The normalized class for an isometric vector space. -/
theorem IsClass.comap {m : ℕ} [ConnectedSpace ν.Cap] [ConnectedSpace ν'.Cap]
    [FiniteDimensional ℝ V] {H : CliffordBundle ℂ ν' ι}
    {A : (EvenCohomology K (TopCat.of PUnit))⟦X⟧} (hH : IsClass H m A) {φ : V →L[ℝ] V'}
    (h : ∀ x v, ‖ν'.pr x (φ v)‖ = ‖ν.pr x v‖) (h' : ∀ x v, ν.pr x v = v → ν'.pr x (φ v) = φ v)
    {φ' : V' →L[ℝ] V} (k : ∀ x v, ‖ν.pr x (φ' v)‖ = ‖ν'.pr x v‖)
    (k' : ∀ x v, ν'.pr x v = v → ν.pr x (φ' v) = φ' v)
    (hs : ∀ x w, ν'.pr x w = w → φ (φ' w) = w) : IsClass (H.comap φ h) m A := by
  have hc : (capMap h h').comp (capMap k k') = .id _ := ContinuousMap.ext fun z ↦
    Cap.ext rfl (by
      change (capMap h h' _).fst = z.fst
      rw [fst_capMap, fst_capMap, hs _ _ z.pr_fst]) (by
      change (capMap h h' _).ht = z.ht
      rw [ht_capMap, ht_capMap])
  obtain ⟨hA, u, hu, hc'⟩ := hH
  refine ⟨hA, evenPull (capMap h h') u, ⟨?_, ?_, fun b hb ↦ ?_⟩, ?_⟩
  · obtain ⟨a, rfl⟩ := hu.homogeneous
    exact ⟨_, (evenMap_evenClass _ _ a).symm⟩
  · have h₁ : (capMap h h').comp (Cap.south ν) = Cap.south ν' := ContinuousMap.ext fun z ↦
      Cap.ext rfl (by
        change (capMap h h' _).fst = _
        rw [fst_capMap, Cap.fst_south, Cap.fst_south, map_zero]) (by
        change (capMap h h' _).ht = _
        rw [ht_capMap, Cap.ht_south, Cap.ht_south])
    rw [evenPull_evenPull, h₁, hu.south]
  · have h₁ := congrArg (evenPull (capMap k k')) (eq_zero_of_evenPull_pullMap b hb)
    rw [evenPull_evenPull, hc, map_zero] at h₁
    have h₂ : u = 0 := (evenMap_id u).symm.trans h₁
    exact hu.fibre b (by rw [h₂, map_zero])
  · rw [symbol_comap h h', chernCharacter_pull, hc', classProduct, classProduct, map_mul, map_mul,
      map_pow, PowerSeries.map_X, PowerSeries.map_C, seriesPull_seriesPull]
    rfl

/-- There are Clifford modules with normalized classes in all even dimensions. -/
theorem exists_isClass_model (K : Type) [Field K] [CharZero K] (m : ℕ) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
      (_ : FiniteDimensional ℝ W) (η : ProjectionBundle PUnit W) (_ : ConnectedSpace η.Cap)
      (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (H : CliffordBundle ℂ η ι)
      (A : (EvenCohomology K (TopCat.of PUnit))⟦X⟧), η.HasRank (2 * (m + 1)) ∧
        IsClass H (m + 1) A := by
  have hL : (ComplexProjectionBundle.trivial PUnit ℂ).HasRank 1 := by
    have := ComplexProjectionBundle.hasRank_trivial (X := PUnit) (V := ℂ)
    rwa [finrank_self] at this
  have := hL.connectedSpace_cap one_pos
  let b := stdOrthonormalBasis ℂ ℂ
  have h₁ := isClass_lineModule (K := K) b _ hL
  have : FiniteDimensional ℝ ℂ := .complexToReal ℂ
  induction m with
  | zero => exact ⟨ℂ, _, _, this, _, ‹_›, _, _, inferInstance, _, _, hL.realify, h₁⟩
  | succ m ih =>
    obtain ⟨W, _, _, _, η, _, ι, _, _, H, A, hη, hA⟩ := ih
    have hr : (η.sum (ComplexProjectionBundle.trivial PUnit ℂ).realify).HasRank
        (2 * (m + 1 + 1)) := by
      have := hη.sum hL.realify
      rwa [← mul_add] at this
    have : ConnectedSpace (η.sum (ComplexProjectionBundle.trivial PUnit ℂ).realify).Cap :=
      ProjectionBundle.HasRank.connectedSpace_cap (r := 2 * (m + 1) + 1) hr
    exact ⟨_, _, _, inferInstance, _, this, _, _, inferInstance, _, _, hr,
      (H.tensorIso (lineModule b _ hL)).isClass hη m.succ_pos hL.realify one_pos hr hA h₁⟩

/-- **Every real vector space of dimension `2m > 0` has a complex Clifford module with a normalized
class.** -/
theorem exists_isClass_point (K : Type) [Field K] [CharZero K] [FiniteDimensional ℝ V] {m : ℕ}
    (hm : 0 < m) (hν : ν.HasRank (2 * m)) [ConnectedSpace ν.Cap] :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (H : CliffordBundle ℂ ν ι)
      (A : (EvenCohomology K (TopCat.of PUnit))⟦X⟧), IsClass H m A := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨W, _, _, _, η, _, ι, _, _, H, A, hη, hA⟩ := exists_isClass_model K m
  let F := ν.fiber PUnit.unit
  let F' := η.fiber PUnit.unit
  let e : F ≃ₗᵢ[ℝ] F' := (stdOrthonormalBasis ℝ F).equiv (stdOrthonormalBasis ℝ F')
    (finCongr ((hν _).trans (hη _).symm))
  let r : V →L[ℝ] F := (ν.pr PUnit.unit).codRestrict F (ν.pr_mem _)
  let r' : W →L[ℝ] F' := (η.pr PUnit.unit).codRestrict F' (η.pr_mem _)
  let φ : V →L[ℝ] W := F'.subtypeL ∘L e.toContinuousLinearEquiv.toContinuousLinearMap ∘L r
  let φ' : W →L[ℝ] V := F.subtypeL ∘L e.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L r'
  have h₁ (v : V) : η.pr PUnit.unit (φ v) = φ v := η.mem_fiber.1 (e (r v)).2
  have h₂ (w : W) : ν.pr PUnit.unit (φ' w) = φ' w := ν.mem_fiber.1 (e.symm (r' w)).2
  have h₃ (v : V) : ‖η.pr PUnit.unit (φ v)‖ = ‖ν.pr PUnit.unit v‖ := by
    rw [h₁]
    exact e.norm_map (r v)
  have h₄ (w : W) : ‖ν.pr PUnit.unit (φ' w)‖ = ‖η.pr PUnit.unit w‖ := by
    rw [h₂]
    exact e.symm.norm_map (r' w)
  have h₅ (w : W) (hw : η.pr PUnit.unit w = w) : φ (φ' w) = w := by
    have h₆ : r (φ' w) = e.symm (r' w) := Subtype.ext (h₂ w)
    change ((e (r (φ' w)) : F') : W) = w
    rw [h₆, e.apply_symm_apply]
    exact hw
  exact ⟨ι, _, _, _, A, hA.comap (φ := φ) (φ' := φ') (fun _ ↦ h₃) (fun _ v _ ↦ h₁ v)
    (fun _ ↦ h₄) (fun _ w _ ↦ h₂ w) fun _ ↦ h₅⟩

end Point

end TopComb.CliffordBundle
