module

public import TopComb.TransformationGroups.SmoothSpecial.CollarIsotopiesFlow
public import TopComb.TransformationGroups.SmoothSpecial.CollarIsotopiesInverse
public import TopComb.TransformationGroups.SmoothTubes.Isotopy
public import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Isotopies of collars lift to isotopies of invariant tubes

Let `φ : M → X` be the smooth orbit map of a special `G`-manifold, and let `F_t : ℝ₊ × B → X` be a
smooth family of diffeomorphisms onto open subsets of `X` that is constant on `0 × B`. The lifts of
the motion `F` form a flow on the open set of the points `(t, p)` with `φ(p) ∈ F_t(ℝ₊ × B)`. Hence
an invariant tube of `M` that covers `F_0` is the start of an isotopy of invariant tubes that covers
`F` (G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972, Theorem
VI.6.1, p. 328).

* `TopComb.collarDomain`: the points `(t, p)` with `φ(p) ∈ F_t(ℝ₊ × B)`;
* `TopComb.IsCollarMotion.exists_isInvariantTube_lift`: the isotopy of invariant tubes;
* `TopComb.IsCollarIsotopy.exists_isInvariantTube_lift`: the same for an isotopy of collars over a
  set of times, after a change of the time;
* `TopComb.IsCollarIsotopy.exists_isInvariantTube_lift_Icc`: isotopies over `[0, 1]` that are
  constant near `0` and near `1`.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Manifold Topology Module Filter Bundle TopologicalSpace

open scoped ContDiff Manifold

namespace TopComb

variable {m : ℕ} {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin m)) HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
  {F : ℝ × (ℝ × B) → X} {F' : ℝ × X → ℝ × B}
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup I ∞ G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]
  {φ : M → X}

/-- The points `(t, p)` of `ℝ × M` with `φ(p) ∈ F_t(ℝ₊ × B)`. -/
def collarDomain (hF : IsOpen (collarTrace F)) (hφ : Continuous φ) : Opens (ℝ × M) :=
  ⟨(fun u ↦ (u.1, φ u.2)) ⁻¹' collarTrace F, hF.preimage (by fun_prop)⟩

/-- The action `g (t, p) = (t, g p)`. It is a definition, to be used as a local instance. -/
@[reducible]
def collarDomainAction (hF : IsOpen (collarTrace F)) (hφ : Continuous φ)
    (hφG : ∀ (g : G) p, φ (g • p) = φ p) : MulAction G (collarDomain hF hφ) where
  smul g u := ⟨(u.1.1, g • u.1.2), by
    change (_, φ (g • u.1.2)) ∈ collarTrace F
    rw [hφG]
    exact u.2⟩
  one_smul u := Subtype.ext (Prod.ext rfl (one_smul G u.1.2))
  mul_smul g h u := Subtype.ext (Prod.ext rfl (mul_smul g h u.1.2))

omit [LieGroup I ∞ G] [TopologicalSpace B] in
theorem contMDiffSMul_collarDomain (hF : IsOpen (collarTrace F)) (hφ : Continuous φ)
    (hφG : ∀ (g : G) p, φ (g • p) = φ p) :
    letI := collarDomainAction hF hφ hφG
    ContMDiffSMul I (𝓘(ℝ, ℝ).prod IM) ∞ G (collarDomain hF hφ) := by
  let _ := collarDomainAction hF hφ hφG
  refine ⟨(TauCeti.ContMDiff.subtypeVal_comp_iff _ _).1 ?_⟩
  have h1 : ContMDiff (I.prod (𝓘(ℝ, ℝ).prod IM)) (𝓘(ℝ, ℝ).prod IM) ∞
      (fun q : G × collarDomain hF hφ ↦ q.2.1) := contMDiff_subtype_val.comp contMDiff_snd
  exact (contMDiff_fst.comp h1).prodMk ((contMDiff_smul (I := I) (I' := IM) (n := ∞)).comp
    (contMDiff_fst.prodMk (contMDiff_snd.comp h1)))

/-- A smooth function that is the identity on `[0, 1]` and has values in a given neighborhood. -/
theorem exists_contDiff_eqOn_Icc {J : Set ℝ} (hJ : IsOpen J) (h01 : Icc 0 1 ⊆ J) :
    ∃ ν : ℝ → ℝ, ContDiff ℝ ∞ ν ∧ (∀ t, ν t ∈ J) ∧ ∀ t ∈ Icc (0 : ℝ) 1, ν t = t := by
  have hI : Icc (0 : ℝ) 1 = Metric.closedBall (1 / 2) (1 / 2) := by
    rw [Real.closedBall_eq_Icc]
    norm_num
  obtain ⟨δ, hδ, hδJ⟩ := isCompact_Icc.exists_thickening_subset_open hJ h01
  rw [hI, thickening_closedBall hδ (by norm_num)] at hδJ
  let ψ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2, δ + 1 / 2, by norm_num, by linarith⟩
  refine ⟨fun t ↦ 1 / 2 + ψ t * (t - 1 / 2), contDiff_const.add
    (ψ.contDiff.mul (contDiff_id.sub contDiff_const)), fun t ↦ hδJ ?_, fun t ht ↦ ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg ψ.nonneg]
    by_cases ht : dist t (1 / 2) < δ + 1 / 2
    · rw [Real.dist_eq] at ht
      exact (mul_le_of_le_one_left (abs_nonneg _) ψ.le_one).trans_lt ht
    · rw [ψ.zero_of_le_dist (not_lt.1 ht), zero_mul]
      linarith
  · beta_reduce
    rw [ψ.one_of_mem_closedBall (hI ▸ ht), one_mul, add_sub_cancel]

/-- A smooth function `ℝ → [0, 1]` that is `0` near `0`, `1` near `1`, and the identity in
between. -/
theorem exists_contDiff_eqOn_middle {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    ∃ ν : ℝ → ℝ, ContDiff ℝ ∞ ν ∧ (∀ t, ν t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t, t ≤ ε / 2 → ν t = 0) ∧ (∀ t, 1 - ε / 2 ≤ t → ν t = 1) ∧ (∀ t, t < ε → ν t < ε) ∧
      (∀ t, 1 - ε < t → 1 - ε < ν t) ∧ ∀ t, ε ≤ t → t ≤ 1 - ε → ν t = t := by
  let g : ℝ → ℝ := fun t ↦ t * Real.smoothTransition ((2 * t - ε) / ε)
  have hg : ContDiff ℝ ∞ g := contDiff_id.mul (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const ε))
  have hg0 (t : ℝ) (ht : t ≤ ε / 2) : g t = 0 := by
    simp only [g]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le),
      mul_zero]
  have hg1 (t : ℝ) (ht : ε ≤ t) : g t = t := by
    simp only [g]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hε).2 (by linarith)), mul_one]
  have hgn (t : ℝ) : 0 ≤ g t := by
    rcases le_total t (ε / 2) with ht | ht
    · rw [hg0 t ht]
    · exact mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)
  have hgt (t : ℝ) (ht : 0 ≤ t) : g t ≤ t :=
    mul_le_of_le_one_right ht (Real.smoothTransition.le_one _)
  have hgε (t : ℝ) (ht : t < ε) : g t < ε := by
    rcases le_total 0 t with h | h
    · exact (hgt t h).trans_lt ht
    · rwa [hg0 t (by linarith)]
  -- The function is `g(t)` for `t ≤ 1 - ε`, and `1 - g(1 - t)` for `t ≥ ε`.
  have h1 (t : ℝ) (ht : t ≤ 1 - ε) : g t + (1 - t) - g (1 - t) = g t := by
    rw [hg1 (1 - t) (by linarith), add_sub_cancel_right]
  have h2 (t : ℝ) (ht : ε ≤ t) : g t + (1 - t) - g (1 - t) = 1 - g (1 - t) := by
    rw [hg1 t ht, add_sub_cancel]
  refine ⟨fun t ↦ g t + (1 - t) - g (1 - t), (hg.add (contDiff_const.sub contDiff_id)).sub
    (hg.comp (contDiff_const.sub contDiff_id)), fun t ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_,
    fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ht' ↦ (h1 t ht').trans (hg1 t ht)⟩ <;> beta_reduce
  · rcases le_total t (1 / 2) with ht | ht
    · rw [h1 t (by linarith)]
      refine ⟨hgn t, ?_⟩
      rcases le_total 0 t with h | h
      · linarith [hgt t h]
      · linarith [hg0 t (by linarith)]
    · rw [h2 t (by linarith)]
      refine ⟨?_, by linarith [hgn (1 - t)]⟩
      rcases le_total 0 (1 - t) with h | h
      · linarith [hgt (1 - t) h]
      · linarith [hg0 (1 - t) (by linarith)]
  · rw [h1 t (by linarith), hg0 t ht]
  · rw [h2 t (by linarith), hg0 (1 - t) (by linarith), sub_zero]
  · rw [h1 t (by linarith)]
    exact hgε t ht
  · rw [h2 t (by linarith)]
    linarith [hgε (1 - t) (by linarith)]

namespace IsCollarMotion

/-- **Local motions over a motion of a collar**, from local lifts. -/
theorem hasLocalMotions (h : IsCollarMotion IB F F') (hφ : Continuous φ)
    (hl : ∀ u ∈ collarDomain h.isOpen hφ, HasLocalLift F F' IM φ u) :
    HasLocalMotions (𝓘(ℝ, ℝ).prod IM) (fun u : collarDomain h.isOpen hφ ↦ u.1.1)
      (fun u ↦ F' (u.1.1, φ u.1.2)) (fun u ↦ u.1.2) {u | (F' (u.1.1, φ u.1.2)).1 = 0} := by
  classical
  intro u₀
  obtain ⟨O, hO, hu₀, l, hlO, hl⟩ := hl u₀.1 u₀.2
  let j : collarDomain h.isOpen hφ × ℝ → (ℝ × M) × ℝ := fun z ↦ (z.1.1, z.2)
  have hj : ContMDiff ((𝓘(ℝ, ℝ).prod IM).prod 𝓘(ℝ, ℝ)) ((𝓘(ℝ, ℝ).prod IM).prod 𝓘(ℝ, ℝ)) ∞ j :=
    (contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd
  let L : collarDomain h.isOpen hφ → ℝ → collarDomain h.isOpen hφ := fun u r ↦
    if hu : (u.1.1 + r, l (u.1, r)) ∈ collarDomain h.isOpen hφ then ⟨_, hu⟩ else u
  have hmem (u : collarDomain h.isOpen hφ) (r : ℝ) (hur : (u.1, r) ∈ O) :
      (u.1.1 + r, l (u.1, r)) ∈ collarDomain h.isOpen hφ := by
    change (u.1.1 + r, φ (l (u.1, r))) ∈ collarTrace F
    rw [(hl _ _ hur).2.1]
    exact ⟨(u.1.1 + r, F' (u.1.1, φ u.1.2)), h.inv_nonneg u.2, rfl⟩
  have hL (u : collarDomain h.isOpen hφ) (r : ℝ) (hur : (u.1, r) ∈ O) :
      (L u r).1 = (u.1.1 + r, l (u.1, r)) := by
    simp only [L]
    rw [dite_eq_left (hmem u r hur)]
  refine ⟨j ⁻¹' O, hO.preimage hj.continuous, hu₀, L, ?_, fun u r hur ↦ ?_⟩
  · refine (TauCeti.ContMDiffOn.subtypeVal_comp_iff _ _ _).1 ?_
    refine ContMDiffOn.congr 
      (f := fun z : collarDomain h.isOpen hφ × ℝ ↦ (z.1.1.1 + z.2, l (j z))) ?_ fun z hz ↦ hL _ _ hz
    exact ((contMDiff_fst.comp (contMDiff_fst.comp hj)).add contMDiff_snd).contMDiffOn.prodMk
      (hlO.comp hj.contMDiffOn fun z hz ↦ hz)
  · obtain ⟨h0, h1, h2⟩ := hl u.1 r hur
    refine ⟨?_, ?_, ?_, fun hu ↦ ?_⟩
    · have h3 : (u.1.1 + 0, l (u.1, 0)) = u.1 := Prod.ext (add_zero _) h0
      have h4 : (u.1.1 + 0, l (u.1, 0)) ∈ collarDomain h.isOpen hφ := h3.symm ▸ u.2
      simp only [L]
      rw [dite_eq_left h4]
      exact Subtype.ext h3
    · exact congrArg Prod.fst (hL u r hur)
    · beta_reduce
      rw [hL u r hur]
      change F' (u.1.1 + r, φ (l (u.1, r))) = _
      rw [h1]
      exact h.left_inv (u.1.1 + r, F' (u.1.1, φ u.1.2)) (h.inv_nonneg u.2)
    · beta_reduce
      rw [hL u r hur]
      exact h2 hu

variable [FiniteDimensional ℝ EG] [T2Space G] [I.Boundaryless] [CompactSpace G] [T2Space M]
  [FiniteDimensional ℝ EM] [IM.Boundaryless] [IsManifold IM ∞ M] [SecondCountableTopology M]
  [IsManifold (𝓡∂ (m + 1)) ∞ X] [IB.Boundaryless] [IsManifold IB ∞ B]

include I in
/-- **The lift of a motion of a collar**: the maps `Θ_t` lift `F_{r + t} ∘ F_r⁻¹`. -/
theorem exists_flow (h : IsCollarMotion IB F F') (hM : IsSpecialManifold I G IM M m)
    (hφ : IsSmoothOrbitMap G IM (𝓡∂ (m + 1)) φ) :
    ∃ Θ : ℝ × collarDomain h.isOpen hφ.continuous → collarDomain h.isOpen hφ.continuous,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod IM)) (𝓘(ℝ, ℝ).prod IM) ∞ Θ ∧
      (∀ u, Θ (0, u) = u) ∧ (∀ t u, Θ (-t, Θ (t, u)) = u) ∧
      (∀ t (g : G) u u', u'.1 = (u.1.1, g • u.1.2) →
        (Θ (t, u')).1 = ((Θ (t, u)).1.1, g • (Θ (t, u)).1.2)) ∧
      (∀ t u, (Θ (t, u)).1.1 = u.1.1 + t) ∧
      (∀ t u, F' ((Θ (t, u)).1.1, φ (Θ (t, u)).1.2) = F' (u.1.1, φ u.1.2)) ∧
      ∀ t u, (F' (u.1.1, φ u.1.2)).1 = 0 → (Θ (t, u)).1.2 = u.1.2 := by
  have hφc := hφ.continuous
  let N := collarDomain h.isOpen hφc
  let _ : MulAction G N := collarDomainAction h.isOpen hφc hφ.map_smul
  have : ContMDiffSMul I (𝓘(ℝ, ℝ).prod IM) ∞ G N :=
    contMDiffSMul_collarDomain h.isOpen hφc hφ.map_smul
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional IM
  have : LocallyCompactSpace N := N.isOpen.locallyCompactSpace
  have hval : ContMDiff (𝓘(ℝ, ℝ).prod IM) (𝓘(ℝ, ℝ).prod IM) ∞ (Subtype.val : N → ℝ × M) :=
    contMDiff_subtype_val
  have hΨ : ContMDiff (𝓘(ℝ, ℝ).prod IM) (𝓘(ℝ, ℝ).prod IB) ∞
      (fun u : N ↦ F' (u.1.1, φ u.1.2)) := by
    refine h.smooth_inv.comp_contMDiff ?_ fun u ↦ u.2
    exact (contMDiff_fst.comp hval).prodMk (hφ.contMDiff.comp (contMDiff_snd.comp hval))
  -- The orbit map is proper, so the points over a compact set of times are compact.
  have hproper : IsProperMap φ := by
    have hk : Setoid.ker φ = orbitRel G M := Setoid.ext fun a b ↦ hφ.eq_iff a b
    have h1 : IsProperMap (Quotient.mk (Setoid.ker φ)) := hk ▸ isProperMap_orbitRel_mk
    let c : C(M, X) := ⟨φ, hφc⟩
    exact (Homeomorph.isProperMap (IsQuotientMap.homeomorph (f := c)
      hφ.isOpenQuotientMap.isQuotientMap)).comp h1
  have hK (c : ℝ × B) (a b : ℝ) : IsCompact ((fun u : N ↦ F' (u.1.1, φ u.1.2)) ⁻¹' {c} ∩
      (fun u : N ↦ u.1.1) ⁻¹' Icc a b) := by
    rw [Subtype.isCompact_iff]
    by_cases hc : 0 ≤ c.1
    · have h1 : IsCompact ((fun t : ℝ ↦ (t, F (t, c))) '' Icc a b) := by
        refine isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk ?_)
        exact h.smooth.continuousOn.comp (by fun_prop) fun t _ ↦ hc
      convert (isProperMap_id.prodMap hproper).isCompact_preimage h1 using 1
      ext ⟨t, p⟩
      constructor
      · rintro ⟨u, ⟨hu, hu'⟩, hup⟩
        obtain rfl : u.1.1 = t := congrArg Prod.fst hup
        obtain rfl : u.1.2 = p := congrArg Prod.snd hup
        refine ⟨u.1.1, hu', Prod.ext rfl ?_⟩
        rw [← (show F' (u.1.1, φ u.1.2) = c from hu)]
        exact h.right_inv u.2
      · rintro ⟨t', ht, htp⟩
        obtain rfl : t' = t := congrArg Prod.fst htp
        have h2 : F (t', c) = φ p := congrArg Prod.snd htp
        refine ⟨⟨(t', p), ⟨(t', c), hc, Prod.ext rfl h2⟩⟩, ⟨?_, ht⟩, rfl⟩
        change F' (t', φ p) = c
        rw [← h2]
        exact h.left_inv (t', c) hc
    · convert isCompact_empty
      refine eq_empty_of_forall_notMem fun u hu ↦ ?_
      obtain ⟨u, ⟨hu, -⟩, -⟩ := hu
      refine hc ?_
      rw [← (show F' (u.1.1, φ u.1.2) = c from hu)]
      exact h.inv_nonneg u.2
  obtain ⟨Θ, h1, h2, h3, h4, h5, h6, h7⟩ :=
    (h.hasLocalMotions hφc fun u hu ↦ h.hasLocalLift hM hφ hu).exists_equivariant_flow (I := I)
      (G := G) (contMDiff_fst.comp hval) hΨ (contMDiff_snd.comp hval) (fun g u ↦ rfl)
      (fun g u ↦ congrArg (fun x ↦ F' (u.1.1, x)) (hφ.map_smul g u.1.2)) (fun g u ↦ rfl)
      (fun u u' huu' hu ↦ (congrArg Prod.fst huu').symm.trans hu) hK
  refine ⟨Θ, h1, h2, h3, fun t g u u' hu ↦ ?_, h5, h6, fun t u hu ↦ h7 t u hu⟩
  obtain rfl : u' = g • u := Subtype.ext hu
  exact congrArg Subtype.val (h4 t g u)

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [MulAction G A]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ξ : A → Type*} [TopologicalSpace (TotalSpace V ξ)]
  [∀ x, TopologicalSpace (ξ x)] [∀ x, AddCommGroup (ξ x)] [∀ x, Module ℝ (ξ x)]
  [FiberBundle V ξ] [MulAction G (TotalSpace V ξ)]

omit [MulAction G A] [(x : A) → Module ℝ (ξ x)] in
include I in
/-- **Isotopies of collars lift to isotopies of invariant tubes** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem VI.6.1, p. 328). Let `τ : E(ξ) → M` be an open invariant tube of
`f : A → M` that covers `F_0`: `φ(τ(v)) = F_0(c(v))` for a map `c : E(ξ) → ℝ₊ × B` with values in
`0 × B` on the zero section. Then there is a smooth family of open invariant tubes `T_t` of `f` with
`T_0 = τ` and `φ(T_t(v)) = F_t(c(v))`. -/
theorem exists_isInvariantTube_lift (h : IsCollarMotion IB F F')
    (hM : IsSpecialManifold I G IM M m) (hφ : IsSmoothOrbitMap G IM (𝓡∂ (m + 1)) φ)
    {f : A → M} {τ : TotalSpace V ξ → M} (hτ : IsInvariantTube G IA IM f τ)
    {c : TotalSpace V ξ → ℝ × B} (hc : ∀ v, 0 ≤ (c v).1) (hc0 : ∀ a, (c ⟨a, 0⟩).1 = 0)
    (hcτ : ∀ v, φ (τ v) = F (0, c v)) :
    ∃ T : ℝ × TotalSpace V ξ → M,
      ContMDiff (𝓘(ℝ, ℝ).prod (IA.prod 𝓘(ℝ, V))) IM ∞ T ∧
      (∀ t, IsInvariantTube G IA IM f fun v ↦ T (t, v)) ∧ (∀ v, T (0, v) = τ v) ∧
      ∀ t v, φ (T (t, v)) = F (t, c v) := by
  classical
  obtain ⟨Θ, hΘ, hΘ0, hΘn, hΘG, hΘt, hΘF, hΘs⟩ := h.exists_flow hM hφ
  let N := collarDomain h.isOpen hφ.continuous
  have hmem (v : TotalSpace V ξ) : ((0 : ℝ), τ v) ∈ N := ⟨(0, c v), hc v, by simp only [hcτ]⟩
  have hF'τ (v : TotalSpace V ξ) : F' (0, φ (τ v)) = c v := by
    rw [hcτ]
    exact h.left_inv (0, c v) (hc v)
  have hval : ContMDiff (𝓘(ℝ, ℝ).prod IM) IM ∞ (fun u : N ↦ u.1.2) :=
    contMDiff_snd.comp contMDiff_subtype_val
  let T : ℝ × TotalSpace V ξ → M := fun q ↦ (Θ (q.1, ⟨(0, τ q.2), hmem q.2⟩)).1.2
  have hTe (t : ℝ) (v : TotalSpace V ξ) :
      (Θ (t, ⟨(0, τ v), hmem v⟩)).1 = (t, T (t, v)) :=
    Prod.ext ((hΘt t _).trans (zero_add t)) rfl
  have hT : ContMDiff (𝓘(ℝ, ℝ).prod (IA.prod 𝓘(ℝ, V))) IM ∞ T := by
    refine hval.comp (hΘ.comp (contMDiff_fst.prodMk
      ((TauCeti.ContMDiff.subtypeVal_comp_iff N _).1 ?_)))
    exact contMDiff_const.prodMk (hτ.contMDiff.comp contMDiff_snd)
  -- The maps `Θ_t` give diffeomorphisms between open subsets of `M`.
  have hdiffeo (t : ℝ) (v : TotalSpace V ξ) : ∃ g : M → M, IsLocalDiffeomorphAt IM IM ∞ g (τ v) ∧
      ∀ v', g (τ v') = T (t, v') := by
    let e : ℝ → M → N := fun a p ↦ if hp : (a, p) ∈ N then ⟨(a, p), hp⟩ else ⟨(0, τ v), hmem v⟩
    have he (a : ℝ) (p : M) (hp : (a, p) ∈ N) : (e a p).1 = (a, p) := by
      simp only [e]
      rw [dite_eq_left hp]
    have hes (a : ℝ) : ContMDiffOn IM (𝓘(ℝ, ℝ).prod IM) ∞ (e a) {p | (a, p) ∈ N} := by
      refine (TauCeti.ContMDiffOn.subtypeVal_comp_iff N _ _).1 ?_
      exact (contMDiff_const.prodMk contMDiff_id).contMDiffOn.congr fun p hp ↦ he a p hp
    have hopen (a : ℝ) : IsOpen {p | (a, p) ∈ N} := N.isOpen.preimage (by fun_prop)
    have hsm (r a : ℝ) : ContMDiffOn IM IM ∞ (fun p ↦ (Θ (r, e a p)).1.2) {p | (a, p) ∈ N} :=
      (hval.comp hΘ).comp_contMDiffOn (contMDiffOn_const.prodMk (hes a))
    have hΘe (r a : ℝ) (p : M) (hp : (a, p) ∈ N) :
        (Θ (r, e a p)).1 = (a + r, (Θ (r, e a p)).1.2) :=
      Prod.ext (by rw [hΘt, he a p hp]) rfl
    have hinv (r a b : ℝ) (hab : a + r = b) (p : M) (hp : (a, p) ∈ N) :
        (b, (Θ (r, e a p)).1.2) ∈ N ∧ (Θ (-r, e b (Θ (r, e a p)).1.2)).1.2 = p := by
      subst hab
      have h1 : (a + r, (Θ (r, e a p)).1.2) ∈ N := hΘe r a p hp ▸ (Θ (r, e a p)).2
      have h2 : e (a + r) (Θ (r, e a p)).1.2 = Θ (r, e a p) :=
        Subtype.ext ((he _ _ h1).trans (hΘe r a p hp).symm)
      rw [h2, hΘn, he a p hp]
      exact ⟨h1, rfl⟩
    let Φ : PartialDiffeomorph IM IM M M ∞ := ⟨⟨fun p ↦ (Θ (t, e 0 p)).1.2,
      fun p ↦ (Θ (-t, e t p)).1.2, {p | ((0 : ℝ), p) ∈ N}, {p | (t, p) ∈ N},
      fun p hp ↦ (hinv t 0 t (zero_add t) p hp).1,
      fun p hp ↦ (hinv (-t) t 0 (add_neg_cancel t) p hp).1,
      fun p hp ↦ (hinv t 0 t (zero_add t) p hp).2, fun p hp ↦ by
        have h1 := (hinv (-t) t 0 (add_neg_cancel t) p hp).2
        rwa [neg_neg] at h1⟩, hopen 0, hopen t, hsm t 0, hsm (-t) t⟩
    refine ⟨Φ, Φ.isLocalDiffeomorphAt (hx := hmem v), fun v' ↦ ?_⟩
    change (Θ (t, e 0 (τ v'))).1.2 = _
    rw [show e 0 (τ v') = ⟨(0, τ v'), hmem v'⟩ from Subtype.ext (he 0 _ (hmem v'))]
  refine ⟨T, hT, fun t ↦ ⟨fun v ↦ ?_, fun v v' hv ↦ ?_, fun g v ↦ ?_, fun a ↦ ?_⟩, fun v ↦ ?_,
    fun t v ↦ ?_⟩
  · obtain ⟨g, hg, hgT⟩ := hdiffeo t v
    exact (funext hgT : g ∘ τ = fun v ↦ T (t, v)) ▸ (hτ.isLocalDiffeomorph v).comp (hg := hg)
  · refine hτ.injective ?_
    have h1 : Θ (t, ⟨(0, τ v), hmem v⟩) = Θ (t, ⟨(0, τ v'), hmem v'⟩) :=
      Subtype.ext ((hTe t v).trans ((congrArg (Prod.mk t) hv).trans (hTe t v').symm))
    have h2 := congrArg (fun u ↦ (Θ (-t, u)).1.2) h1
    simpa only [hΘn] using h2
  · exact congrArg Prod.snd (hΘG t g ⟨(0, τ v), hmem v⟩ ⟨(0, τ (g • v)), hmem _⟩
      (Prod.ext rfl (hτ.map_smul g v)))
  · refine (hΘs t _ ?_).trans (hτ.map_zero a)
    change (F' (0, φ (τ ⟨a, 0⟩))).1 = 0
    rw [hF'τ, hc0]
  · exact congrArg (fun u : N ↦ u.1.2) (hΘ0 _)
  · have h1 := hΘF t ⟨(0, τ v), hmem v⟩
    rw [hTe] at h1
    have h2 : (t, φ (T (t, v))) ∈ collarTrace F := by
      have h3 := (Θ (t, ⟨(0, τ v), hmem v⟩)).2
      rw [hTe] at h3
      exact h3
    rw [← h.right_inv h2]
    exact congrArg (fun x ↦ F (t, x)) (h1.trans (hF'τ v))

omit [MulAction G A] [(x : A) → Module ℝ (ξ x)] in
include I in
/-- **Isotopies of collars lift to isotopies of invariant tubes**, with a change of the time. Let
`F_t`, `t ∈ J`, be an isotopy of collars, let `ν : ℝ → J` be smooth, and let the invariant tube `τ`
cover `F_{ν(0)}`. Then there are invariant tubes `T_t` with `T_0 = τ` that cover `F_{ν(t)}` and
depend smoothly on `t`. -/
theorem _root_.TopComb.IsCollarIsotopy.exists_isInvariantTube_lift {J : Set ℝ}
    (h : IsCollarIsotopy IB J F)
    (hM : IsSpecialManifold I G IM M m) (hφ : IsSmoothOrbitMap G IM (𝓡∂ (m + 1)) φ)
    {f : A → M} {τ : TotalSpace V ξ → M} (hτ : IsInvariantTube G IA IM f τ)
    {c : TotalSpace V ξ → ℝ × B} (hc : ∀ v, 0 ≤ (c v).1) (hc0 : ∀ a, (c ⟨a, 0⟩).1 = 0)
    {ν : ℝ → ℝ} (hν : ContDiff ℝ ∞ ν) (hνJ : ∀ t, ν t ∈ J) (hcτ : ∀ v, φ (τ v) = F (ν 0, c v)) :
    ∃ T : ℝ × TotalSpace V ξ → M,
      ContMDiff (𝓘(ℝ, ℝ).prod (IA.prod 𝓘(ℝ, V))) IM ∞ T ∧
      (∀ t, IsInvariantTube G IA IM f fun v ↦ T (t, v)) ∧ (∀ v, T (0, v) = τ v) ∧
      ∀ t v, φ (T (t, v)) = F (ν t, c v) := by
  obtain ⟨F', hF'⟩ := (h.comp_time hν hνJ).exists_isCollarMotion
  exact hF'.exists_isInvariantTube_lift hM hφ hτ hc hc0 hcτ

omit [MulAction G A] [(x : A) → Module ℝ (ξ x)] in
include I in
/-- **Isotopies of collars over `[0, 1]` lift to isotopies of invariant tubes** (Bredon,
*Introduction to Compact Transformation Groups*, Theorem VI.6.1, p. 328). Let `F_t`, `0 ≤ t ≤ 1`, be
an isotopy of collars that is independent of `t` for `t < ε` and for `t > 1 - ε`, and let the
invariant tube `τ` cover `F_0`. Then there are invariant tubes `T_t` that cover `F_t` for
`0 ≤ t ≤ 1` and depend smoothly on `t`, with `T_t = τ` for `t ≤ ε / 2`, and with `T_t = T_1` for
`t ≥ 1 - ε / 2`. -/
theorem _root_.TopComb.IsCollarIsotopy.exists_isInvariantTube_lift_Icc
    (h : IsCollarIsotopy IB (Icc 0 1) F) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 2) (h0 : ∀ t ∈ Icc (0 : ℝ) 1, t < ε → ∀ q : ℝ × B, 0 ≤ q.1 → F (t, q) = F (0, q))
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, 1 - ε < t → ∀ q : ℝ × B, 0 ≤ q.1 → F (t, q) = F (1, q))
    (hM : IsSpecialManifold I G IM M m) (hφ : IsSmoothOrbitMap G IM (𝓡∂ (m + 1)) φ)
    {f : A → M} {τ : TotalSpace V ξ → M} (hτ : IsInvariantTube G IA IM f τ)
    {c : TotalSpace V ξ → ℝ × B} (hc : ∀ v, 0 ≤ (c v).1) (hc0 : ∀ a, (c ⟨a, 0⟩).1 = 0)
    (hcτ : ∀ v, φ (τ v) = F (0, c v)) :
    ∃ T : ℝ × TotalSpace V ξ → M,
      ContMDiff (𝓘(ℝ, ℝ).prod (IA.prod 𝓘(ℝ, V))) IM ∞ T ∧
      (∀ t, IsInvariantTube G IA IM f fun v ↦ T (t, v)) ∧
      (∀ t v, t ≤ ε / 2 → T (t, v) = τ v) ∧ (∀ t v, 1 - ε / 2 ≤ t → T (t, v) = T (1, v)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, φ (T (t, v)) = F (t, c v) := by
  obtain ⟨ν, hν, hνI, hν0, hν1, hνε, hνε', hνt⟩ := exists_contDiff_eqOn_middle hε hε'
  obtain ⟨T, hT, hTt, hT0, hTF⟩ := h.exists_isInvariantTube_lift hM hφ hτ hc hc0 hν hνI
    (fun v ↦ by rw [hν0 0 (by linarith), hcτ])
  have hνF : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, F (ν t, c v) = F (t, c v) := fun t ht v ↦ by
    rcases lt_or_ge t ε with h2 | h2
    · rw [h0 _ (hνI t) (hνε t h2) _ (hc v), h0 t ht h2 _ (hc v)]
    · rcases le_or_gt t (1 - ε) with h3 | h3
      · rw [hνt t h2 h3]
      · rw [h1 _ (hνI t) (hνε' t h3) _ (hc v), h1 t ht h3 _ (hc v)]
  refine ⟨fun p ↦ T (ν p.1, p.2), hT.comp ((hν.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd),
    fun t ↦ hTt (ν t), fun t v ht ↦ ?_, fun t v ht ↦ ?_, fun t ht v ↦ ?_⟩
  · simp only [hν0 t ht, hT0]
  · simp only [hν1 t ht, hν1 1 (by linarith)]
  · rw [hTF, hνF _ (hνI t), hνF t ht]

end IsCollarMotion

end TopComb
