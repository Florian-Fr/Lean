module

public import Mathlib.Topology.UrysohnsLemma
public import TopComb.StageLocalization.SmoothTubes
public import TopComb.StageLocalization.WeightFunctions
public import TopComb.StageLocalization.WeightSpaces

/-!
# Equivariant frames of circle vector bundles over trivial circle spaces

Let `ξ` be a real circle vector bundle over a compact space `A` on which the circle acts trivially,
and suppose that the circle fixes no nonzero vector of `ξ`. There are finitely many continuous
functions `f_i : ξ → ℂ`, linear on the fibres, with `f_i(g v) = g^{m_i} f_i(v)`, `m_i ≥ 1`, such
that every nonzero vector `v` has some `f_i(v) ≠ 0`. They are Fourier coefficients of functions
that are linear on the fibres.

* `TopComb.StageLocalization.IsFiberLinear`: functions that are real linear on the fibres;
* `TopComb.StageLocalization.exists_weight_frame`: the map `ξ → ℂⁿ`.
-/

@[expose] public section

noncomputable section

open Set Function Manifold MulAction Bundle TauCeti Filter Topology AddCircle

open scoped ContDiff Manifold ComplexConjugate

namespace TopComb.StageLocalization

local instance : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

variable {EC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC] {HC : Type} [TopologicalSpace HC]
  {I : ModelWithCorners ℝ EC HC} [ChartedSpace HC Circle]
  {EA : Type} [NormedAddCommGroup EA] [NormedSpace ℝ EA] {HA : Type} [TopologicalSpace HA]
  {IA : ModelWithCorners ℝ EA HA} {A : Type} [TopologicalSpace A] [ChartedSpace HA A]
  [MulAction Circle A] (ξ : SmoothGVectorBundle.{0, 0, 0} I IA Circle A)

/-- A function on the total space that is real linear on the fibres. -/
def IsFiberLinear {ξ : SmoothGVectorBundle.{0, 0, 0} I IA Circle A} {V : Type} [AddCommGroup V]
    [Module ℝ V] (h : ξ.Total → V) : Prop :=
  ∀ x, IsLinearMap ℝ fun v : ξ.Fiber x ↦ h ⟨x, v⟩

/-- The circle acts continuously on the total space. -/
theorem continuousSMul_total : ContinuousSMul Circle ξ.Total :=
  ⟨ξ.isGBundle.contMDiff_smul.continuous⟩

/-- A local trivialization maps nonzero vectors to nonzero vectors. -/
theorem trivialization_snd_ne_zero (e : Trivialization ξ.Model (TotalSpace.proj : ξ.Total → A))
    [MemTrivializationAtlas e] {x : A} (hx : x ∈ e.baseSet) {v : ξ.Fiber x} (hv : v ≠ 0) :
    (e ⟨x, v⟩).2 ≠ 0 :=
  (e.linearEquivAt ℝ x hx).map_ne_zero_iff.2 hv

/-- Functions that are linear on the fibres separate nonzero vectors from zero. -/
theorem exists_isFiberLinear_ne_zero [CompactSpace A] [T2Space A] {x : A} {v : ξ.Fiber x}
    (hv : v ≠ 0) : ∃ h : C(ξ.Total, ℂ), IsFiberLinear h ∧ h ⟨x, v⟩ ≠ 0 := by
  let e := trivializationAt ξ.Model ξ.Fiber x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hw : (e ⟨x, v⟩).2 ≠ 0 := trivialization_snd_ne_zero ξ e hx hv
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hw
  obtain ⟨ρ, hρ, hρ₁, -⟩ := exists_tsupport_one_of_isOpen_isClosed e.open_baseSet
    (isClosed_closure.isCompact) isClosed_singleton (singleton_subset_iff.2 hx)
  have hc : Continuous fun p : ξ.Total ↦ ((ρ p.proj * ℓ (e p).2 : ℝ) : ℂ) := by
    refine continuous_iff_continuousAt.2 fun p ↦ ?_
    have hπ : Continuous (TotalSpace.proj : ξ.Total → A) :=
      FiberBundle.continuous_proj ξ.Model ξ.Fiber
    by_cases hp : p.proj ∈ tsupport ρ
    · refine Complex.continuous_ofReal.continuousAt.comp (ContinuousAt.mul ?_ ?_)
      · exact (ρ.continuous.comp hπ).continuousAt
      · exact ℓ.continuous.continuousAt.comp
          (continuous_snd.continuousAt.comp (e.continuousAt (e.mem_source.2 (hρ hp))))
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      have h := hπ.continuousAt.eventually ((isClosed_tsupport ρ).isOpen_compl.mem_nhds hp)
      filter_upwards [h] with q hq
      rw [image_eq_zero_of_notMem_tsupport hq, zero_mul, Complex.ofReal_zero]
  refine ⟨⟨_, hc⟩, fun y ↦ ?_, ?_⟩
  · by_cases hy : y ∈ e.baseSet
    · have hl := e.linear ℝ hy
      refine ⟨fun v w ↦ ?_, fun a v ↦ ?_⟩
      · change ((ρ y * ℓ (e ⟨y, v + w⟩).2 : ℝ) : ℂ) = (ρ y * ℓ (e ⟨y, v⟩).2 : ℝ) +
          (ρ y * ℓ (e ⟨y, w⟩).2 : ℝ)
        rw [hl.map_add, map_add, mul_add, Complex.ofReal_add]
      · change ((ρ y * ℓ (e ⟨y, a • v⟩).2 : ℝ) : ℂ) = a • ((ρ y * ℓ (e ⟨y, v⟩).2 : ℝ) : ℂ)
        rw [hl.map_smul, map_smul, Complex.real_smul, ← Complex.ofReal_mul, smul_eq_mul,
          mul_left_comm]
    · have h0 : ρ y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hy (hρ h)
      have h1 (v : ξ.Fiber y) : ((ρ y * ℓ (e ⟨y, v⟩).2 : ℝ) : ℂ) = 0 := by
        rw [h0, zero_mul, Complex.ofReal_zero]
      exact ⟨fun v w ↦ (h1 _).trans ((congrArg₂ _ (h1 v) (h1 w)).trans (add_zero _)).symm,
        fun a v ↦ (h1 _).trans ((congrArg _ (h1 v)).trans (smul_zero a)).symm⟩
  · change ((ρ x * ℓ (e ⟨x, v⟩).2 : ℝ) : ℂ) ≠ 0
    rw [hρ₁ rfl, Pi.one_apply, one_mul]
    exact Complex.ofReal_ne_zero.2 hℓ

/-- The Fourier coefficients depend linearly on the function. -/
theorem isLinearMap_fourierCoeff (n : ℤ) :
    IsLinearMap ℝ fun φ : C(AddCircle (1 : ℝ), ℂ) ↦ fourierCoeff φ n := by
  have e (φ : C(AddCircle (1 : ℝ), ℂ)) : fourierCoeff φ n = inner ℂ (fourierLp (T := (1 : ℝ)) 2 n)
      (ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ φ) := by
    rw [← fourierCoeff_toLp, ← fourierBasis_repr, HilbertBasis.repr_apply_apply, coe_fourierBasis]
  refine ⟨fun φ ψ ↦ ?_, fun a φ ↦ ?_⟩
  · rw [e, e, e, map_add, inner_add_right]
  · have h : a • φ = (a : ℂ) • φ := ContinuousMap.ext fun t ↦ (Complex.real_smul (x := a)).trans rfl
    rw [e, e, h, map_smul, inner_smul_right, Complex.real_smul]

variable {ξ}

/-- The weight functions of a function that is linear on the fibres are linear on the fibres. -/
theorem IsFiberLinear.weightFunction [ContinuousSMul Circle ξ.Total] {h : C(ξ.Total, ℂ)}
    (hh : IsFiberLinear h) (n : ℤ) : IsFiberLinear (weightFunction h n) := by
  intro x
  have hf := isLinearMap_fourierCoeff n
  have hl (t : AddCircle (1 : ℝ)) (v : ξ.Fiber x) : orbitFunction h ⟨x, v⟩ t =
      h ⟨toCircle t • x, ξ.isGBundle.fiberMap (toCircle t) x v⟩ :=
    congrArg h (ξ.isGBundle.smul_mk _ _ _)
  refine ⟨fun v w ↦ ?_, fun a v ↦ ?_⟩
  · refine Eq.trans (congrArg (fun φ : C(AddCircle (1 : ℝ), ℂ) ↦ fourierCoeff φ n) ?_)
      (hf.map_add (orbitFunction h ⟨x, v⟩) (orbitFunction h ⟨x, w⟩))
    ext t
    rw [ContinuousMap.add_apply, hl, hl, hl, map_add, (hh _).map_add]
  · refine Eq.trans (congrArg (fun φ : C(AddCircle (1 : ℝ), ℂ) ↦ fourierCoeff φ n) ?_)
      (hf.map_smul a (orbitFunction h ⟨x, v⟩))
    ext t
    rw [ContinuousMap.smul_apply, hl, hl, map_smul, (hh _).map_smul]

/-- **Vectors that are not fixed are detected by equivariant functions with positive weights** that
are linear on the fibres. -/
theorem exists_weight_isFiberLinear [CompactSpace A] [T2Space A]
    (hA : ∀ (g : Circle) (x : A), g • x = x) {x : A} {v : ξ.Fiber x} {g : Circle}
    (hg : g • (⟨x, v⟩ : ξ.Total) ≠ ⟨x, v⟩) :
    ∃ m : ℕ, m ≠ 0 ∧ ∃ f : C(ξ.Total, ℂ), IsFiberLinear f ∧
      (∀ (g : Circle) p, f (g • p) = ((g ^ m : Circle) : ℂ) * f p) ∧ f ⟨x, v⟩ ≠ 0 := by
  have := continuousSMul_total ξ
  obtain ⟨v', hv'⟩ : ∃ v' : ξ.Fiber x, g • (⟨x, v⟩ : ξ.Total) = ⟨x, v'⟩ := by
    rw [ξ.isGBundle.smul_mk]
    generalize ξ.isGBundle.fiberMap g x v = w
    revert w
    rw [hA]
    exact fun w ↦ ⟨w, rfl⟩
  have hne : v' - v ≠ 0 := fun h ↦ hg (by rw [hv', sub_eq_zero.1 h])
  obtain ⟨h, hh, h0⟩ := exists_isFiberLinear_ne_zero ξ hne
  obtain ⟨n, hn, hnz⟩ : ∃ n : ℤ, n ≠ 0 ∧ weightFunction h n ⟨x, v⟩ ≠ 0 := by
    by_contra! H
    have hc := eq_const_of_fourierCoeff_eq_zero (orbitFunction h ⟨x, v⟩) H
    obtain ⟨s, rfl⟩ := exists_toCircle_eq g
    have e := (hc s).trans (hc 0).symm
    change h (toCircle s • ⟨x, v⟩) = h (toCircle 0 • ⟨x, v⟩) at e
    rw [toCircle_zero, one_smul, hv'] at e
    refine h0 (((hh x).mk' _).map_sub v' v |>.trans (sub_eq_zero.2 e))
  refine ⟨n.natAbs, Int.natAbs_ne_zero.2 hn, ?_⟩
  obtain hpos | hneg := Int.natAbs_eq n
  · refine ⟨⟨_, continuous_weightFunction h n⟩, hh.weightFunction n, fun a y ↦ ?_, hnz⟩
    refine (weightFunction_smul h n a y).trans ?_
    conv_lhs => rw [hpos, zpow_natCast]
    rw [← hpos]
    rfl
  · refine ⟨⟨fun y ↦ conj (weightFunction h n y),
      Complex.continuous_conj.comp (continuous_weightFunction h n)⟩, fun y ↦ ⟨fun v w ↦ ?_,
        fun a v ↦ ?_⟩, fun a y ↦ ?_, (map_ne_zero (starRingEnd ℂ)).2 hnz⟩
    · exact (congrArg conj ((hh.weightFunction n y).map_add v w)).trans (map_add _ _ _)
    · refine (congrArg conj ((hh.weightFunction n y).map_smul a v)).trans ?_
      rw [Complex.real_smul, map_mul, Complex.conj_ofReal]
      exact Complex.real_smul.symm
    · have e : conj ((a ^ n : Circle) : ℂ) = ((a ^ n.natAbs : Circle) : ℂ) := by
        rw [← Circle.coe_inv_eq_conj, ← zpow_neg, ← zpow_natCast]
        congr 2
        omega
      refine (congrArg conj (weightFunction_smul h n a y)).trans ?_
      rw [map_mul, e]
      rfl

variable (ξ)

/-- Every nonzero vector is a positive multiple of a vector of one compact set of nonzero
vectors. -/
theorem exists_isCompact_ray [CompactSpace A] [T2Space A] : ∃ C : Set ξ.Total, IsCompact C ∧
    (∀ x (v : ξ.Fiber x), (⟨x, v⟩ : ξ.Total) ∈ C → v ≠ 0) ∧
      ∀ x (v : ξ.Fiber x), v ≠ 0 → ∃ a : ℝ, (⟨x, a • v⟩ : ξ.Total) ∈ C := by
  have hloc (x : A) : ∃ B : Set A, IsCompact B ∧ B ∈ 𝓝 x ∧
      B ⊆ (trivializationAt ξ.Model ξ.Fiber x).baseSet := by
    obtain ⟨B, hB, hBs⟩ := (compact_basis_nhds x).mem_iff.1
      ((trivializationAt ξ.Model ξ.Fiber x).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' x))
    exact ⟨B, hB.2, hB.1, hBs⟩
  choose B hBc hBn hBs using hloc
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover B hBn
  let e (x : A) := trivializationAt ξ.Model ξ.Fiber x
  let D (x : A) : Set ξ.Total :=
    (e x).toOpenPartialHomeomorph.symm '' (B x ×ˢ Metric.sphere (0 : ξ.Model) 1)
  have hsub (x : A) : B x ×ˢ Metric.sphere (0 : ξ.Model) 1 ⊆ (e x).target := fun p hp ↦
    (e x).mem_target.2 (hBs x hp.1)
  have := FiniteDimensional.proper_real ξ.Model
  refine ⟨⋃ x ∈ t, D x, t.isCompact_biUnion fun x _ ↦ ((hBc x).prod
    (isCompact_sphere _ _)).image_of_continuousOn
      ((e x).toOpenPartialHomeomorph.continuousOn_symm.mono (hsub x)), fun y v hv ↦ ?_,
        fun y v hv ↦ ?_⟩
  · obtain ⟨x, -, ⟨y', w⟩, hw, he⟩ := mem_iUnion₂.1 hv
    rintro rfl
    have h₁ : e x (⟨y, 0⟩ : ξ.Total) = (y', w) := by
      rw [← he]
      exact (e x).toOpenPartialHomeomorph.right_inv (hsub x hw)
    have hy : y = y' := by
      have h₂ := congrArg TotalSpace.proj he
      exact h₂.symm.trans ((e x).proj_symm_apply (hsub x hw))
    subst hy
    have h₃ := (((e x).linear ℝ (hBs x hw.1)).mk' _).map_zero
    have h₄ : w = 0 := (congrArg Prod.snd h₁).symm.trans h₃
    exact Metric.ne_of_mem_sphere hw.2 one_ne_zero h₄
  · obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (ht.ge (mem_univ y))
    have hb := hBs x hy
    have hl := (e x).linear ℝ hb
    have hw : (e x ⟨y, v⟩).2 ≠ 0 := trivialization_snd_ne_zero ξ (e x) hb hv
    refine ⟨‖(e x ⟨y, v⟩).2‖⁻¹, mem_iUnion₂.2 ⟨x, hx, (y, ‖(e x ⟨y, v⟩).2‖⁻¹ • (e x ⟨y, v⟩).2),
      ⟨hy, ?_⟩, ?_⟩⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
    · have h₅ : (y, ‖(e x ⟨y, v⟩).2‖⁻¹ • (e x ⟨y, v⟩).2) =
          e x (⟨y, ‖(e x ⟨y, v⟩).2‖⁻¹ • v⟩ : ξ.Total) :=
        Prod.ext ((e x).coe_fst' (x := ⟨y, _⟩) hb).symm (hl.map_smul _ _).symm
      rw [h₅]
      exact (e x).toOpenPartialHomeomorph.left_inv ((e x).mem_source.2 hb)

/-- **Equivariant frames.** Let the circle act trivially on the compact Hausdorff space `A`, and let
`ξ` be a circle vector bundle over `A` without nonzero fixed vectors. There is an equivariant map
`T : ξ → ℂⁿ`, real linear and injective on the fibres, where the circle acts on the coordinates of
`ℂⁿ` with weights `m_i ≥ 1`. -/
theorem exists_weight_frame [CompactSpace A] [T2Space A] (hA : ∀ (g : Circle) (x : A), g • x = x)
    (hξ : ∀ x (v : ξ.Fiber x), (∀ g : Circle, g • (⟨x, v⟩ : ξ.Total) = ⟨x, v⟩) → v = 0) :
    ∃ (n : ℕ) (m : Fin n → ℕ) (T : C(ξ.Total, EuclideanSpace ℂ (Fin n))), (∀ i, m i ≠ 0) ∧
      IsFiberLinear T ∧ (∀ (g : Circle) p, T (g • p) = weightAct m g (T p)) ∧
        ∀ x (v : ξ.Fiber x), T ⟨x, v⟩ = 0 → v = 0 := by
  obtain ⟨C, hC, hC₀, hCr⟩ := exists_isCompact_ray ξ
  have key (p : C) : ∃ m : ℕ, m ≠ 0 ∧ ∃ f : C(ξ.Total, ℂ), IsFiberLinear f ∧
      (∀ (g : Circle) q, f (g • q) = ((g ^ m : Circle) : ℂ) * f q) ∧ f p ≠ 0 := by
    obtain ⟨⟨x, v⟩, hp⟩ := p
    obtain ⟨g, hg⟩ : ∃ g : Circle, g • (⟨x, v⟩ : ξ.Total) ≠ ⟨x, v⟩ := by
      by_contra! H
      exact hC₀ x v hp (hξ x v H)
    exact exists_weight_isFiberLinear hA hg
  choose m hm f hf hfg hfp using key
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun p : C ↦ {q | f p q ≠ 0})
    (fun p ↦ isOpen_ne.preimage (f p).continuous) fun p hp ↦ mem_iUnion.2 ⟨⟨p, hp⟩, hfp _⟩
  let i := s.equivFin.symm
  refine ⟨s.card, fun j ↦ m (i j), ⟨fun q ↦ WithLp.toLp 2 fun j ↦ f (i j) q,
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ (f (i j)).continuous)⟩, fun j ↦ hm _,
      fun x ↦ ⟨fun v w ↦ ?_, fun a v ↦ ?_⟩, fun g q ↦ ?_, fun x v h ↦ ?_⟩
  · ext j
    exact (hf (i j) x).map_add v w
  · ext j
    exact (hf (i j) x).map_smul a v
  · ext j
    exact hfg (i j) g q
  · by_contra hv
    obtain ⟨a, ha⟩ := hCr x v hv
    obtain ⟨p, hps, hp⟩ := mem_iUnion₂.1 (hs ha)
    refine hp (((hf p x).map_smul a v).trans ?_)
    have h₁ := congrFun (congrArg WithLp.ofLp h) (s.equivFin ⟨p, hps⟩)
    change f (s.equivFin.symm (s.equivFin ⟨p, hps⟩)) ⟨x, v⟩ = 0 at h₁
    rw [s.equivFin.symm_apply_apply] at h₁
    exact (congrArg (a • ·) h₁).trans (smul_zero a)

end TopComb.StageLocalization
