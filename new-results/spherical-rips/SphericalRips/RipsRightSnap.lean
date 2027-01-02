import SphericalRips.RipsRightPolar
import SphericalRips.RipsUniqueCycle

/-!
# Snapping labeled tuples onto copies of a rigid configuration

Manuscript, proof of Proposition `prop:right` at a rigid critical bound: right of a critical bound
`t` the labeled tuples that fail the admissible condition are close to copies of the rigid
critical configuration `X`. Here `X : Fin q → ℝ^m` is a fixed spanning unit tuple, and a
*model tuple* with `N` labels is `L ∘ X ∘ c` for a linear isometry `L` and a surjective labeling
`c : Fin N → Fin q` (repeated labels allowed). A tuple is *`δ`-near a model* if some model tuple
is within `δ` of it, label by label.

For a radius `δ` satisfying `SnapRad` (which exists for every `η > 0`, `exists_snapRad`) the
*snap* `snap X δ x` replaces a `δ`-near unit tuple `x` by the Procrustes fit of `X ∘ c` to `x`
(module `RipsRightPolar`). It is

* well defined: independent of the chosen `(L, c)` (`fitTup_eq_of_near`; two choices have equal
  Gram matrices by a gap argument, hence differ by an isometry of the model);
* continuous on the unit tuples near a model (`continuousOn_snap`);
* equivariant under relabeling (`snap_comp_perm`);
* the identity on model tuples (`snap_model`);
* a model tuple with the same labeling (`snap_isModel`);
* within `η` of `x`, label by label (`norm_snap_sub_lt`).
-/

noncomputable section

open Matrix Finset Topology Filter
open scoped RealInnerProductSpace

namespace SphericalRips.Law

variable {m q N : ℕ} (X : Fin q → Eu m)

/-- A model tuple: a copy `L ∘ X ∘ c` of the configuration `X` with a surjective labeling. -/
def IsModel (y : Fin N → Eu m) : Prop :=
  ∃ L : Eu m ≃ₗᵢ[ℝ] Eu m, ∃ c : Fin N → Fin q, Function.Surjective c ∧ ∀ i, y i = L (X (c i))

/-- `x` is within `δ` of the model tuple `L ∘ X ∘ c`, label by label. -/
def NearAt (δ : ℝ) (L : Eu m ≃ₗᵢ[ℝ] Eu m) (c : Fin N → Fin q) (x : Fin N → Eu m) : Prop :=
  Function.Surjective c ∧ ∀ i, ‖x i - L (X (c i))‖ < δ

/-- `x` is within `δ` of some model tuple. -/
def NearModel (δ : ℝ) (x : Fin N → Eu m) : Prop :=
  ∃ L : Eu m ≃ₗᵢ[ℝ] Eu m, ∃ c : Fin N → Fin q, NearAt X δ L c x

variable {X}

theorem spans_comp_surj (hX : Spans X) {c : Fin N → Fin q} (hc : Function.Surjective c) :
    Spans (X ∘ c) := fun u hu => hX u fun k => by
  obtain ⟨i, rfl⟩ := hc k
  exact hu i

theorem isOpen_nearAt (δ : ℝ) (L : Eu m ≃ₗᵢ[ℝ] Eu m) (c : Fin N → Fin q) :
    IsOpen {x : Fin N → Eu m | NearAt X δ L c x} := by
  by_cases hc : Function.Surjective c
  · have : {x : Fin N → Eu m | NearAt X δ L c x} =
        ⋂ i, {x : Fin N → Eu m | ‖x i - L (X (c i))‖ < δ} := by
      ext x; simp [NearAt, hc]
    rw [this]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (by fun_prop) continuous_const
  · have : {x : Fin N → Eu m | NearAt X δ L c x} = ∅ := by
      ext x; simp [NearAt, hc]
    rw [this]; exact isOpen_empty

theorem isOpen_nearModel (δ : ℝ) : IsOpen {x : Fin N → Eu m | NearModel X δ x} := by
  have : {x : Fin N → Eu m | NearModel X δ x} =
      ⋃ L : Eu m ≃ₗᵢ[ℝ] Eu m, ⋃ c : Fin N → Fin q, {x | NearAt X δ L c x} := by
    ext x; simp [NearModel]
  rw [this]
  exact isOpen_iUnion fun L => isOpen_iUnion fun c => isOpen_nearAt δ L c

theorem IsModel.nearAt {y : Fin N → Eu m} {δ : ℝ} (hδ : 0 < δ) {L : Eu m ≃ₗᵢ[ℝ] Eu m}
    {c : Fin N → Fin q} (hc : Function.Surjective c) (hy : ∀ i, y i = L (X (c i))) :
    NearAt X δ L c y :=
  ⟨hc, fun i => by rw [hy i, sub_self, norm_zero]; exact hδ⟩

/-! ## The gap between Gram values -/

/-- Distinct inner products among the points of `X` differ by a uniform amount. -/
theorem exists_gram_gap (X : Fin q → Eu m) :
    ∃ γ > 0, ∀ a b a' b' : Fin q, ⟪X a, X b⟫ ≠ ⟪X a', X b'⟫ →
      γ ≤ |⟪X a, X b⟫ - ⟪X a', X b'⟫| := by
  classical
  set S := (univ : Finset ((Fin q × Fin q) × (Fin q × Fin q))).filter
    fun p => ⟪X p.1.1, X p.1.2⟫ ≠ ⟪X p.2.1, X p.2.2⟫
  set f : (Fin q × Fin q) × (Fin q × Fin q) → ℝ :=
    fun p => |⟪X p.1.1, X p.1.2⟫ - ⟪X p.2.1, X p.2.2⟫|
  by_cases hS : S.Nonempty
  · obtain ⟨p, hp, hmin⟩ := exists_min_image S f hS
    refine ⟨f p, abs_pos.mpr (sub_ne_zero.mpr (mem_filter.mp hp).2), fun a b a' b' h => ?_⟩
    exact hmin ((a, b), (a', b')) (mem_filter.mpr ⟨mem_univ _, h⟩)
  · refine ⟨1, one_pos, fun a b a' b' h => absurd ⟨((a, b), (a', b')),
      mem_filter.mpr ⟨mem_univ _, h⟩⟩ hS⟩

/-! ## Admissible radii -/

/-- `δ` is an admissible snapping radius for `N` labels with displacement bound `η`: it is
below a quarter of the Gram gap of `X`, and near every model tuple the cross operator is
invertible and the fit moves each label by less than `η`. -/
def SnapRad (X : Fin q → Eu m) (N : ℕ) (δ η : ℝ) : Prop :=
  0 < δ ∧ (∀ a b a' b' : Fin q, ⟪X a, X b⟫ ≠ ⟪X a', X b'⟫ →
      4 * δ ≤ |⟪X a, X b⟫ - ⟪X a', X b'⟫|) ∧
    ∀ (L : Eu m ≃ₗᵢ[ℝ] Eu m) (c : Fin N → Fin q) (x : Fin N → Eu m), NearAt X δ L c x →
      (crossMat x (X ∘ c)).det ≠ 0 ∧ ∀ i, ‖fitTup x (X ∘ c) i - x i‖ < η

theorem SnapRad.mono {δ δ' η : ℝ} (h : SnapRad X N δ η) (hδ' : 0 < δ') (hle : δ' ≤ δ) :
    SnapRad X N δ' η :=
  ⟨hδ', fun a b a' b' hne => le_trans (by linarith) (h.2.1 a b a' b' hne),
    fun L c x hx => h.2.2 L c x ⟨hx.1, fun i => (hx.2 i).trans_le hle⟩⟩

/-- The fit near a model reduces to the fit near the unrotated model. -/
theorem crossMat_symm (L : Eu m ≃ₗᵢ[ℝ] Eu m) (x w : Fin N → Eu m) :
    crossMat x w = isoMat L.toLinearIsometry * crossMat (fun i => L.symm (x i)) w := by
  rw [← crossMat_iso_left]
  simp

theorem fitTup_symm (L : Eu m ≃ₗᵢ[ℝ] Eu m) (x w : Fin N → Eu m) (i : Fin N) :
    fitTup x w i = L (fitTup (fun i => L.symm (x i)) w i) := by
  have := fitTup_iso_left L.toLinearIsometry (fun i => L.symm (x i)) w i
  simp only [LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]
    at this
  exact this

theorem det_isoMat_ne_zero (L : Eu m →ₗᵢ[ℝ] Eu m) : (isoMat L).det ≠ 0 := by
  intro h
  have := congrArg det (isoMat_transpose_mul L)
  rw [det_mul, det_transpose, h, mul_zero, det_one] at this
  exact zero_ne_one this

/-- **Existence of admissible radii.** -/
theorem exists_snapRad (hX : Spans X) (N : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ δ, SnapRad X N δ η := by
  obtain ⟨γ, hγ, hgap⟩ := exists_gram_gap X
  -- the property at the unrotated models
  have hc : ∀ c : Fin N → Fin q, ∀ᶠ δ in 𝓝[>] (0 : ℝ), Function.Surjective c →
      ∀ x : Fin N → Eu m, (∀ i, ‖x i - X (c i)‖ < δ) →
        (crossMat x (X ∘ c)).det ≠ 0 ∧ ∀ i, ‖fitTup x (X ∘ c) i - x i‖ < η := by
    intro c
    by_cases hcs : Function.Surjective c
    · have hsp := spans_comp_surj hX hcs
      have hdet0 : (crossMat (X ∘ c) (X ∘ c)).det ≠ 0 := by
        rw [crossMat_self]; exact det_frameMat_ne_zero hsp
      have hmod : fitTup (X ∘ c) (X ∘ c) = X ∘ c := by
        have := fitTup_model (LinearIsometry.id) hsp
        exact this
      have hcont : ContinuousAt (fun x : Fin N → Eu m => fitTup x (X ∘ c) - x) (X ∘ c) :=
        (continuousAt_fitTup hdet0).sub continuousAt_id
      have h0 : fitTup (X ∘ c) (X ∘ c) - X ∘ c = 0 := by rw [hmod, sub_self]
      have hev1 : ∀ᶠ x in 𝓝 (X ∘ c), (crossMat x (X ∘ c)).det ≠ 0 :=
        (isOpen_det_crossMat_ne_zero (X ∘ c)).mem_nhds hdet0
      have hev2 : ∀ᶠ x in 𝓝 (X ∘ c), ∀ i, ‖(fitTup x (X ∘ c) - x) i‖ < η := by
        have hb : Metric.ball (0 : Fin N → Eu m) η ∈
            𝓝 ((fun x => fitTup x (X ∘ c) - x) (X ∘ c)) := by
          simp only [h0]; exact Metric.ball_mem_nhds (0 : Fin N → Eu m) hη
        have := hcont hb
        filter_upwards [this] with x hx i
        have h1 : dist (fitTup x (X ∘ c) - x) 0 < η := hx
        rw [dist_zero_right] at h1
        exact (norm_le_pi_norm _ i).trans_lt h1
      obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp (hev1.and hev2)
      filter_upwards [Ioo_mem_nhdsGT hρ] with δ hδ _ x hx
      have hd : dist x (X ∘ c) < ρ := by
        refine (dist_pi_lt_iff hρ).mpr fun i => ?_
        rw [dist_eq_norm]; exact (hx i).trans hδ.2
      obtain ⟨h1, h2⟩ := hball hd
      exact ⟨h1, fun i => h2 i⟩
    · exact Eventually.of_forall fun _ h => absurd h hcs
  have hall := (eventually_all.mpr hc).and (Ioo_mem_nhdsGT (show (0 : ℝ) < γ / 4 by positivity))
  obtain ⟨δ, hδ, hδ'⟩ := hall.exists
  refine ⟨δ, hδ'.1, fun a b a' b' hne => ?_, fun L c x hx => ?_⟩
  · have := hgap a b a' b' hne; linarith [hδ'.2]
  · have hx' : ∀ i, ‖L.symm (x i) - X (c i)‖ < δ := fun i => by
      have : L.symm (x i) - X (c i) = L.symm (x i - L (X (c i))) := by simp
      rw [this, LinearIsometryEquiv.norm_map]; exact hx.2 i
    obtain ⟨h1, h2⟩ := hδ c hx.1 _ hx'
    refine ⟨?_, fun i => ?_⟩
    · rw [crossMat_symm L, det_mul]
      exact mul_ne_zero (det_isoMat_ne_zero _) h1
    · rw [fitTup_symm L]
      have : L (fitTup (fun i => L.symm (x i)) (X ∘ c) i) - x i =
          L (fitTup (fun i => L.symm (x i)) (X ∘ c) i - L.symm (x i)) := by simp
      rw [this, LinearIsometryEquiv.norm_map]
      exact h2 i

/-! ## Independence of the choice of model -/

theorem inner_sub_le {a b a' b' : Eu m} (ha : ‖a'‖ = 1) (hb : ‖b‖ = 1) :
    |⟪a, b⟫ - ⟪a', b'⟫| ≤ ‖a - a'‖ + ‖b - b'‖ := by
  have e : ⟪a, b⟫ - ⟪a', b'⟫ = ⟪a - a', b⟫ + ⟪a', b - b'⟫ := by
    rw [inner_sub_left, inner_sub_right]; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (abs_real_inner_le_norm _ _).trans (by rw [hb, mul_one])
  · exact (abs_real_inner_le_norm _ _).trans (by rw [ha, one_mul])

/-- **Independence of the model.** Two models near the same unit tuple give the same fit. -/
theorem fitTup_eq_of_near {δ η : ℝ} (hR : SnapRad X N δ η) (hXu : ∀ a, ‖X a‖ = 1)
    {x : Fin N → Eu m} (hxu : ∀ i, ‖x i‖ = 1) {L L' : Eu m ≃ₗᵢ[ℝ] Eu m}
    {c c' : Fin N → Fin q} (h : NearAt X δ L c x) (h' : NearAt X δ L' c' x) :
    fitTup x (X ∘ c) = fitTup x (X ∘ c') := by
  have hgram : ∀ i k, ⟪X (c i), X (c k)⟫ = ⟪X (c' i), X (c' k)⟫ := by
    intro i k
    by_contra hne
    have hg := hR.2.1 _ _ _ _ hne
    have e1 : |⟪L (X (c i)), L (X (c k))⟫ - ⟪x i, x k⟫| < 2 * δ := by
      refine (inner_sub_le (hxu i) (by rw [LinearIsometryEquiv.norm_map, hXu])).trans_lt ?_
      have := h.2 i; have := h.2 k
      have := norm_sub_rev (L (X (c i))) (x i); have := norm_sub_rev (L (X (c k))) (x k)
      linarith
    have e2 : |⟪L' (X (c' i)), L' (X (c' k))⟫ - ⟪x i, x k⟫| < 2 * δ := by
      refine (inner_sub_le (hxu i) (by rw [LinearIsometryEquiv.norm_map, hXu])).trans_lt ?_
      have := h'.2 i; have := h'.2 k
      have := norm_sub_rev (L' (X (c' i))) (x i); have := norm_sub_rev (L' (X (c' k))) (x k)
      linarith
    rw [LinearIsometryEquiv.inner_map_map] at e1 e2
    have h3 := abs_sub_le ⟪X (c i), X (c k)⟫ ⟪x i, x k⟫ ⟪X (c' i), X (c' k)⟫
    rw [abs_sub_comm ⟪x i, x k⟫] at h3
    linarith
  obtain ⟨S, hS⟩ := exists_linearIsometryEquiv_of_inner_eq (X ∘ c) (X ∘ c') hgram
  have hw : X ∘ c' = fun i => S.toLinearIsometry ((X ∘ c) i) := by
    funext i; exact (hS i).symm
  funext i
  rw [hw, fitTup_iso_right S.toLinearIsometry (hR.2.2 L c x h).1]

/-! ## The snap -/

variable (X) in
open Classical in
/-- **The snap**: the Procrustes fit of a model near `x` (the identity away from models). -/
def snap (δ : ℝ) (x : Fin N → Eu m) : Fin N → Eu m :=
  if h : NearModel X δ x then fitTup x (X ∘ Classical.choose (Classical.choose_spec h)) else x

theorem snap_eq {δ η : ℝ} (hR : SnapRad X N δ η) (hXu : ∀ a, ‖X a‖ = 1)
    {x : Fin N → Eu m} (hxu : ∀ i, ‖x i‖ = 1) {L : Eu m ≃ₗᵢ[ℝ] Eu m} {c : Fin N → Fin q}
    (h : NearAt X δ L c x) : snap X δ x = fitTup x (X ∘ c) := by
  have hn : NearModel X δ x := ⟨L, c, h⟩
  have e : snap X δ x = fitTup x (X ∘ Classical.choose (Classical.choose_spec hn)) := by
    simp only [snap, hn, ↓reduceDIte]
  rw [e]
  exact fitTup_eq_of_near hR hXu hxu (Classical.choose_spec (Classical.choose_spec hn)) h

theorem snap_model {δ η : ℝ} (hR : SnapRad X N δ η) (hX : Spans X) (hXu : ∀ a, ‖X a‖ = 1)
    {L : Eu m ≃ₗᵢ[ℝ] Eu m} {c : Fin N → Fin q} (hc : Function.Surjective c) :
    snap X δ (fun i => L (X (c i))) = fun i => L (X (c i)) := by
  rw [snap_eq hR hXu (fun i => by rw [LinearIsometryEquiv.norm_map, hXu])
    (IsModel.nearAt hR.1 hc fun i => rfl)]
  exact fitTup_model L.toLinearIsometry (spans_comp_surj hX hc)

theorem snap_comp_perm {δ η : ℝ} (hR : SnapRad X N δ η) (hXu : ∀ a, ‖X a‖ = 1)
    {x : Fin N → Eu m} (hxu : ∀ i, ‖x i‖ = 1) (hn : NearModel X δ x) (τ : Equiv.Perm (Fin N)) :
    snap X δ (x ∘ τ) = snap X δ x ∘ τ := by
  obtain ⟨L, c, h⟩ := hn
  have h' : NearAt X δ L (c ∘ τ) (x ∘ τ) := ⟨h.1.comp τ.surjective, fun i => h.2 (τ i)⟩
  rw [snap_eq (x := x ∘ τ) hR hXu (fun i => hxu (τ i)) h', snap_eq hR hXu hxu h,
    ← fitTup_comp_equiv]
  rfl

theorem snap_isModel {δ η : ℝ} (hR : SnapRad X N δ η) (hXu : ∀ a, ‖X a‖ = 1)
    {x : Fin N → Eu m} (hxu : ∀ i, ‖x i‖ = 1) (hn : NearModel X δ x) : IsModel X (snap X δ x) := by
  obtain ⟨L, c, h⟩ := hn
  rw [snap_eq hR hXu hxu h]
  obtain ⟨T, hT⟩ := exists_linearIsometryEquiv_of_inner_eq (X ∘ c) (fitTup x (X ∘ c))
    fun i k => (inner_fitTup (hR.2.2 L c x h).1 i k).symm
  exact ⟨T, c, h.1, fun i => (hT i).symm⟩

theorem norm_snap_sub_lt {δ η : ℝ} (hR : SnapRad X N δ η) (hXu : ∀ a, ‖X a‖ = 1)
    {x : Fin N → Eu m} (hxu : ∀ i, ‖x i‖ = 1) (hn : NearModel X δ x) (i : Fin N) :
    ‖snap X δ x i - x i‖ < η := by
  obtain ⟨L, c, h⟩ := hn
  rw [snap_eq hR hXu hxu h]
  exact (hR.2.2 L c x h).2 i

theorem norm_snap {δ η : ℝ} (hR : SnapRad X N δ η) (hXu : ∀ a, ‖X a‖ = 1)
    {x : Fin N → Eu m} (hxu : ∀ i, ‖x i‖ = 1) (hn : NearModel X δ x) (i : Fin N) :
    ‖snap X δ x i‖ = 1 := by
  obtain ⟨T, c, -, hT⟩ := snap_isModel hR hXu hxu hn
  rw [hT i, LinearIsometryEquiv.norm_map, hXu]

/-- **Continuity of the snap** on the unit tuples near a model. -/
theorem continuousOn_snap {δ η : ℝ} (hR : SnapRad X N δ η) (hXu : ∀ a, ‖X a‖ = 1) :
    ContinuousOn (snap X δ) {x : Fin N → Eu m | (∀ i, ‖x i‖ = 1) ∧ NearModel X δ x} := by
  rintro x₀ ⟨hu₀, L, c, h₀⟩
  have hev : ∀ᶠ x in 𝓝[{x : Fin N → Eu m | (∀ i, ‖x i‖ = 1) ∧ NearModel X δ x}] x₀,
      snap X δ x = fitTup x (X ∘ c) := by
    filter_upwards [nhdsWithin_le_nhds ((isOpen_nearAt δ L c).mem_nhds h₀),
      self_mem_nhdsWithin] with x hx hxs
    exact snap_eq hR hXu hxs.1 hx
  refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hev (snap_eq hR hXu hu₀ h₀)
  exact (continuousAt_fitTup (hR.2.2 L c x₀ h₀).1).continuousWithinAt

end SphericalRips.Law
