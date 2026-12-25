module

public import TopComb.Index.ProjectiveCollapse.Action
public import TopComb.Index.EquivHopf.ConeIndex
public import TopComb.Index.OrbitDegree.PGroup
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# An equivariant map from the projective plane to the sphere, of degree one

The group `{1, -1}` acts on the complex projective plane by `u [z₀ : z₁ : z₂] = [z₀ : u z₁ : u z₂]`
and on `V = ℝ ⊕ ℂ²` by `u (a, w) = (a, u w)`. The map

`[z₀ : w] ↦ (|z₀|² - |w|², 2 z̄₀ w) / (|z₀|² + |w|²)`

to the unit sphere `S⁴` of `V` is equivariant. It maps the line `z₀ = 0` to the point `(-1, 0)`, and
its complement homeomorphically to the complement of this point. So its degree is `1` or `-1`.
The fixed set of the group in the projective plane has dimension at least `2`, and the one in the
sphere has dimension `0`. This is an example for Theorem 3.1 and Corollary 3.2 of Kushkuley and
Balanov, *Geometric Methods in Degree Theory for Equivariant Maps* (p. 48).

* `TopComb.ProjectiveCollapse.collapse`, `TopComb.ProjectiveCollapse.isEquiv_collapse`: the map;
* `TopComb.ProjectiveCollapse.deg_collapse`: its degree;
* `TopComb.ProjectiveCollapse.nonempty_fixedRow`: orientations of the two manifolds;
* `TopComb.ProjectiveCollapse.normalizerConcordant`: the action preserves the orientations;
* `TopComb.ProjectiveCollapse.two_dvd_orbitCoeff`: the coefficient of the free orbits is even.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace Metric Module MulAction TauCeti TauCeti.HomologicalOrientation
  TopComb.OrbitDegree
open scoped LinearAlgebra.Projectivization ComplexConjugate

namespace TopComb.ProjectiveCollapse

/-! ### The map -/

/-- The vector `(z₁, z₂)`. -/
def tail (v : Fin 3 → ℂ) : EuclideanSpace ℂ (Fin 2) := !₂[v 1, v 2]

/-- The number `|z₀|² + |z₁|² + |z₂|²`. -/
def size (v : Fin 3 → ℂ) : ℝ := ‖v 0‖ ^ 2 + ‖tail v‖ ^ 2

/-- The vector `(|z₀|² - |w|², 2 z̄₀ w) / (|z₀|² + |w|²)` for `w = (z₁, z₂)`. -/
def value (v : Fin 3 → ℂ) : Rep :=
  WithLp.toLp 2 ((size v)⁻¹ * (‖v 0‖ ^ 2 - ‖tail v‖ ^ 2), (size v)⁻¹ • (2 * conj (v 0)) • tail v)

theorem tail_smul (c : ℂ) (v : Fin 3 → ℂ) : tail (c • v) = c • tail v := by
  ext i; fin_cases i <;> simp [tail]

theorem eq_zero_of_tail {v : Fin 3 → ℂ} (h0 : v 0 = 0) (h : tail v = 0) : v = 0 := by
  have h1 : v 1 = 0 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) => w 0) h
  have h2 : v 2 = 0 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) => w 1) h
  ext i; fin_cases i <;> assumption

theorem size_pos {v : Fin 3 → ℂ} (hv : v ≠ 0) : 0 < size v := by
  by_cases h0 : v 0 = 0
  · have h : tail v ≠ 0 := fun h => hv (eq_zero_of_tail h0 h)
    unfold size
    positivity
  · unfold size
    positivity

theorem size_smul (c : ℂ) (v : Fin 3 → ℂ) : size (c • v) = ‖c‖ ^ 2 * size v := by
  rw [size, size, tail_smul, norm_smul, Pi.smul_apply, norm_smul]
  ring

theorem norm_value {v : Fin 3 → ℂ} (hv : v ≠ 0) : ‖value v‖ = 1 := by
  have h := size_pos hv
  have h1 : ‖(value v).snd‖ = (size v)⁻¹ * (2 * ‖v 0‖ * ‖tail v‖) := by
    change ‖(size v)⁻¹ • (2 * conj (v 0)) • tail v‖ = _
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_pos.2 h).le, norm_mul, RCLike.norm_conj,
      Complex.norm_ofNat]
  have h2 : ‖value v‖ ^ 2 = 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, h1]
    change ‖(size v)⁻¹ * (‖v 0‖ ^ 2 - ‖tail v‖ ^ 2)‖ ^ 2 + _ = 1
    rw [Real.norm_eq_abs, sq_abs]
    have h3 : (size v)⁻¹ * size v = 1 := inv_mul_cancel₀ h.ne'
    rw [size] at h3 ⊢
    linear_combination ((‖v 0‖ ^ 2 + ‖tail v‖ ^ 2)⁻¹ * (‖v 0‖ ^ 2 + ‖tail v‖ ^ 2) + 1) * h3
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

theorem value_smul {c : ℂ} (hc : c ≠ 0) (v : Fin 3 → ℂ) : value (c • v) = value v := by
  have h : (‖c‖ ^ 2 : ℝ) ≠ 0 := by positivity
  refine rep_ext ?_ ?_
  · change (size (c • v))⁻¹ * (‖c * v 0‖ ^ 2 - ‖tail (c • v)‖ ^ 2) =
      (size v)⁻¹ * (‖v 0‖ ^ 2 - ‖tail v‖ ^ 2)
    rw [size_smul, tail_smul, norm_mul, norm_smul, mul_pow, mul_pow, ← mul_sub, mul_inv,
      mul_mul_mul_comm, inv_mul_cancel₀ h, one_mul]
  · change (size (c • v))⁻¹ • (2 * conj (c * v 0)) • tail (c • v) =
      (size v)⁻¹ • (2 * conj (v 0)) • tail v
    have h1 : (2 * conj (c * v 0)) • tail (c • v) = (‖c‖ ^ 2 : ℝ) • (2 * conj (v 0)) • tail v := by
      rw [tail_smul, smul_smul, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
      congr 1
      have h2 : conj c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [map_mul]
      change _ = ((‖c‖ ^ 2 : ℝ) : ℂ) * _
      rw [← h2]
      ring
    rw [h1, size_smul, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ h, one_mul]

theorem tail_flip (u : ℤˣ) (v : Fin 3 → ℂ) : tail (flip u v) = ((u : ℤ) : ℝ) • tail v := by
  ext i; fin_cases i <;> simp [tail, flip]

theorem value_flip (u : ℤˣ) (v : Fin 3 → ℂ) : value (flip u v) = rep u (value v) := by
  have h1 : ‖tail (flip u v)‖ = ‖tail v‖ := by
    rw [tail_flip]
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  have h0 : flip u v 0 = v 0 := rfl
  have h2 : size (flip u v) = size v := by rw [size, size, h1, h0]
  refine rep_ext ?_ ?_
  · change (size (flip u v))⁻¹ * (‖flip u v 0‖ ^ 2 - ‖tail (flip u v)‖ ^ 2) =
      (size v)⁻¹ * (‖v 0‖ ^ 2 - ‖tail v‖ ^ 2)
    rw [h2, h1, h0]
  · change (size (flip u v))⁻¹ • (2 * conj (flip u v 0)) • tail (flip u v) =
      ((u : ℤ) : ℝ) • (size v)⁻¹ • (2 * conj (v 0)) • tail v
    rw [h2, h0, tail_flip, smul_comm _ ((u : ℤ) : ℝ), smul_comm _ ((u : ℤ) : ℝ)]

/-- **The equivariant map** from the projective plane to the unit sphere of `ℝ ⊕ ℂ²`. -/
def collapse : C(Source, Target) where
  toFun x := ⟨value (Projectivization.rep x), mem_sphere_zero_iff_norm.2
    (norm_value (Projectivization.rep_ne_zero x))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Projectivization.continuous_iff.2 ?_) _
    have h : Continuous fun v : {v : Fin 3 → ℂ // v ≠ 0} => value v := by
      have h1 : Continuous fun v : {v : Fin 3 → ℂ // v ≠ 0} => tail v := by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
        fin_cases i
        · exact (continuous_apply 1).comp continuous_subtype_val
        · exact (continuous_apply 2).comp continuous_subtype_val
      have h0 : Continuous fun v : {v : Fin 3 → ℂ // v ≠ 0} => v.1 0 :=
        (continuous_apply 0).comp continuous_subtype_val
      have h2 : Continuous fun v : {v : Fin 3 → ℂ // v ≠ 0} => (size v)⁻¹ :=
        Continuous.inv₀ ((h0.norm.pow 2).add (h1.norm.pow 2)) fun v => (size_pos v.2).ne'
      exact (WithLp.prod_continuous_toLp 2 _ _).comp
        ((h2.mul ((h0.norm.pow 2).sub (h1.norm.pow 2))).prodMk
          (h2.smul ((continuous_const.mul (Complex.continuous_conj.comp h0)).smul h1)))
    refine h.congr fun v => ?_
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v.1 v.2
    change value v = value (Projectivization.mk ℂ v.1 v.2).rep
    rw [← ha]
    exact (value_smul a.ne_zero v.1).symm

theorem coe_collapse_pt (v : Fin 3 → ℂ) (hv : v ≠ 0) : (collapse (pt v hv) : Rep) = value v := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  change value (Projectivization.mk ℂ v hv).rep = value v
  rw [← ha]
  exact value_smul a.ne_zero v

theorem isEquiv_collapse : IsEquiv rep collapse := fun u x => by
  obtain ⟨v, hv, rfl⟩ := exists_pt x
  rw [smul_pt, coe_collapse_pt, coe_collapse_pt, value_flip]

theorem collapse_smul (u : ℤˣ) (x : Source) : collapse (u • x) = u • collapse x :=
  Subtype.ext (isEquiv_collapse u x)

/-! ### The degree -/

/-- The point `[1 : 0 : 0]`. -/
def centre : Source := pt ![1, 0, 0] fun h => one_ne_zero (congrFun h 0)

/-- The complement of the line `z₀ = 0`: the points which are not mapped to `(-1, 0)`. -/
def affinePart : Set Source := {x | (collapse x : Rep).fst ≠ -1}

theorem isOpen_affinePart : IsOpen affinePart :=
  isOpen_ne.preimage ((WithLp.continuous_fst 2 _ _).comp
    (continuous_subtype_val.comp collapse.continuous))

theorem one_add_fst {v : Fin 3 → ℂ} (hv : v ≠ 0) :
    1 + (value v).fst = (size v)⁻¹ * (2 * ‖v 0‖ ^ 2) := by
  change 1 + (size v)⁻¹ * (‖v 0‖ ^ 2 - ‖tail v‖ ^ 2) = _
  have h3 : (size v)⁻¹ * size v = 1 := inv_mul_cancel₀ (size_pos hv).ne'
  rw [size] at h3 ⊢
  linear_combination -h3

/-- The coordinates `w / z₀` are determined by the value of the map. -/
theorem smul_tail_eq {v : Fin 3 → ℂ} (hv : v ≠ 0) (h0 : v 0 ≠ 0) :
    (1 + (value v).fst)⁻¹ • (value v).snd = (v 0)⁻¹ • tail v := by
  rw [one_add_fst hv]
  change ((size v)⁻¹ * (2 * ‖v 0‖ ^ 2))⁻¹ • (size v)⁻¹ • (2 * conj (v 0)) • tail v = _
  have h1 := size_pos hv
  have h2 : (‖v 0‖ ^ 2 : ℝ) ≠ 0 := by positivity
  rw [smul_smul, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  congr 1
  have h3 : v 0 * conj (v 0) = ((‖v 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h4 : ((size v)⁻¹ * (2 * ‖v 0‖ ^ 2))⁻¹ * (size v)⁻¹ = (2 * ‖v 0‖ ^ 2)⁻¹ := by
    field_simp
  rw [h4]
  change (((2 * ‖v 0‖ ^ 2)⁻¹ : ℝ) : ℂ) * _ = _
  have h5 : ((‖v 0‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h2
  rw [Complex.ofReal_inv, Complex.ofReal_mul, ← h3]
  rw [← h3] at h5
  have h6 : conj (v 0) ≠ 0 := right_ne_zero_of_mul h5
  push_cast
  field_simp

theorem apply_zero_ne {v : Fin 3 → ℂ} (hv : v ≠ 0) (h : pt v hv ∈ affinePart) : v 0 ≠ 0 := by
  intro h0
  refine h ?_
  rw [coe_collapse_pt]
  have h1 := one_add_fst hv
  rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero] at h1
  linarith

theorem injOn_collapse : InjOn collapse affinePart := by
  intro x hx y hy h
  obtain ⟨v, hv, rfl⟩ := exists_pt x
  obtain ⟨w, hw, rfl⟩ := exists_pt y
  have hv0 := apply_zero_ne hv hx
  have hw0 := apply_zero_ne hw hy
  have h1 : value v = value w := by rw [← coe_collapse_pt v hv, h, coe_collapse_pt]
  have h2 : (v 0)⁻¹ • tail v = (w 0)⁻¹ • tail w := by
    rw [← smul_tail_eq hv hv0, h1, smul_tail_eq hw hw0]
  have h3 : (v 0)⁻¹ * v 1 = (w 0)⁻¹ * w 1 :=
    congrArg (fun a : EuclideanSpace ℂ (Fin 2) => a 0) h2
  have h4 : (v 0)⁻¹ * v 2 = (w 0)⁻¹ * w 2 :=
    congrArg (fun a : EuclideanSpace ℂ (Fin 2) => a 1) h2
  refine pt_eq_pt_iff.2 ⟨v 0 * (w 0)⁻¹, ?_⟩
  ext i
  fin_cases i
  · simp [hw0]
  · change v 0 * (w 0)⁻¹ * w 1 = v 1
    rw [mul_assoc, ← h3, mul_inv_cancel_left₀ hv0]
  · change v 0 * (w 0)⁻¹ * w 2 = v 2
    rw [mul_assoc, ← h4, mul_inv_cancel_left₀ hv0]

theorem centre_mem : centre ∈ affinePart := by
  change (collapse centre : Rep).fst ≠ -1
  rw [centre, coe_collapse_pt]
  intro h
  have h1 := one_add_fst (v := ![1, 0, 0]) fun h => one_ne_zero (congrFun h 0)
  rw [h] at h1
  have h2 := size_pos (v := ![1, 0, 0]) fun h => one_ne_zero (congrFun h 0)
  have h3 : (0 : ℝ) < (size ![1, 0, 0])⁻¹ * (2 * ‖(![1, 0, 0] : Fin 3 → ℂ) 0‖ ^ 2) := by
    rw [Matrix.cons_val_zero, norm_one]
    positivity
  rw [← h1] at h3
  norm_num at h3

/-- **The degree of the map** is `1` or `-1`, for all manifold structures and orientations of the
source and of the target. Here `X` and `Y` are homeomorphic to the projective plane and to `S⁴`. -/
theorem degree_collapse {X Y E F : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F Y]
    {n : ℕ} (oX : HomologicalOrientation X E n) (oY : HomologicalOrientation Y F n)
    (hE : finrank ℝ E = n) (hF : finrank ℝ F = n) (e : X ≃ₜ Source) (e' : Y ≃ₜ Target)
    (f : C(X, Y)) (h : ∀ x, e' (f x) = collapse (e x)) :
    oX.degree oY hE f = 1 ∨ oX.degree oY hE f = -1 := by
  classical
  let p : X := e.symm centre
  have hp : e p = centre := e.apply_symm_apply _
  have hpU : p ∈ e ⁻¹' affinePart := by
    rw [mem_preimage, hp]
    exact centre_mem
  have hinj : InjOn f (e ⁻¹' affinePart) := fun x hx y hy hxy => e.injective
    (injOn_collapse hx hy (by rw [← h, ← h, hxy]))
  have hfib : f ⁻¹' {f p} = {p} := by
    refine Subset.antisymm (fun x (hx : f x = f p) => ?_) (singleton_subset_iff.2 rfl)
    have h1 : collapse (e x) = collapse (e p) := by rw [← h, ← h, hx]
    refine hinj ?_ hpU hx
    change (collapse (e x) : Rep).fst ≠ -1
    rw [h1]
    exact hpU
  have hfin : (f ⁻¹' {f p}).Finite := hfib ▸ finite_singleton _
  have hs : hfin.toFinset = {p} := by
    ext x
    rw [Finite.mem_toFinset, hfib]
    simp
  have hU : IsOpen (e ⁻¹' affinePart) := isOpen_affinePart.preimage e.continuous
  have hloc : IsLocalHomeomorphOn f (e ⁻¹' affinePart) :=
    (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).2 fun x hx =>
      ⟨_, hU.mem_nhds hx, hU.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn
        f.continuous.continuousOn hinj (hE.trans hF.symm)⟩
  rw [oX.degree_eq_sum_localIndex oY hE hF f.continuous.isProperMap hfin, hs, Finset.sum_singleton]
  exact oX.localIndex_eq_one_or_eq_neg_one_of_isLocalHomeomorphOn oY hF hloc hpU

/-- **The degree of the equivariant map** is `1` or `-1`, for all choices of the manifold structure
and of the orientations. -/
theorem deg_collapse (r : FixedRow rep Source (⊥ : Subgroup ℤˣ)) :
    r.deg collapse isEquiv_collapse = 1 ∨ r.deg collapse isEquiv_collapse = -1 := by
  have := r.connectedSpace
  let e' := (fixedSphereEquiv (ρ := rep) coe_smul (⊥ : Subgroup ℤˣ)).symm.trans
    (fixedSubMulActionBotHomeomorph ℤˣ Target)
  have : ConnectedSpace (sphere (0 : fixedVec rep (⊥ : Subgroup ℤˣ)) 1) :=
    BoundaryDegree.connectedSpace_sphere (m := r.m)
  exact degree_collapse r.o r.oS r.finrank_eq finrank_euclideanSpace_fin
    (fixedSubMulActionBotHomeomorph ℤˣ Source) e' _ fun x => Subtype.ext rfl

/-- The orientations of the projective plane and of the sphere are concordant with the action. -/
theorem normalizerConcordant (r : FixedRow rep Source (⊥ : Subgroup ℤˣ)) :
    r.NormalizerConcordant := by
  intro n hn φ
  obtain ⟨ε, -, h, -⟩ := r.exists_sign_translate r hn
  have h1 := h (fixedMap ⊥ collapse isEquiv_collapse)
  rw [translateMap_fixedMap hn] at h1
  change r.deg collapse isEquiv_collapse = ε * r.deg collapse isEquiv_collapse at h1
  have h2 : ε = 1 := by rcases deg_collapse r with h3 | h3 <;> rw [h3] at h1 <;> linarith
  rw [h, h2, one_mul]

/-- The projective plane and the sphere are orientable. -/
theorem nonempty_fixedRow : Nonempty (FixedRow rep Source (⊥ : Subgroup ℤˣ)) := by
  have : Fact (finrank ℝ (fixedVec rep (⊥ : Subgroup ℤˣ)) = 3 + 1 + 1) := ⟨finrank_fixedVec_bot⟩
  obtain ⟨o⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := Source)
    finrank_model
  obtain ⟨oV⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := fixedVec rep (⊥ : Subgroup ℤˣ)) finrank_fixedVec_bot
  let e := fixedSubMulActionBotHomeomorph ℤˣ Source
  let _ : ChartedSpace (Fin 2 → ℂ) (fixedSubMulAction (⊥ : Subgroup ℤˣ) Source) :=
    e.symm.chartedSpace
  exact ⟨{
    E := Fin 2 → ℂ
    connectedSpace := e.symm.surjective.connectedSpace e.symm.continuous
    m := 3
    finrank_eq := finrank_model
    o := o.comap e.isOpenEmbedding
    oS := EquivHopf.sphereBoundaryOrientation (m := 3) oV }⟩

/-- The point `(1, 0)` of the sphere. -/
def pole : Target := ⟨WithLp.toLp 2 (1, 0), by
  rw [mem_sphere_zero_iff_norm, WithLp.prod_norm_eq_of_L2]
  simp⟩

theorem smul_pole (u : ℤˣ) : u • pole = pole :=
  Subtype.ext (rep_ext rfl (smul_zero _))

/-! ### The coefficients -/

theorem isPGroup_units : IsPGroup 2 ℤˣ :=
  IsPGroup.of_card (n := 1) (by rw [Nat.card_eq_fintype_card, Fintype.card_units_int, pow_one])

/-- The coefficients of the free orbits in the row of the trivial group are even. -/
theorem two_dvd_orbitCoeff {K : Subgroup ℤˣ} (hK : K = ⊥) {T : Type} [NormedAddCommGroup T]
    [InnerProductSpace ℝ T] [FiniteDimensional ℝ T] {a : Source} {τ : LinearTube Source T K a}
    (r : FixedRow rep Source (⊥ : Subgroup ℤˣ)) (D : NormalModel τ rep) :
    (2 : ℤ) ∣ r.orbitCoeff D := by
  refine r.dvd_orbitCoeff isPGroup_units D ?_
  rintro rfl
  have h : (-1 : ℤˣ) ∈ (⊥ : Subgroup ℤˣ) := hK ▸ Subgroup.mem_top _
  exact absurd (Subgroup.mem_bot.1 h) (by decide)

/-- There is a normal model at a point with trivial isotropy group. -/
theorem exists_normalModel : ∃ (T : Type) (_ : NormedAddCommGroup T) (_ : InnerProductSpace ℝ T)
    (_ : FiniteDimensional ℝ T) (τ : LinearTube Source T (⊥ : Subgroup ℤˣ) freePoint),
    Nonempty (NormalModel τ rep) := by
  obtain ⟨T, i₁, i₂, i₃, τ, -⟩ := isLocallyLinear_source freePoint
  rw [stabilizer_freePoint] at τ
  have h1 : τ.fix = ⊤ := eq_top_iff.2 fun t _ => LinearTube.mem_fix.2 fun k => by
    rw [Subsingleton.elim k 1, map_one]
    rfl
  have h2 : finrank ℝ T = 4 := (finrank_eq_of_isOpenEmbedding τ.isOpenEmbedding).trans finrank_model
  have h3 : finrank ℝ (τ.fix × ℝ) = finrank ℝ (fixedVec rep (⊥ : Subgroup ℤˣ)) := by
    rw [Module.finrank_prod, finrank_self, h1, finrank_top, h2, finrank_fixedVec_bot]
  exact ⟨T, i₁, i₂, i₃, τ, ⟨{
    A := ContinuousLinearEquiv.ofFinrankEq h3
    c := 0
    c_smul := fun k t => (map_zero _).symm
    c_mem := fun t => zero_mem _
    c_add := fun t u _ => rfl
    mem_of_c_eq_zero := fun t _ => h1 ▸ Submodule.mem_top }⟩⟩

end TopComb.ProjectiveCollapse
