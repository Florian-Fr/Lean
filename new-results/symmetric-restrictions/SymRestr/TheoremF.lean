module

public import SymRestr.BodyFields
public import SymRestr.PlaneRotations
public import SymRestr.SignChanges
public import SymRestr.TheoremAUpper
public import SymRestr.TorusLower

/-!
# Theorem F: continuous fields of convex bodies

For every `k ≥ 2` there is `C_k` such that for `n ≥ C_k m ε^{-(k-1)/2}` any continuous fields
`K₁, …, Kₘ` of convex bodies over the Grassmannian of `k`-dimensional subspaces of `ℝⁿ` have a
common subspace `V` on which every `Kᵢ(V)` is within the factor `1 + ε` of the unit ball of a norm
with a large symmetry group: the torus `SO(W₁) × … × SO(Wₛ)` for fields over the oriented subspaces
and `k = 2s`, and the sign changes in an orthonormal basis for fields over the unoriented subspaces.

The forms of Lemma 6.2 for the squared distances to normalized polar bodies
(`SymRestr.exists_body_forms`) give three fields of forms of degrees `O(ε^{-1/2})` for every `Kᵢ`.
Theorem A and its analogue for sign changes give a subspace on which all of them are invariant.

* `SymRestr.weightDegree_le`, `SymRestr.signDegree_le`: `D_d(s) ≤ C(d + 2s - 1, 2s - 1)` and
  `D^±_d(k) ≤ C(d + k - 1, k - 1)`;
* `SymRestr.exists_torus_norms`, `SymRestr.exists_sign_norms`: the two parts for given forms;
* `SymRestr.theorem_F`: Theorem F without the optimality for `k = 2`, which is in the module
  `SymRestr.TheoremFOrder`.
-/

@[expose] public section

noncomputable section

open Set Module

namespace SymRestr

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

/-! ### The numbers of forms -/

theorem choose_le_pow (d j : ℕ) : (d + j).choose j ≤ (d + 1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : (d + j + 1).choose (j + 1) * (j + 1) = (d + j + 1) * (d + j).choose j :=
      (Nat.add_one_mul_choose_eq (d + j) j).symm
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos j)
    change (d + j + 1).choose (j + 1) * (j + 1) ≤ (d + 1) ^ (j + 1) * (j + 1)
    rw [h1, pow_succ]
    calc (d + j + 1) * (d + j).choose j ≤ ((d + 1) * (j + 1)) * (d + 1) ^ j :=
          Nat.mul_le_mul (by nlinarith) ih
      _ = _ := by ring

/-- `D_d(s) ≤ C(d + 2s - 1, 2s - 1)`. -/
theorem weightDegree_le (d s : ℕ) [NeZero s] :
    weightDegree d s ≤ (d + (2 * s - 1)).choose (2 * s - 1) := by
  have hs : 0 < s := Nat.pos_of_neZero s
  have h1 := ncard_activePairs (d := d) (0 : Fin s)
  rw [ncard_weight_ne_zero] at h1
  have h2 : (activePairs s d 0).ncard ≤ {m : ExpPair s | m.degree = d}.ncard :=
    ncard_le_ncard (fun m h => h.1) (finite_degree_eq s d)
  rw [ncard_degree_eq, Fintype.card_sum, Fintype.card_fin,
    show s + s + d - 1 = d + (2 * s - 1) by omega, Nat.choose_symm_add] at h2
  omega

/-- `D^±_d(k) ≤ C(d + k - 1, k - 1)`. -/
theorem signDegree_le (d k : ℕ) [NeZero k] :
    signDegree d k ≤ (d + (k - 1)).choose (k - 1) := by
  have hk : 0 < k := Nat.pos_of_neZero k
  have h1 : {α : Fin k → ℕ | ∑ i, α i = d ∧ Odd (α 0)} ⊆
      (fun m : Fin k →₀ ℕ => (m : Fin k → ℕ)) '' {m | m.degree = d} := by
    rintro α ⟨h, -⟩
    exact ⟨Finsupp.equivFunOnFinite.symm α, (Finsupp.degree_eq_sum _).trans h, rfl⟩
  have hfin : {m : Fin k →₀ ℕ | m.degree = d}.Finite :=
    finite_of_ncard_pos (by
      rw [ncard_degree_eq, Fintype.card_fin]
      exact Nat.choose_pos (by omega))
  refine (ncard_le_ncard h1 (hfin.image _)).trans ((ncard_image_le hfin).trans (le_of_eq ?_))
  rw [ncard_degree_eq, Fintype.card_fin, show k + d - 1 = d + (k - 1) by omega,
    Nat.choose_symm_add]

theorem bodyDegree_le (r : ℕ) (t : Option (Fin 2)) : bodyDegree r t ≤ 2 * r + 2 := by
  match t with
  | none => simp [bodyDegree]
  | some e =>
    have := e.2
    simp only [bodyDegree]
    omega

theorem sum_degree_le {m r N j : ℕ} (D : ℕ → ℕ) (hD : ∀ d, D d ≤ (d + j).choose j)
    (σ : Fin N ≃ Fin m × Option (Fin 2)) :
    ∑ i, D (bodyDegree r (σ i).2) ≤ m * (3 * (2 * r + 3) ^ j) := by
  have hN : N = m * 3 := by
    have := Fintype.card_congr σ
    simpa using this
  refine (Finset.sum_le_card_nsmul _ _ ((2 * r + 3) ^ j) fun i _ => ?_).trans (le_of_eq ?_)
  · exact (hD _).trans ((choose_le_pow _ _).trans
      (Nat.pow_le_pow_left (Nat.succ_le_succ (bodyDegree_le r _)) j))
  · rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul, hN, mul_assoc]

/-! ### Symmetric members of the fields -/

section Members

variable {k n m r : ℕ} {ε : ℝ} {Φ : ∀ t, CenteredBody k → Form (𝔼 k) (bodyDegree r t)}

theorem neg_mem_signGroup (k : ℕ) : LinearIsometryEquiv.neg ℝ ∈ signGroup k :=
  ⟨fun _ => -1, LinearIsometryEquiv.ext fun y => by
    ext i
    rw [signIsometry_apply]
    simp⟩

theorem neg_mem_torusGroup (s : ℕ) : LinearIsometryEquiv.neg ℝ ∈ torusGroup s :=
  ⟨fun _ => Circle.exp Real.pi, LinearIsometryEquiv.ext fun y => by
    ext i
    rw [torusRotation_apply, Circle.coe_exp, Complex.exp_pi_mul_I]
    simp⟩

/-- The torus of the rotations of the coordinates of `ℂˢ`, acting on `U` through an isometry
`a : U → ℂˢ`. -/
def conjTorus {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {s : ℕ}
    (a : U ≃ₗᵢ[ℝ] CSpace s) : Subgroup (U ≃ₗᵢ[ℝ] U) where
  carrier := {g | (a.symm.trans g).trans a ∈ torusGroup s}
  mul_mem' {g h} hg hh := by
    have h1 : (a.symm.trans (g * h)).trans a =
        ((a.symm.trans g).trans a) * ((a.symm.trans h).trans a) :=
      LinearIsometryEquiv.ext fun z =>
        congrArg (fun y => a (g y)) (a.symm_apply_apply (h (a.symm z))).symm
    change _ ∈ torusGroup s
    rw [h1]
    exact (torusGroup s).mul_mem hg hh
  one_mem' := by
    have h1 : (a.symm.trans (1 : U ≃ₗᵢ[ℝ] U)).trans a = (1 : CSpace s ≃ₗᵢ[ℝ] CSpace s) :=
      LinearIsometryEquiv.ext fun z => (a.apply_symm_apply z : a (a.symm z) = z)
    change _ ∈ torusGroup s
    rw [h1]
    exact (torusGroup s).one_mem
  inv_mem' {g} hg := by
    have h1 : (a.symm.trans g⁻¹).trans a = ((a.symm.trans g).trans a)⁻¹ := rfl
    change _ ∈ torusGroup s
    rw [h1]
    exact (torusGroup s).inv_mem hg

section Conj

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {s : ℕ}
  (a : U ≃ₗᵢ[ℝ] CSpace s)

theorem mem_conjTorus {g : U ≃ₗᵢ[ℝ] U} :
    g ∈ conjTorus a ↔ (a.symm.trans g).trans a ∈ torusGroup s := Iff.rfl

theorem neg_mem_conjTorus : LinearIsometryEquiv.neg ℝ ∈ conjTorus a := by
  have h1 : (a.symm.trans (LinearIsometryEquiv.neg ℝ)).trans a = LinearIsometryEquiv.neg ℝ :=
    LinearIsometryEquiv.ext fun z => by
      change a (-a.symm z) = -z
      rw [map_neg, a.apply_symm_apply]
  rw [mem_conjTorus, h1]
  exact neg_mem_torusGroup s

theorem conj_mem_conjTorus (t : Fin s → Circle) :
    (a.trans (torusRotation s t)).trans a.symm ∈ conjTorus a := by
  have h1 : (a.symm.trans ((a.trans (torusRotation s t)).trans a.symm)).trans a =
      torusRotation s t := LinearIsometryEquiv.ext fun z => by
    change a (a.symm (torusRotation s t (a (a.symm z)))) = _
    rw [a.apply_symm_apply, a.apply_symm_apply]
  rw [mem_conjTorus, h1]
  exact ⟨t, rfl⟩

end Conj

/-- The forms `Φ` of a convex body in `ℝᵏ` encode it up to the factor `1 + ε` for all groups of
linear isometries that contain `-1`. -/
def EncodesInvariance (ε : ℝ) (Φ : ∀ t, CenteredBody k → Form (𝔼 k) (bodyDegree r t)) : Prop :=
  ∀ (K : CenteredBody k) (G : Subgroup (𝔼 k ≃ₗᵢ[ℝ] 𝔼 k)), LinearIsometryEquiv.neg ℝ ∈ G →
    (∀ t, IsInvariant G (Φ t K)) → ∃ ν : 𝔼 k → ℝ, IsNorm ν ∧ (∀ g ∈ G, ∀ y, ν (g y) = ν y) ∧
      ∀ y, ν y ≤ K.gauge y ∧ K.gauge y ≤ (1 + ε) * ν y

/-- **Sign changes.** For `n ≥ k + 3m (2r + 3)^{k-1}` any continuous fields of convex bodies over
`G_k(ℝⁿ)` have a common member `V` with norms that are invariant under the sign changes in an
orthonormal basis of `V` and within the factor `1 + ε` of the bodies. -/
theorem exists_sign_norms (hk : 0 < k) (hΦ : ∀ t, Continuous (Φ t))
    (hΦg : ∀ t (K K' : CenteredBody k) (g : 𝔼 k ≃ₗᵢ[ℝ] 𝔼 k), (∀ y, K'.gauge y = K.gauge (g y)) →
      ∀ y, Φ t K' y = Φ t K (g y)) (hΦe : EncodesInvariance ε Φ)
    (hn : k + m * (3 * (2 * r + 3) ^ (k - 1)) ≤ n) (K : Fin m → UnorientedBodyField (𝔼 n) k) :
    ∃ (V : {V : Submodule ℝ (𝔼 n) // finrank ℝ V = k}) (b : OrthonormalBasis (Fin k) ℝ V.1)
      (ν : Fin m → V.1 → ℝ), ∀ i, IsNorm (ν i) ∧
        (∀ (σ : Fin k → ℤˣ) (c : Fin k → ℝ),
          ν i (∑ j, (((σ j : ℤ) : ℝ) * c j) • b j) = ν i (∑ j, c j • b j)) ∧
        ∀ y, ν i y ≤ (K i).gauge V y ∧ (K i).gauge V y ≤ (1 + ε) * ν i y := by
  have : NeZero k := ⟨hk.ne'⟩
  let σ := (Fintype.equivFin (Fin m × Option (Fin 2))).symm
  obtain ⟨X, hX⟩ := sign_restriction (k := k) (n := n)
    (d := fun i => bodyDegree r (σ i).2)
    ((Nat.add_le_add_left (sum_degree_le (fun d => signDegree d k)
      (fun d => signDegree_le d k) σ) k).trans hn)
    fun i => (K (σ i).1).toFormField hk (Φ (σ i).2) (hΦ _) (hΦg _)
  have hX' (i : Fin m) (t : Option (Fin 2)) :
      IsInvariant (signGroup k) (Φ t ((K i).pull X)) := by
    obtain ⟨j, hj⟩ := σ.surjective (i, t)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hj
    intro g hg y
    have h1 := hX j g hg y
    rwa [UnorientedBodyField.restrict_toFormField,
      UnorientedBodyField.restrict_toFormField] at h1
  choose ν hν hνG hνK using fun i => hΦe _ (signGroup k) (neg_mem_signGroup k) (hX' i)
  let e := imageSubspaceEquiv finrank_euclideanSpace_fin X
  refine ⟨imageSubspace finrank_euclideanSpace_fin X, (EuclideanSpace.basisFun (Fin k) ℝ).map e,
    fun i y => ν i (e.symm y), fun i => ⟨(hν i).comp_isometry e.symm, fun σ c => ?_, fun y => ?_⟩⟩
  · have h1 (c : Fin k → ℝ) : e.symm (∑ j, c j • (EuclideanSpace.basisFun (Fin k) ℝ).map e j) =
        WithLp.toLp 2 c := by
      simp only [OrthonormalBasis.map_apply, ← map_smul, ← map_sum,
        LinearIsometryEquiv.symm_apply_apply]
      ext l
      simp [Finset.sum_apply, Pi.single_apply]
    beta_reduce
    rw [h1, h1]
    refine Eq.trans (congrArg (ν i) ?_) (hνG i _ ⟨σ, rfl⟩ (WithLp.toLp 2 c))
    ext j
    rw [signIsometry_apply]
  · obtain ⟨z, rfl⟩ := e.surjective y
    beta_reduce
    rw [e.symm_apply_apply, ← (K i).gauge_pull]
    exact hνK i z

/-- **Torus symmetry.** For `n ≥ 2s + 3m (2r + 3)^{2s-1}` any continuous fields of convex bodies
over `G_{2s}⁺(ℝⁿ)` have a common member `V` with an isometry `A : ℂˢ → V` and norms that are
invariant under the rotations of the coordinates of `ℂˢ` and within the factor `1 + ε` of the
bodies. -/
theorem exists_torus_norms {s : ℕ} (hs : 0 < s)
    {Φ : ∀ t, CenteredBody (2 * s) → Form (𝔼 (2 * s)) (bodyDegree r t)}
    (hΦ : ∀ t, Continuous (Φ t))
    (hΦg : ∀ t (K K' : CenteredBody (2 * s)) (g : 𝔼 (2 * s) ≃ₗᵢ[ℝ] 𝔼 (2 * s)),
      (∀ y, K'.gauge y = K.gauge (g y)) → ∀ y, Φ t K' y = Φ t K (g y))
    (hΦe : EncodesInvariance ε Φ) (hn : 2 * s + m * (3 * (2 * r + 3) ^ (2 * s - 1)) ≤ n)
    (K : Fin m → BodyField (𝔼 n) (2 * s)) :
    ∃ (V : OrientedSubspace (𝔼 n) (2 * s)) (A : CSpace s ≃ₗᵢ[ℝ] V.space)
      (ν : Fin m → V.space → ℝ), ∀ i, IsNorm (ν i) ∧
        (∀ t z, ν i (A (torusRotation s t z)) = ν i (A z)) ∧
        ∀ y, ν i y ≤ (K i).gauge V y ∧ (K i).gauge V y ≤ (1 + ε) * ν i y := by
  have : NeZero s := ⟨hs.ne'⟩
  have hk : 0 < 2 * s := by omega
  let a : 𝔼 (2 * s) ≃ₗᵢ[ℝ] CSpace s :=
    ((stdOrthonormalBasis ℝ (CSpace s)).reindex (finCongr (finrank_cspace s))).repr.symm
  let σ := (Fintype.equivFin (Fin m × Option (Fin 2))).symm
  obtain ⟨X, hX⟩ := theorem_A_fields (s := s) (n := n)
    (d := fun i => bodyDegree r (σ i).2)
    ((Nat.add_le_add_left (sum_degree_le (fun d => weightDegree d s)
      (fun d => weightDegree_le d s) σ) _).trans hn)
    (Orientation.map (Fin (2 * s)) a.toLinearEquiv (stdOrientation (2 * s)))
    fun i => (K (σ i).1).toFormField hk (Φ (σ i).2) (hΦ _) (hΦg _)
  set Y := X.comp a.toLinearIsometry with hY
  have hX' (i : Fin m) (t : Option (Fin 2)) : IsInvariant (conjTorus a) (Φ t ((K i).pull Y)) := by
    obtain ⟨j, hj⟩ := σ.surjective (i, t)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hj
    have h0 (y : 𝔼 (2 * s)) : Φ (σ j).2 ((K (σ j).1).pull Y) y = ((K (σ j).1).toFormField hk
        (Φ (σ j).2) (hΦ _) (hΦg _)).restrict (finrank_cspace s) (Orientation.map (Fin (2 * s))
          a.toLinearEquiv (stdOrientation (2 * s))) X (a y) := by
      rw [← FormField.restrict_comp _ _ _ finrank_euclideanSpace_fin (stdOrientation (2 * s)) a rfl]
      exact ((K (σ j).1).restrict_toFormField hk _ _ _ Y y).symm
    intro g hg y
    rw [h0, h0, ← hX j _ hg (a y)]
    refine congrArg _ ?_
    change a (g y) = a (g (a.symm (a y)))
    rw [a.symm_apply_apply]
  choose ν hν hνG hνK using fun i => hΦe _ (conjTorus a) (neg_mem_conjTorus a) (hX' i)
  let e := imageEquiv finrank_euclideanSpace_fin (stdOrientation (2 * s)) Y
  refine ⟨.image finrank_euclideanSpace_fin (stdOrientation (2 * s)) Y, a.symm.trans e,
    fun i y => ν i (e.symm y), fun i => ⟨(hν i).comp_isometry e.symm, fun t z => ?_, fun y => ?_⟩⟩
  · change ν i (e.symm (e (a.symm _))) = ν i (e.symm (e (a.symm z)))
    rw [e.symm_apply_apply, e.symm_apply_apply]
    have h1 := hνG i _ (conj_mem_conjTorus a t) (a.symm z)
    change ν i (a.symm (torusRotation s t (a (a.symm z)))) = _ at h1
    rwa [a.apply_symm_apply] at h1
  · obtain ⟨z, rfl⟩ := e.surjective y
    beta_reduce
    rw [e.symm_apply_apply, ← (K i).gauge_pull]
    exact hνK i z

end Members

/-- A norm on `ℂ` that is invariant under rotations is a multiple of the absolute value. -/
theorem eq_mul_norm_of_torus {ν : CSpace 1 → ℝ} (hν : IsNorm ν)
    (h : ∀ t z, ν (torusRotation 1 t z) = ν z) (z : CSpace 1) : ν z = ν (coordVec 0 1) * ‖z‖ := by
  have h1 : z = ‖z‖ • torusRotation 1 (fun _ => Circle.exp (Complex.arg (z 0))) (coordVec 0 1) := by
    have hz : z = coordVec 0 (z 0) := by
      ext j
      rw [Subsingleton.elim j 0]
      simp
    have hn : ‖z‖ = ‖z 0‖ := by
      conv_lhs => rw [hz]
      exact norm_coordVec _ _
    ext j
    rw [Subsingleton.elim j 0, hn, PiLp.smul_apply, torusRotation_apply, Circle.coe_exp]
    simp
  conv_lhs => rw [h1]
  rw [hν.smul, h, abs_norm, mul_comm]

/-! ### Theorem F -/

/-- **Theorem F.** For every `k ≥ 2` there is a constant `C` such that the following holds for all
`m ≥ 1`, `0 < ε ≤ 1` and `n ≥ C m ε^{-(k-1)/2}`.

(i) If `k = 2s`, then for any continuous fields `K₁, …, Kₘ` of convex bodies over `G_k⁺(ℝⁿ)` there
are `V`, an orthogonal decomposition `V = W₁ ⊕ … ⊕ Wₛ` into planes, and norms `νᵢ` on `V`, invariant
under `SO(W₁) × … × SO(Wₛ)`, with `νᵢ(y) ≤ ‖y‖_{Kᵢ(V)} ≤ (1 + ε) νᵢ(y)` for `y ∈ V`. For `k = 2` the
norms are Euclidean: `νᵢ(y) = cᵢ|y|`.

(ii) For any continuous fields `K₁, …, Kₘ` of convex bodies over `G_k(ℝⁿ)` there are `V`, an
orthonormal basis `b` of `V`, and norms `νᵢ` on `V`, invariant under the sign changes of the
coordinates in this basis, with the same inequalities. -/
theorem theorem_F {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (ε : ℝ), 1 ≤ m → 0 < ε → ε ≤ 1 →
      C * m * ε ^ (-(((k : ℝ) - 1) / 2)) ≤ n →
      (∀ s, k = 2 * s → ∀ K : Fin m → BodyField (𝔼 n) k,
        ∃ (V : OrientedSubspace (𝔼 n) k) (W : Fin s → Submodule ℝ V.space)
          (ν : Fin m → V.space → ℝ), IsPlaneDecomposition W ∧ ∀ i, IsNorm (ν i) ∧
            (∀ g, IsPlaneRotation W g → ∀ y, ν i (g y) = ν i y) ∧
            (∀ y, ν i y ≤ (K i).gauge V y ∧ (K i).gauge V y ≤ (1 + ε) * ν i y) ∧
            (k = 2 → ∃ c : ℝ, 0 < c ∧ ∀ y, ν i y = c * ‖y‖)) ∧
      ∀ K : Fin m → UnorientedBodyField (𝔼 n) k,
        ∃ (V : {V : Submodule ℝ (𝔼 n) // finrank ℝ V = k}) (b : OrthonormalBasis (Fin k) ℝ V.1)
          (ν : Fin m → V.1 → ℝ), ∀ i, IsNorm (ν i) ∧
            (∀ (σ : Fin k → ℤˣ) (c : Fin k → ℝ),
              ν i (∑ j, (((σ j : ℤ) : ℝ) * c j) • b j) = ν i (∑ j, c j • b j)) ∧
            ∀ y, ν i y ≤ (K i).gauge V y ∧ (K i).gauge V y ≤ (1 + ε) * ν i y := by
  obtain ⟨A, hA, hforms⟩ := exists_body_forms hk
  refine ⟨k + 3 * (2 * A + 3) ^ (k - 1), by positivity, fun m n ε hm hε hε1 hn => ?_⟩
  obtain ⟨r, hr, Φ, hΦ, hΦg, hΦe⟩ := hforms ε hε hε1
  set a := ε ^ (-(1 / 2) : ℝ) with ha
  have ha1 : 1 ≤ a := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1 (by norm_num)
  have ha2 : ε ^ (-(((k : ℝ) - 1) / 2)) = a ^ (k - 1) := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hε.le, Nat.cast_sub (by omega), Nat.cast_one]
    congr 1
    ring
  have hn' : k + m * (3 * (2 * r + 3) ^ (k - 1)) ≤ n := by
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h1 : (2 * r + 3 : ℝ) ^ (k - 1) ≤ (2 * A + 3) ^ (k - 1) * a ^ (k - 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
    have h2 : (k : ℝ) ≤ k * m * a ^ (k - 1) := by
      rw [mul_assoc]
      exact le_mul_of_one_le_right (by positivity)
        (one_le_mul_of_one_le_of_one_le hm' (one_le_pow₀ ha1))
    have h3 : (k + m * (3 * (2 * r + 3) ^ (k - 1)) : ℝ) ≤ n := by
      refine le_trans ?_ hn
      rw [ha2]
      have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ m * 3)
      linear_combination h2 + h4
    exact_mod_cast h3
  refine ⟨?_, exists_sign_norms (by omega) hΦ hΦg hΦe hn'⟩
  rintro s rfl K
  obtain ⟨V, B, ν, hν⟩ := exists_torus_norms (by omega) hΦ hΦg hΦe hn' K
  refine ⟨V, coordPlane B, ν, isPlaneDecomposition_coordPlane B, fun i =>
    ⟨(hν i).1, fun g hg y => ?_, (hν i).2.2, fun h2 => ?_⟩⟩
  · obtain ⟨t, ht⟩ := hg.exists_torusRotation
    obtain ⟨z, rfl⟩ := B.surjective y
    rw [ht, (hν i).2.1]
  · obtain rfl : s = 1 := by omega
    have h1 := eq_mul_norm_of_torus ((hν i).1.comp_isometry B) (hν i).2.1
    refine ⟨ν i (B (coordVec 0 1)), (hν i).1.pos _ fun h => ?_, fun y => ?_⟩
    · have h3 := (B.norm_map (coordVec 0 1)).trans (norm_coordVec 0 1)
      rw [h] at h3
      simp at h3
    · obtain ⟨z, rfl⟩ := B.surjective y
      rw [B.norm_map]
      exact h1 z

end SymRestr
