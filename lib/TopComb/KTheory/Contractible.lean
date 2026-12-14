module

public import TopComb.KTheory.Excision
public import Mathlib.Topology.Homotopy.Contractible

@[expose] public section

/-!
# K-theory of contractible spaces, and pairs with a contractible subspace

A projection matrix `Q` of rank `m` is `Vᴴ V` for a partial isometry `V` with `V Vᴴ = 1_m`
(spectral theorem), so a constant family of projections is trivial. On a compact contractible
space every family of projections is homotopic to a constant one, hence `K(A) = ℤ`, detected by
the rank (Atiyah, *K-Theory*, §2.1).

If `A` is a closed contractible subspace of a compact Hausdorff space `X`, then
`K(X, A) → K(X)` is injective (in the exact sequence `K⁻¹(A) → K(X, A) → K(X)`, `K⁻¹(A) = 0`;
Atiyah, *K-Theory*, §2.4). A class with image zero is represented by `(p, q, v)` with `p ≅ q`
over `X`, and then, after adding `(1 - p, 1 - p, 1 - p)`, by `(1, 1, g)` with `g : A → U(N)`.
Contracting `A`, the family `g` is joined to a constant by a path `t ↦ g_t` of unitary families;
for `s` near `t`, `g_s g_tᴴ` is uniformly close to `1`, so it extends to an invertible family on
`X` (Tietze extension and a radial retraction), and the set of `t` for which `g_t` extends to an
invertible family is open and closed. The polar decomposition `G (Gᴴ G)^{-1/2}` makes the
extension unitary, so `(1, 1, g)` is trivial. Together with `K(A) = ℤ`, this splits
`K(X) ≅ ℤ ⊕ K(X, A)`.

* `TopComb.KTheory.exists_partialIsometry_of_isProj`: `Q = Vᴴ V`, `V Vᴴ = 1_m`;
* `TopComb.KTheory.Proj.exists_toK_eq_natCast_of_const`: constant families are trivial;
* `TopComb.KTheory.K.eq_rankAt_of_contractible`: on a compact contractible space, every class is
  its rank;
* `TopComb.KTheory.exists_isUnit_extension_of_contractible`: on a closed contractible subspace, a
  continuous family of unitary matrices extends to a continuous family of invertible matrices;
* `TopComb.KTheory.exists_unitary_extension_of_contractible`: … and of unitary matrices;
* `TopComb.KTheory.KRel.toK_injective_of_contractible`: `K(X, A) → K(X)` is injective;
* `TopComb.KTheory.KRel.contractibleSplit`: `K(X) ≃+ ℤ × K(X, A)`, `a ↦ (rank a, r)` with
  `a = rank a + [r]`.
-/

noncomputable section

namespace TopComb.KTheory

open Matrix Set Topology

/-! ### Constant families of projections -/

section Const

variable {N : ℕ}

theorem diagonal_eq_zero_or_one {d : Fin N → ℂ} (h : diagonal d * diagonal d = diagonal d)
    (i : Fin N) : d i = 0 ∨ d i = 1 := by
  have := congr_fun (congr_fun h i) i
  rw [diagonal_mul_diagonal, diagonal_apply_eq, diagonal_apply_eq] at this
  rcases mul_eq_zero.1 (show d i * (d i - 1) = 0 by linear_combination this) with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.1 h1)

theorem conjTranspose_mul_eq_diagonal_of_subtype {d : Fin N → ℂ} (hd01 : ∀ i, d i = 0 ∨ d i = 1)
    (E : Matrix {i : Fin N // d i = 1} (Fin N) ℂ)
    (hE : ∀ x i, E x i = if x.1 = i then 1 else 0) : Eᴴ * E = diagonal d := by
  refine Matrix.ext fun i i' => ?_
  rw [Matrix.mul_apply, diagonal_apply]
  simp only [conjTranspose_apply, hE]
  rw [← Finset.sum_subtype (Finset.univ.filter fun k => d k = 1) (p := fun k => d k = 1)
    (by simp) (f := fun k => star (if k = i then (1 : ℂ) else 0) * if k = i' then 1 else 0)]
  simp only [Finset.sum_filter]
  by_cases hii : i = i'
  · subst hii
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
    rcases hd01 i with h | h <;> simp [h]
  · simp only [hii, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases h1 : x = i
    · subst h1
      simp [hii]
    · simp [h1]

theorem mul_conjTranspose_eq_one_of_subtype {d : Fin N → ℂ}
    (E : Matrix {i : Fin N // d i = 1} (Fin N) ℂ)
    (hE : ∀ x i, E x i = if x.1 = i then 1 else 0) : E * Eᴴ = 1 := by
  refine Matrix.ext fun j j' => ?_
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [conjTranspose_apply, hE]
  by_cases hjj : j = j'
  · subst hjj
    rw [Finset.sum_eq_single j.1 (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  · simp only [hjj, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h1 : j.1 = i
    · subst h1
      have : ¬ (j'.1 = j.1) := fun h2 => hjj (Subtype.ext h2.symm)
      simp [this]
    · simp [h1]

/-- A projection matrix `Q` is `Vᴴ V` for a matrix `V` with `V Vᴴ = 1` (spectral theorem). -/
theorem exists_partialIsometry_of_isProj {Q : Mat N} (hQ : Q * Q = Q) (hQsa : Qᴴ = Q) :
    ∃ (s : Fin N → Prop) (_ : DecidablePred s) (V : Matrix {i // s i} (Fin N) ℂ),
      Vᴴ * V = Q ∧ V * Vᴴ = 1 := by
  have hH : Q.IsHermitian := hQsa
  set U : Matrix (Fin N) (Fin N) ℂ := (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
    with hU
  set d : Fin N → ℂ := RCLike.ofReal ∘ hH.eigenvalues with hd
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hspec : Q = U * diagonal d * Uᴴ := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hdiag : Uᴴ * Q * U = diagonal d := by
    rw [hspec]
    calc Uᴴ * (U * diagonal d * Uᴴ) * U = Uᴴ * U * diagonal d * (Uᴴ * U) := by
          simp only [Matrix.mul_assoc]
      _ = diagonal d := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
  have hD : diagonal d * diagonal d = diagonal d := by
    rw [← hdiag]
    calc Uᴴ * Q * U * (Uᴴ * Q * U) = Uᴴ * Q * (U * Uᴴ) * Q * U := by
          simp only [Matrix.mul_assoc]
      _ = Uᴴ * Q * U := by rw [hUU', Matrix.mul_one, Matrix.mul_assoc Uᴴ Q Q, hQ]
  have hd01 := diagonal_eq_zero_or_one hD
  obtain ⟨E, hE⟩ : ∃ E : Matrix {i : Fin N // d i = 1} (Fin N) ℂ,
      ∀ x i, E x i = if x.1 = i then 1 else 0 := ⟨Matrix.of fun x i => if x.1 = i then 1 else 0,
    fun _ _ => rfl⟩
  refine ⟨fun i => d i = 1, inferInstance, E * Uᴴ, ?_, ?_⟩
  · rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ,
      conjTranspose_mul_eq_diagonal_of_subtype hd01 E hE, hspec, Matrix.mul_assoc]
  · rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ,
      hUU, Matrix.one_mul, mul_conjTranspose_eq_one_of_subtype E hE]

/-- A constant family of projections is trivial. -/
theorem Proj.exists_toK_eq_natCast_of_const {X : Type*} [TopologicalSpace X] (P : Proj X N)
    (x₀ : X) (hP : ∀ x, P x = P x₀) : ∃ m : ℕ, P.toK = m := by
  obtain ⟨s, _, V, hV1, hV2⟩ := exists_partialIsometry_of_isProj (P.mul_self x₀)
    (P.conjTranspose_eq x₀)
  let e := Fintype.equivFin {i // s i}
  refine ⟨Fintype.card {i // s i}, ?_⟩
  rw [← Proj.toK_one]
  refine Proj.toK_eq_of_mvnEquiv ?_
  have h1 : MvNEquiv P (fun _ : X => (1 : Matrix {i // s i} {i // s i} ℂ)) :=
    ⟨P.mul_self, fun _ => Matrix.one_mul 1, fun _ => V, continuous_const,
      fun x => by rw [hP x, hV1], fun _ => hV2⟩
  refine (h1.trans (mvnEquiv_reindex continuous_const (fun _ => Matrix.one_mul 1)
    (fun _ => conjTranspose_one) e)).congr_right fun x => ?_
  rw [reindex_apply, submatrix_one_equiv]
  rfl

end Const

/-! ### `K(A) = ℤ` for a compact contractible space -/

section KContractible

variable {X : Type*} [TopologicalSpace X]

theorem K.exists_eq_intCast_of_contractible [CompactSpace X] [ContractibleSpace X] (a : K X) :
    ∃ n : ℤ, a = n := by
  obtain ⟨x₀, hF⟩ := id_nullhomotopic X
  have hpull : pull (ContinuousMap.id X) = pull (ContinuousMap.const X x₀) :=
    pull_eq_of_homotopic hF
  obtain ⟨N, P, n, rfl⟩ := K.exists_eq_toK_sub_natCast a
  obtain ⟨m, hm⟩ := (P.comp (ContinuousMap.const X x₀)).exists_toK_eq_natCast_of_const x₀
    fun _ => rfl
  refine ⟨m - n, ?_⟩
  have hP : P.toK = m := by
    rw [← RingHom.id_apply P.toK, ← pull_id, hpull, pull_toK, hm]
  rw [hP]
  push_cast
  rfl

/-- On a compact contractible space, every class is its rank. -/
theorem K.eq_rankAt_of_contractible [CompactSpace X] [ContractibleSpace X] (x₀ : X) (a : K X) :
    a = (K.rankAt x₀ a : K X) := by
  obtain ⟨n, rfl⟩ := K.exists_eq_intCast_of_contractible a
  rw [map_intCast, Int.cast_id]

end KContractible

/-! ### Extension of families of invertible matrices from a contractible subspace -/

section Extension

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem norm_one_matrix_le_one : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self (1 : Matrix n n ℂ)
  rw [conjTranspose_one, Matrix.one_mul] at h
  nlinarith [norm_nonneg (1 : Matrix n n ℂ)]

theorem norm_conjTranspose_le_one {u : Matrix n n ℂ} (hu : u * uᴴ = 1) : ‖uᴴ‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self uᴴ
  rw [conjTranspose_conjTranspose, hu] at h
  nlinarith [norm_one_matrix_le_one (n := n), norm_nonneg uᴴ]

theorem isUnit_of_norm_sub_one_lt {g : Matrix n n ℂ} (h : ‖g - 1‖ < 1) : IsUnit g := by
  have := (Units.oneSub (1 - g) (by rwa [norm_sub_rev])).isUnit
  rwa [Units.val_oneSub, sub_sub_cancel] at this

variable {X : Type*} [TopologicalSpace X] {A : Set X}

/-- A continuous family of matrices within `1/2` of the identity on a closed subset of a normal
space extends to one within `1/2` of the identity (Tietze extension and a radial retraction). -/
theorem exists_extension_norm_sub_one_le [NormalSpace X] (hA : IsClosed A)
    (h : A → Matrix n n ℂ) (hc : Continuous h) (hh : ∀ a, ‖h a - 1‖ ≤ 1 / 2) :
    ∃ H : X → Matrix n n ℂ, Continuous H ∧ (∀ x, ‖H x - 1‖ ≤ 1 / 2) ∧ ∀ a : A, H a = h a := by
  obtain ⟨E, hE, hEA⟩ := exists_matrix_extension hA (fun a => h a - 1) (hc.sub continuous_const)
  have hpos : ∀ x, 0 < max (1 / 2 : ℝ) ‖E x‖ := fun x =>
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨fun x => 1 + (((1 / 2 : ℝ) / max (1 / 2) ‖E x‖ : ℝ) : ℂ) • E x, ?_, fun x => ?_,
    fun a => ?_⟩
  · refine continuous_const.add ((Complex.continuous_ofReal.comp ?_).smul hE)
    exact continuous_const.div (continuous_const.max hE.norm) fun x => (hpos x).ne'
  · rw [add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_of_nonneg
      (div_nonneg (by norm_num) (hpos x).le), div_mul_eq_mul_div, div_le_iff₀ (hpos x)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  · have hEa : ‖E a‖ ≤ 1 / 2 := by rw [hEA a]; exact hh a
    show 1 + (((1 / 2 : ℝ) / max (1 / 2) ‖E a‖ : ℝ) : ℂ) • E a = h a
    rw [max_eq_left hEa, div_self (by norm_num), Complex.ofReal_one, one_smul, hEA a,
      add_sub_cancel]

/-- A continuous family of invertible matrices that is unitary on a subset `A` has a continuous
unitary part `G (Gᴴ G)^{-1/2}` (polar decomposition), equal to `G` on `A`. -/
theorem exists_unitary_of_isUnit (G : X → Matrix n n ℂ) (hG : Continuous G)
    (hu : ∀ x, IsUnit (G x)) (hA : ∀ a : A, (G a)ᴴ * G a = 1) :
    ∃ U : X → Matrix n n ℂ, Continuous U ∧ (∀ x, (U x)ᴴ * U x = 1) ∧
      (∀ x, U x * (U x)ᴴ = 1) ∧ ∀ a : A, U a = G a := by
  have hinv : ∀ x, (G x)⁻¹ * G x = 1 := fun x =>
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (hu x))
  have hinv' : ∀ x, G x * (G x)⁻¹ = 1 := fun x =>
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (hu x))
  have hcorner : ∀ x, CornerInv 1 (G x) (G x)⁻¹ := fun x =>
    ⟨hinv x, hinv' x, Matrix.one_mul _, Matrix.mul_one _, Matrix.one_mul _, Matrix.mul_one _⟩
  have hs : Continuous fun x => cfc invSqrt ((G x)ᴴ * G x) := by
    refine Continuous.cfc_of_mem_nhdsSet invSqrt (s := Ioi 0) ?_
      (hG.matrix_conjTranspose.matrix_mul hG) (fun x => isHermitian_conjTranspose_mul_self _)
      (Real.continuous_sqrt.continuousOn.inv₀ fun _ ht => (Real.sqrt_pos.mpr ht).ne')
    exact isOpen_Ioi.mem_nhdsSet.mpr (iUnion_subset fun x =>
      spectrum_conjTranspose_mul_self_subset_Ioi (hinv x))
  have hpol : ∀ x, (G x * cfc invSqrt ((G x)ᴴ * G x))ᴴ * (G x * cfc invSqrt ((G x)ᴴ * G x)) = 1 ∧
      (G x * cfc invSqrt ((G x)ᴴ * G x)) * (G x * cfc invSqrt ((G x)ᴴ * G x))ᴴ = 1 := fun x => by
    have := polar_corner (Matrix.one_mul 1) conjTranspose_one (hcorner x)
    simpa only [sub_self, add_zero] using this
  refine ⟨fun x => G x * cfc invSqrt ((G x)ᴴ * G x), hG.matrix_mul hs, fun x => (hpol x).1,
    fun x => (hpol x).2, fun a => ?_⟩
  show G a * cfc invSqrt ((G a)ᴴ * G a) = G a
  rw [hA a, cfc_invSqrt_one, Matrix.mul_one]

/-- **Extension from a contractible subspace.** On a closed, compact, contractible subspace `A`
of a normal space, a continuous family of unitary matrices extends to a continuous family of
invertible matrices on the whole space. -/
theorem exists_isUnit_extension_of_contractible [NormalSpace X] (hA : IsClosed A)
    [CompactSpace A] [ContractibleSpace A] (g : A → Matrix n n ℂ) (hg : Continuous g)
    (hgu : ∀ a, (g a)ᴴ * g a = 1) :
    ∃ G : X → Matrix n n ℂ, Continuous G ∧ (∀ x, IsUnit (G x)) ∧ ∀ a : A, G a = g a := by
  obtain ⟨a₀, ⟨F⟩⟩ := id_nullhomotopic A
  let gC : C(A, Matrix n n ℂ) := ⟨g, hg⟩
  let Φ : C(unitInterval, C(A, Matrix n n ℂ)) := (gC.comp F.toContinuousMap).curry
  have hΦ : ∀ t a, Φ t a = g (F (t, a)) := fun _ _ => rfl
  have hΦu : ∀ t a, Φ t a * (Φ t a)ᴴ = 1 := fun t a => by
    rw [hΦ]
    exact mul_eq_one_comm.mp (hgu _)
  have hΦu' : ∀ t a, (Φ t a)ᴴ * Φ t a = 1 := fun t a => by
    rw [hΦ]
    exact hgu _
  let S : Set unitInterval :=
    {t | ∃ G : X → Matrix n n ℂ, Continuous G ∧ (∀ x, IsUnit (G x)) ∧ ∀ a : A, G a = Φ t a}
  have step : ∀ s t, t ∈ S → dist (Φ s) (Φ t) < 1 / 2 → s ∈ S := by
    rintro s t ⟨G, hG, hGu, hGA⟩ hst
    have hnear : ∀ a, ‖Φ s a * (Φ t a)ᴴ - 1‖ ≤ 1 / 2 := fun a => by
      have e : Φ s a * (Φ t a)ᴴ - 1 = (Φ s a - Φ t a) * (Φ t a)ᴴ := by
        rw [Matrix.sub_mul, hΦu]
      rw [e]
      calc ‖(Φ s a - Φ t a) * (Φ t a)ᴴ‖ ≤ ‖Φ s a - Φ t a‖ * ‖(Φ t a)ᴴ‖ := norm_mul_le _ _
        _ ≤ (1 / 2) * 1 := by
          refine mul_le_mul ?_ (norm_conjTranspose_le_one (hΦu t a)) (norm_nonneg _)
            (by norm_num)
          rw [← dist_eq_norm]
          exact (ContinuousMap.dist_apply_le_dist (f := Φ s) (g := Φ t) a).trans hst.le
        _ = 1 / 2 := mul_one _
    obtain ⟨H, hH, hHn, hHA⟩ := exists_extension_norm_sub_one_le hA
      (fun a => Φ s a * (Φ t a)ᴴ) (((Φ s).continuous).matrix_mul
        (Φ t).continuous.matrix_conjTranspose) hnear
    refine ⟨fun x => H x * G x, hH.matrix_mul hG, fun x => ?_, fun a => ?_⟩
    · exact (isUnit_of_norm_sub_one_lt ((hHn x).trans_lt (by norm_num))).mul (hGu x)
    · show H a * G a = Φ s a
      rw [hHA a, hGA a, Matrix.mul_assoc, hΦu' t a, Matrix.mul_one]
  have hopen : IsOpen S := Metric.isOpen_iff.2 fun t ht => by
    obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 Φ.continuous t (1 / 2) (by norm_num)
    exact ⟨δ, hδ, fun s hs => step s t ht (h s hs)⟩
  have hclosed : IsClosed S := isOpen_compl_iff.1 <| Metric.isOpen_iff.2 fun t ht => by
    obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 Φ.continuous t (1 / 2) (by norm_num)
    exact ⟨δ, hδ, fun s hs hsS => ht (step t s hsS (by rw [dist_comm]; exact h s hs))⟩
  have h1 : (1 : unitInterval) ∈ S := by
    refine ⟨fun _ => g a₀, continuous_const, fun _ => ?_, fun a => ?_⟩
    · exact (isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse (hgu a₀))
    · rw [hΦ, F.apply_one]
      rfl
  have hS : S = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨1, h1⟩
  obtain ⟨G, hG, hGu, hGA⟩ : (0 : unitInterval) ∈ S := hS ▸ mem_univ _
  refine ⟨G, hG, hGu, fun a => ?_⟩
  rw [hGA, hΦ, F.apply_zero]
  rfl

/-- On a closed, compact, contractible subspace `A` of a normal space, a continuous family of
unitary matrices extends to a continuous family of unitary matrices on the whole space. -/
theorem exists_unitary_extension_of_contractible [NormalSpace X] (hA : IsClosed A)
    [CompactSpace A] [ContractibleSpace A] (g : A → Matrix n n ℂ) (hg : Continuous g)
    (hgu : ∀ a, (g a)ᴴ * g a = 1) :
    ∃ U : X → Matrix n n ℂ, Continuous U ∧ (∀ x, (U x)ᴴ * U x = 1) ∧
      (∀ x, U x * (U x)ᴴ = 1) ∧ ∀ a : A, U a = g a := by
  obtain ⟨G, hG, hGu, hGA⟩ := exists_isUnit_extension_of_contractible hA g hg hgu
  obtain ⟨U, hU, h1, h2, hUA⟩ := exists_unitary_of_isUnit (A := A) G hG hGu fun a => by
    rw [hGA]; exact hgu a
  exact ⟨U, hU, h1, h2, fun a => (hUA a).trans (hGA a)⟩

end Extension

/-! ### `K(X, A) → K(X)` is injective for contractible `A` -/

section Injective

variable {X : Type*} [TopologicalSpace X] {A : Set X}

namespace Triple

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem conjTranspose_mul_add_one_sub {p u : Matrix ι ι ℂ} (hpp : p * p = p) (hpsa : pᴴ = p)
    (huu : uᴴ * u = p) (hpu : p * u = u) :
    (u + (1 - p))ᴴ * (u + (1 - p)) = 1 := by
  have hup' : uᴴ * p = uᴴ := by rw [← hpsa, ← conjTranspose_mul, hpu]
  rw [conjTranspose_add, conjTranspose_sub, conjTranspose_one, hpsa]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, huu, hup', hpu, hpp]
  abel

omit [DecidableEq κ] in
/-- **Difference elements over a contractible subspace.** If `A` is a closed, compact,
contractible subspace of a normal space and `p ≅ q` over `X`, then `(p, q, v)` has class zero:
after adding `(1 - p, 1 - p, 1 - p)` it is isomorphic to `(1, 1, g)` with `g = wᴴ v + 1 - p`
unitary on `A`, and `g` extends to a unitary family on `X`. -/
theorem cls_eq_zero_of_mvnEquiv_of_contractible [NormalSpace X] (hA : IsClosed A)
    [CompactSpace A] [ContractibleSpace A] (L : Triple X A ι κ) (h : MvNEquiv L.p L.q) :
    L.cls = 0 := by
  obtain ⟨-, -, w, hw, hw1, hw2⟩ := h
  have hwp : ∀ x, w x * L.p x = w x := fun x =>
    mul_eq_of_conjTranspose_mul_self (hw1 x) (L.p_mul_self x)
  have hqw : ∀ x, L.q x * w x = w x := fun x =>
    mul_eq_of_mul_conjTranspose_self (hw2 x) (L.q_mul_self x)
  have hpw : ∀ x, L.p x * (w x)ᴴ = (w x)ᴴ := fun x => by
    rw [← L.p_conjTranspose x, ← conjTranspose_mul, hwp]
  -- the unitary `g = wᴴ v + 1 - p` on `A`
  let u : A → Matrix ι ι ℂ := fun a => (w a)ᴴ * L.v a
  have huu : ∀ a, (u a)ᴴ * u a = L.p a := fun a => by
    simp only [u, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (w a), hw2, q_mul_v, L.v_left]
  have hup : ∀ a : A, u a * L.p a = u a := fun a => by
    simp only [u]
    rw [Matrix.mul_assoc, v_mul_p]
  have hpu : ∀ a : A, L.p a * u a = u a := fun a => by
    simp only [u]
    rw [← Matrix.mul_assoc, hpw]
  let g : A → Matrix ι ι ℂ := fun a => u a + (1 - L.p a)
  have hgc : Continuous g :=
    ((hw.comp continuous_subtype_val).matrix_conjTranspose.matrix_mul L.continuous_v).add
      (continuous_const.sub (L.continuous_p.comp continuous_subtype_val))
  have hgu : ∀ a, (g a)ᴴ * g a = 1 := fun a =>
    conjTranspose_mul_add_one_sub (L.p_mul_self a) (L.p_conjTranspose a) (huu a) (hpu a)
  have hgu' : ∀ a, g a * (g a)ᴴ = 1 := fun a => mul_eq_one_comm.mp (hgu a)
  obtain ⟨U, hU, hU1, hU2, hUA⟩ := exists_unitary_extension_of_contractible hA g hgc hgu
  -- the difference element `(1, 1, g)` is trivial
  let T : Triple X A ι ι :=
    { p := fun _ => 1
      q := fun _ => 1
      v := g
      continuous_p := continuous_const
      continuous_q := continuous_const
      continuous_v := hgc
      p_mul_self := fun _ => Matrix.one_mul 1
      p_conjTranspose := fun _ => conjTranspose_one
      q_mul_self := fun _ => Matrix.one_mul 1
      q_conjTranspose := fun _ => conjTranspose_one
      v_left := hgu
      v_right := hgu' }
  have hT : T.IsTrivial := ⟨U, hU, hU1, hU2, hUA⟩
  -- `L ⊕ (1 - p, 1 - p, 1 - p)` is isomorphic to `(1, 1, g)`
  have hiso : T.Iso (L.sum L.complP) := by
    refine Iso.symm ⟨fun x => fromCols (L.p x) (1 - L.p x),
      fun x => fromCols (w x)ᴴ (1 - L.p x),
      continuous_fromCols L.continuous_p (continuous_const.sub L.continuous_p),
      continuous_fromCols hw.matrix_conjTranspose (continuous_const.sub L.continuous_p),
      fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun a => ?_⟩
    · rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols]
      show _ = fromBlocks (L.p x) 0 0 (1 - L.p x)
      rw [conjTranspose_sub, conjTranspose_one, L.p_conjTranspose, L.p_mul_self]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, L.p_mul_self,
        sub_self, sub_zero]
    · rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows,
        conjTranspose_sub, conjTranspose_one, L.p_conjTranspose, L.p_mul_self]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, L.p_mul_self,
        sub_self, sub_zero]
      show L.p x + (1 - L.p x) = 1
      abel
    · rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols]
      show _ = fromBlocks (L.q x) 0 0 (1 - L.p x)
      rw [conjTranspose_conjTranspose, conjTranspose_sub, conjTranspose_one, L.p_conjTranspose,
        hw2]
      have h1 : w x * (1 - L.p x) = 0 := by rw [Matrix.mul_sub, hwp, Matrix.mul_one, sub_self]
      have h2 : (1 - L.p x) * (w x)ᴴ = 0 := by
        rw [Matrix.sub_mul, hpw, Matrix.one_mul, sub_self]
      rw [h1, h2]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, L.p_mul_self,
        sub_self, sub_zero]
    · rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows,
        conjTranspose_conjTranspose, conjTranspose_sub, conjTranspose_one, L.p_conjTranspose, hw1]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, L.p_mul_self,
        sub_self, sub_zero]
      show L.p x + (1 - L.p x) = 1
      abel
    · show g a * fromCols (L.p a) (1 - L.p a) =
        fromCols (w a)ᴴ (1 - L.p a) * fromBlocks (L.v a) 0 0 (1 - L.p a)
      rw [fromCols_mul_fromBlocks, mul_fromCols]
      have h1 : g a * L.p a = u a := by
        simp only [g, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, L.p_mul_self, sub_self,
          add_zero, hup]
      have h2 : g a * (1 - L.p a) = 1 - L.p a := by
        rw [Matrix.mul_sub, Matrix.mul_one, h1]
        simp only [g]
        abel
      rw [h1, h2]
      simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, L.p_mul_self, sub_self, sub_zero]
      rfl
  have h0 := cls_eq_zero_of_isTrivial (hT.of_iso hiso)
  rwa [cls_sum, cls_eq_zero_of_isTrivial (isTrivial_complP L), add_zero] at h0

end Triple

namespace KRel

/-- **`K(X, A) → K(X)` is injective for a closed contractible subspace `A`** of a normal space
with `A` compact (the group `K⁻¹(A)` vanishes; Atiyah, *K-Theory*, §2.4). -/
theorem toK_injective_of_contractible [NormalSpace X] (hA : IsClosed A) [CompactSpace A]
    [ContractibleSpace A] : Function.Injective (toK : KRel X A →+ K X) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨n, m, L, rfl⟩ := exists_eq_cls hA x
  rw [toK_cls, Triple.toK, sub_eq_zero, Proj.toK_eq_toK_iff] at hx
  obtain ⟨j, h⟩ := hx
  let E : Triple X A (Fin j) (Fin j) := Triple.ofProj (Proj.one X j)
  have hE : E.cls = 0 := Triple.cls_eq_zero_of_isTrivial (Triple.isTrivial_ofProj _)
  have hmvn : MvNEquiv (L.sum E).p (L.sum E).q :=
    (((L.mvnEquiv_pProj.fromBlocks (Proj.one X j).mvnEquiv_refl).trans
      (Proj.mvnEquiv_fromBlocks _ _)).trans h).trans
      ((L.mvnEquiv_qProj.fromBlocks (Proj.one X j).mvnEquiv_refl).trans
        (Proj.mvnEquiv_fromBlocks _ _)).symm
  have := Triple.cls_eq_zero_of_mvnEquiv_of_contractible hA (L.sum E) hmvn
  rwa [Triple.cls_sum, hE, add_zero] at this

/-- The homomorphism `ℤ × K(X, A) → K(X)`, `(n, r) ↦ n + [r]`. -/
def splitHom (X : Type*) [TopologicalSpace X] (A : Set X) : ℤ × KRel X A →+ K X :=
  (Int.castAddHom (K X)).comp (AddMonoidHom.fst _ _) + toK.comp (AddMonoidHom.snd _ _)

theorem splitHom_apply (n : ℤ) (r : KRel X A) : splitHom X A (n, r) = n + toK r := rfl

variable [CompactSpace X] [T2Space X]

theorem splitHom_bijective (hA : IsClosed A) [ContractibleSpace A] :
    Function.Bijective (splitHom X A) := by
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  refine ⟨(injective_iff_map_eq_zero _).2 fun ⟨n, r⟩ h => ?_, fun a => ?_⟩
  · rw [splitHom_apply] at h
    have hn : n = 0 := by
      have h1 := congrArg (fun b => K.rankAt a₀ (TopComb.KTheory.pull (incl A) b)) h
      rwa [map_add, pull_incl_toK, add_zero, map_zero, map_zero, map_intCast, map_intCast,
        Int.cast_id] at h1
    subst hn
    rw [Int.cast_zero, zero_add] at h
    rw [toK_injective_of_contractible hA (h.trans (map_zero _).symm)]
    rfl
  · have hr : TopComb.KTheory.pull (incl A) (a - (K.rankAt (a₀ : X) a : K X)) = 0 := by
      rw [map_sub, map_intCast, K.eq_rankAt_of_contractible a₀ (TopComb.KTheory.pull (incl A) a),
        K.rankAt_pull]
      exact sub_self _
    obtain ⟨r, hr⟩ := exists_toK_eq hr
    exact ⟨(K.rankAt (a₀ : X) a, r), by rw [splitHom_apply, hr, add_sub_cancel]⟩

/-- **Splitting off a contractible subspace.** For a closed contractible subspace `A` of a
compact Hausdorff space `X`, `K(X) ≃+ ℤ × K(X, A)`, `n + [r] ↤ (n, r)`. -/
def contractibleSplit (hA : IsClosed A) [ContractibleSpace A] : K X ≃+ ℤ × KRel X A :=
  (AddEquiv.ofBijective (splitHom X A) (splitHom_bijective hA)).symm

theorem contractibleSplit_symm_apply (hA : IsClosed A) [ContractibleSpace A] (n : ℤ)
    (r : KRel X A) : (contractibleSplit hA).symm (n, r) = n + toK r := rfl

theorem contractibleSplit_fst (hA : IsClosed A) [ContractibleSpace A] (a₀ : A) (a : K X) :
    (contractibleSplit hA a).1 = K.rankAt (a₀ : X) a := by
  have e : a = (contractibleSplit hA a).1 + toK (contractibleSplit hA a).2 := by
    rw [← contractibleSplit_symm_apply hA]
    simp
  have h0 : K.rankAt (a₀ : X) (toK (contractibleSplit hA a).2) = 0 := by
    rw [show (a₀ : X) = incl A a₀ from rfl, ← K.rankAt_pull, pull_incl_toK, map_zero]
  conv_rhs => rw [e]
  rw [map_add, map_intCast, Int.cast_id, h0, add_zero]

/-- Every class is `rank + [r]` for a relative class `r` on `(X, A)`. -/
theorem eq_rankAt_add_toK (hA : IsClosed A) [ContractibleSpace A] (a₀ : A) (a : K X) :
    a = K.rankAt (a₀ : X) a + toK (contractibleSplit hA a).2 := by
  rw [← contractibleSplit_fst hA a₀, ← contractibleSplit_symm_apply hA]
  simp

end KRel

end Injective

end TopComb.KTheory
