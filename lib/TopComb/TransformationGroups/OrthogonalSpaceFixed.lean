module

public import TopComb.TransformationGroups.BrieskornOrthogonal
public import TopComb.TransformationGroups.BrieskornVariety
public import TopComb.TransformationGroups.OrthogonalSpaceOver
public import TopComb.Cech.Spheres
public import TopComb.Cech.IntegralSpheres
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Data.ZMod.QuotientGroup

/-!
# Fixed point sets of `O(n)`-spaces with isotropy types `O(n)`, `O(n - 1)`, `O(n - 2)`

Theorem V.11.3 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 290, for an `O(n)`-space `M` whose isotropy groups are conjugate to `O(n)`,
`O(n - 1)` or `O(n - 2)`: if `M` is a mod `2` Čech cohomology sphere, then so is `M^{O(n)}`; if
`n` is even and `M` is an integral Čech cohomology sphere, then so is `M^{O(n)}` (when
`Ȟ*(M^{O(n)}; ℤ)` has finite type).

`O(n - k) ⊆ O(n)` is the subgroup `TopComb.orthogonalStabilizer n k` of the matrices fixing the
first `k` basis vectors. An element `A ∈ O(n)` fixing no nonzero vector lies in no conjugate of
`O(n - 1)` or `O(n - 2)`, so `M^A = M^{O(n)}` (`TopComb.fixedPoints_zpowers_eq`). For `A = -1`
(of order `2`) and, for `n = 2m` even and every prime `p`, for `A` the multiplication by
`e^{2πi/p}` on `ℝ²ᵐ = ℂᵐ` (of order `p`), Smith theory (Theorem III.7.11) gives the mod `p`
statements, and the integral statement follows from them (as in the proof of Theorem III.10.2).
Bredon's proof uses the diagonal subgroup `O(1)ⁿ` and, for `n` even, a maximal torus `T` with
Theorem III.10.2; the cyclic subgroups used here have the same fixed point sets.
-/

@[expose] public section

noncomputable section

open Set MulAction Matrix Module TopComb.Cech

namespace TopComb

universe u

variable {n : ℕ}

/-! ### `O(n - k) ⊆ O(n)` -/

variable (n) in
/-- **The subgroup `O(n - k)` of `O(n)`**: the matrices fixing the first `k` basis vectors. -/
def orthogonalStabilizer (k : ℕ) : Subgroup (orthogonalGroup (Fin n) ℝ) :=
  ⨅ (i : Fin n) (_ : (i : ℕ) < k),
    stabilizer (orthogonalGroup (Fin n) ℝ) (EuclideanSpace.single i (1 : ℝ))

/-- **An orthogonal matrix acting as the identity is the identity.** -/
theorem orthogonalGroup_eq_one_of_smul {A : orthogonalGroup (Fin n) ℝ}
    (h : ∀ v : EuclideanSpace ℝ (Fin n), A • v = v) : A = 1 := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  have := congrArg (fun w : EuclideanSpace ℝ (Fin n) => w i) (h (EuclideanSpace.single j 1))
  simp only [ofLp_orthogonalGroup_smul] at this
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm] using this

/-- **An element fixing no nonzero vector lies in no conjugate of `O(n - k)`**, `k ≥ 1`. -/
theorem not_mem_map_conj_orthogonalStabilizer (hn : 1 ≤ n) {k : ℕ} (hk : 1 ≤ k)
    {A : orthogonalGroup (Fin n) ℝ} (hA : ∀ v : EuclideanSpace ℝ (Fin n), A • v = v → v = 0)
    {H : Subgroup _}
    (a : orthogonalGroup (Fin n) ℝ) (hH : H.map (MulAut.conj a).toMonoidHom =
      orthogonalStabilizer n k) : A ∉ H := by
  intro hAH
  have hmem : (MulAut.conj a).toMonoidHom A ∈ orthogonalStabilizer n k :=
    hH ▸ Subgroup.mem_map_of_mem _ hAH
  let i₀ : Fin n := ⟨0, hn⟩
  have h0 := (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hmem i₀) (by simp [i₀]; omega) :
    _ ∈ stabilizer _ _)
  rw [mem_stabilizer_iff] at h0
  change (a * A * a⁻¹) • _ = _ at h0
  rw [mul_smul, mul_smul, smul_eq_iff_eq_inv_smul] at h0
  have := hA _ h0
  have h1 : (EuclideanSpace.single i₀ (1 : ℝ)) = 0 := by
    rw [← smul_zero a, ← this, smul_inv_smul]
  have := congrArg (fun w : EuclideanSpace ℝ (Fin n) => w i₀) h1
  simp at this

/-! ### The fixed point set of a cyclic subgroup -/

section Fixed

variable {M : Type u} [TopologicalSpace M] [MulAction (orthogonalGroup (Fin n) ℝ) M]

/-- The isotropy groups of `M` are conjugate to `O(n)`, `O(n - 1)` or `O(n - 2)`. -/
def HasOrthogonalIsotropy (n : ℕ) (M : Type u) [MulAction (orthogonalGroup (Fin n) ℝ) M] :
    Prop :=
  ∀ x : M, orbitTypeOf (orthogonalGroup (Fin n) ℝ) x ∈
    ({OrbitType.mk ⊤, OrbitType.mk (orthogonalStabilizer n 1),
      OrbitType.mk (orthogonalStabilizer n 2)} : Set (OrbitType (orthogonalGroup (Fin n) ℝ)))

omit [TopologicalSpace M] in
/-- **`M^A = M^{O(n)}`** for `A ∈ O(n)` fixing no nonzero vector, when the isotropy groups are
conjugate to `O(n)`, `O(n - 1)` or `O(n - 2)` (Bredon, the proof of Theorem V.11.3, p. 290). -/
theorem fixedPoints_zpowers_eq (hn : 1 ≤ n) (hM : HasOrthogonalIsotropy n M)
    {A : orthogonalGroup (Fin n) ℝ} (hA : ∀ v : EuclideanSpace ℝ (Fin n), A • v = v → v = 0) :
    fixedPoints (Subgroup.zpowers A) M = fixedPoints (orthogonalGroup (Fin n) ℝ) M := by
  ext x
  refine ⟨fun hx => ?_, fun hx g => hx g⟩
  have hAx : A ∈ stabilizer (orthogonalGroup (Fin n) ℝ) x :=
    hx ⟨A, Subgroup.mem_zpowers A⟩
  have htop : stabilizer (orthogonalGroup (Fin n) ℝ) x = ⊤ := by
    rcases hM x with h | h | h
    · exact orbitType_mk_eq_top_iff.1 h
    · obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 h
      exact absurd hAx (not_mem_map_conj_orthogonalStabilizer hn le_rfl hA a ha)
    · obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 h
      exact absurd hAx (not_mem_map_conj_orthogonalStabilizer hn one_le_two hA a ha)
  intro g
  exact (htop ▸ Subgroup.mem_top g : g ∈ stabilizer _ x)

theorem isPGroup_zpowers {p : ℕ} {A : orthogonalGroup (Fin n) ℝ} (hA : A ^ p = 1) :
    IsPGroup p (Subgroup.zpowers A) := fun g => by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 g.2
  refine ⟨1, Subtype.ext ?_⟩
  rw [pow_one, Subgroup.coe_pow, ← hk, ← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul,
    zpow_natCast, hA, _root_.one_zpow, Subgroup.coe_one]

theorem finite_zpowers_of_pow {p : ℕ} (hp : 0 < p) {A : orthogonalGroup (Fin n) ℝ}
    (hA : A ^ p = 1) : Finite (Subgroup.zpowers A) :=
  finite_zpowers.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨p, hp, hA⟩)

variable [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M] [T2Space M] [ParacompactSpace M]

/-- **Smith theory for `M^{O(n)}`**: for `A ∈ O(n)` of prime order `p` fixing no nonzero vector,
`M^{O(n)}` is empty or a mod `p` Čech cohomology sphere when `M` is. -/
theorem fixed_isModCohomologySphere_of_orthogonal (hn : 1 ≤ n) (hM : HasOrthogonalIsotropy n M)
    {p : ℕ} [Fact p.Prime] {A : orthogonalGroup (Fin n) ℝ} (hAp : A ^ p = 1)
    (hA : ∀ v : EuclideanSpace ℝ (Fin n), A • v = v → v = 0) (hX : Finitistic M) {m : ℕ}
    (hS : IsModCohomologySphere p M m) :
    IsEmpty (fixedPoints (orthogonalGroup (Fin n) ℝ) M) ∨
      ∃ r ≤ m, IsModCohomologySphere p (fixedPoints (orthogonalGroup (Fin n) ℝ) M) r := by
  have : Finite (Subgroup.zpowers A) :=
    finite_zpowers_of_pow (Fact.out : p.Prime).pos hAp
  have e := Homeomorph.setCongr (fixedPoints_zpowers_eq (M := M) hn hM hA)
  rcases fixed_isModCohomologySphere (isPGroup_zpowers hAp) hX hS with ⟨h, -⟩ | ⟨r, hr, h, -⟩
  · exact Or.inl (e.symm.toEquiv.isEmpty)
  · exact Or.inr ⟨r, hr, h.of_homeomorph e⟩

end Fixed

/-! ### Orthogonal matrices without fixed vectors -/

/-- **`-1 ∈ O(n)`** fixes no nonzero vector and has order `2`. -/
theorem exists_orthogonal_neg :
    ∃ A : orthogonalGroup (Fin n) ℝ,
      A ^ 2 = 1 ∧ ∀ v : EuclideanSpace ℝ (Fin n), A • v = v → v = 0 := by
  obtain ⟨A, hA⟩ := exists_orthogonalGroup_smul_eq
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n)))
  refine ⟨A, orthogonalGroup_eq_one_of_smul fun v => ?_, fun v hv => ?_⟩
  · rw [pow_two, mul_smul, hA, hA]
    simp
  · rw [hA] at hv
    change -v = v at hv
    rw [neg_eq_iff_add_eq_zero, ← two_smul ℝ] at hv
    exact (smul_eq_zero.1 hv).resolve_left two_ne_zero

/-- Multiplication by a complex number `ζ` of modulus `1` on `ℂᵐ`, a real linear isometry. -/
def complexRotation (m : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin m) where
  toFun v := ζ • v
  invFun v := ζ⁻¹ • v
  map_add' := smul_add ζ
  map_smul' c v := smul_comm ζ c v
  left_inv v := by
    have : ζ ≠ 0 := by rintro rfl; simp at hζ
    simp only [smul_smul, inv_mul_cancel₀ this, one_smul]
  right_inv v := by
    have : ζ ≠ 0 := by rintro rfl; simp at hζ
    simp only [smul_smul, mul_inv_cancel₀ this, one_smul]
  norm_map' v := by
    change ‖ζ • v‖ = ‖v‖
    rw [norm_smul, hζ, one_mul]

/-- **For `n = 2m` and a prime `p`, some `A ∈ O(n)` of order `p` fixes no nonzero vector**:
multiplication by `e^{2πi/p}` on `ℝ²ᵐ = ℂᵐ`. -/
theorem exists_orthogonal_rotation {m : ℕ} (hn : n = 2 * m) {p : ℕ} (hp : p.Prime) :
    ∃ A : orthogonalGroup (Fin n) ℝ,
      A ^ p = 1 ∧ ∀ v : EuclideanSpace ℝ (Fin n), A • v = v → v = 0 := by
  have hζ := Complex.isPrimitiveRoot_exp p hp.ne_zero
  set ζ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ1 : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one hp.ne_zero
  have hζne : ζ ≠ 1 := hζ.ne_one hp.one_lt
  have hdim : finrank ℝ (EuclideanSpace ℂ (Fin m)) = n := by
    rw [Brieskorn.finrank_euclideanSpace_complex, Fintype.card_fin, hn]
  let e : EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (stdOrthonormalBasis ℝ (EuclideanSpace ℂ (Fin m))).repr.trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hdim))
  obtain ⟨A, hA⟩ := exists_orthogonalGroup_smul_eq ((e.symm.trans (complexRotation m hζ1)).trans e)
  have hAk : ∀ (k : ℕ) v, (A ^ k) • v = e (ζ ^ k • e.symm v) := fun k => by
    induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro v
      rw [pow_succ', mul_smul, ih, hA]
      change e (ζ • e.symm (e (ζ ^ k • e.symm v))) = _
      rw [LinearIsometryEquiv.symm_apply_apply, smul_smul, pow_succ']
  refine ⟨A, orthogonalGroup_eq_one_of_smul fun v => ?_, fun v hv => ?_⟩
  · rw [hAk, hζ.pow_eq_one, one_smul, LinearIsometryEquiv.apply_symm_apply]
  · rw [hA] at hv
    change e (ζ • e.symm v) = v at hv
    have h2 : ζ • e.symm v = e.symm v := by
      have := congrArg e.symm hv
      rwa [LinearIsometryEquiv.symm_apply_apply] at this
    have h3 : (ζ - 1) • e.symm v = 0 := by rw [sub_smul, h2, one_smul, sub_self]
    have h4 : e.symm v = 0 := (smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hζne)
    simpa using congrArg e h4

/-! ### Theorem V.11.3 -/

variable {M : Type u} [TopologicalSpace M] [MulAction (orthogonalGroup (Fin n) ℝ) M]
  [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M] [T2Space M] [ParacompactSpace M]

/-- **Theorem V.11.3, mod `2`** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem V.11.3, p. 290): let `M` be a paracompact finitistic `O(n)`-space, `n ≥ 1`, with
isotropy groups conjugate to `O(n)`, `O(n - 1)` or `O(n - 2)`. If `M` is a mod `2` Čech
cohomology `m`-sphere, then `M^{O(n)}` is a mod `2` Čech cohomology `r`-sphere for some
`-1 ≤ r ≤ m` (the `(-1)`-sphere being empty). -/
theorem fixed_isModCohomologySphere_two (hn : 1 ≤ n) (hM : HasOrthogonalIsotropy n M)
    (hX : Finitistic M) {m : ℕ} (hS : IsModCohomologySphere 2 M m) :
    IsEmpty (fixedPoints (orthogonalGroup (Fin n) ℝ) M) ∨
      ∃ r ≤ m, IsModCohomologySphere 2 (fixedPoints (orthogonalGroup (Fin n) ℝ) M) r := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨A, hA2, hA⟩ := exists_orthogonal_neg (n := n)
  exact fixed_isModCohomologySphere_of_orthogonal hn hM hA2 hA hX hS

/-- **Theorem V.11.3, integral** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem V.11.3, p. 290): let `n ≥ 1` be even and `M` a paracompact finitistic `O(n)`-space with
isotropy groups conjugate to `O(n)`, `O(n - 1)` or `O(n - 2)`. If `M` is an integral Čech
cohomology sphere and `Ȟ*(M^{O(n)}; ℤ)` has finite type, then `M^{O(n)}` is empty or an integral
Čech cohomology sphere. -/
theorem fixed_isIntCohomologySphere (hn : 1 ≤ n) (he : Even n) (hM : HasOrthogonalIsotropy n M)
    (hX : Finitistic M) {m : ℕ} (hS : IsIntCohomologySphere M m)
    (hfg : ∀ i, Module.Finite ℤ (cohomology PUnit.{1} (fixedPoints (orthogonalGroup (Fin n) ℝ) M)
      ∅ intCoeff.{u} i)) :
    IsEmpty (fixedPoints (orthogonalGroup (Fin n) ℝ) M) ∨
      ∃ r, IsIntCohomologySphere (fixedPoints (orthogonalGroup (Fin n) ℝ) M) r := by
  rcases isEmpty_or_nonempty (fixedPoints (orthogonalGroup (Fin n) ℝ) M) with h | h
  · exact Or.inl h
  refine Or.inr (isIntCohomologySphere_of_forall_prime hfg fun p hp => ?_)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := he
  obtain ⟨A, hAp, hA⟩ := exists_orthogonal_rotation (n := n) (m := k) (by rw [hk]; ring) hp
  rcases fixed_isModCohomologySphere_of_orthogonal hn hM hAp hA hX
      (hS.isModCohomologySphere p) with h' | ⟨r, -, hr⟩
  · exact absurd h (not_nonempty_iff.2 h')
  · exact ⟨r, hr⟩

end TopComb
