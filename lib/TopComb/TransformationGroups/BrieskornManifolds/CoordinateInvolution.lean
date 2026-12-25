module

public import TopComb.TransformationGroups.BrieskornManifolds.SmoothStructure
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# The involution of a Brieskorn manifold by the sign of a coordinate

Bredon, *Introduction to Compact Transformation Groups*, Section VI.8 (pp. 339–340). Let `W_a` be
the Brieskorn manifold of the positive integers `aᵢ`, `i ∈ ι`, and let `a_k = 2`. The map `T` that
changes the sign of `z_k` is a smooth involution of `W_a`. The function `γ(z) = z_k` with values in
`ℂ` is smooth, `γ T = -γ`, its zero set is the fixed set of `T`, and `0` is a regular value.

* `TopComb.Brieskorn.signChange`: the involution `T`; `TopComb.Brieskorn.contMDiff_signChange`,
  `TopComb.Brieskorn.signChange_eq_iff`;
* `TopComb.Brieskorn.coord`: the function `γ`; `TopComb.Brieskorn.surjective_mfderiv_coord`: its
  differential is onto at the zeros of `γ`;
* `TopComb.Brieskorn.zeroSetHomeomorph`: the zero set of `z_k` is the Brieskorn manifold of the
  other exponents;
* `TopComb.Brieskorn.connectedSpace_of_coprime`: `W_a` is connected if one of the exponents is
  prime to all others, since the orbit space of the roots of unity is a sphere and each root of
  unity acts by a map homotopic to the identity;
* `TopComb.Brieskorn.isConnected_fixed`: the fixed set of `T` is then connected.
-/

@[expose] public section

noncomputable section

open Set Function Module Filter Topology Metric

open scoped ContDiff Manifold

namespace TopComb

namespace Brieskorn

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a : ι → ℕ}

/-- **The coordinate** `γ(z) = z_k` as a function on the Brieskorn manifold. -/
def coord (k : ι) (z : Brieskorn a) : ℂ := (z : EuclideanSpace ℂ ι) k

/-- **The involution `T`** that changes the sign of the coordinate `z_k`, `a_k = 2`. -/
def signChange {k : ι} (hk : a k = 2) (z : Brieskorn a) : Brieskorn a :=
  ⟨coordMul k (-1) z.1, coordMul_mem (by simp) (by simp [hk]) z.2⟩

theorem signChange_apply {k : ι} (hk : a k = 2) (z : Brieskorn a) (i : ι) :
    (signChange hk z).1 i = if i = k then -z.1 i else z.1 i := by
  change (if i = k then -1 * z.1 i else z.1 i) = _
  rw [neg_one_mul]

theorem coord_signChange {k : ι} (hk : a k = 2) (z : Brieskorn a) :
    coord k (signChange hk z) = -coord k z :=
  (signChange_apply hk z k).trans (ite_eq_left rfl)

theorem signChange_signChange {k : ι} (hk : a k = 2) : Involutive (signChange (a := a) hk) :=
  fun z => by
    ext i
    rw [signChange_apply, signChange_apply]
    split_ifs
    · exact neg_neg _
    · rfl

/-- **The fixed set** of `T` is the zero set of `z_k`. -/
theorem signChange_eq_iff {k : ι} (hk : a k = 2) {z : Brieskorn a} :
    signChange hk z = z ↔ coord k z = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := coord_signChange hk z
    rw [h] at this
    exact self_eq_neg.1 this
  · ext i
    rw [signChange_apply]
    split_ifs with hi
    · subst hi
      rw [show z.1 i = 0 from h, neg_zero]
    · rfl

section Smooth

variable {n : ℕ} [ha : ∀ i, NeZero (a i)] [hn : Fact (2 * Fintype.card ι = n + 3)]

/-- The coordinates are smooth functions. -/
theorem contMDiff_coord (k : ι) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ (coord k : Brieskorn a → ℂ) :=
  (((EuclideanSpace.proj k : EuclideanSpace ℂ ι →L[ℂ] ℂ).restrictScalars ℝ).contMDiff).comp
    contMDiff_coe

/-- **The involution `T` is smooth.** -/
theorem contMDiff_signChange {k : ι} (hk : a k = 2) :
    ContMDiff (𝓡 n) (𝓡 n) ∞ (signChange (a := a) hk) := by
  rw [contMDiff_iff]
  have h : ContDiff ℝ ∞ (coordMul (ι := ι) k (-1)) := by
    refine contDiff_piLp' 2 fun i => ?_
    change ContDiff ℝ ∞ fun z : EuclideanSpace ℂ ι => if i = k then -1 * z i else z i
    have hi : ContDiff ℝ ∞ fun z : EuclideanSpace ℂ ι => z i :=
      ((EuclideanSpace.proj i : EuclideanSpace ℂ ι →L[ℂ] ℂ).restrictScalars ℝ).contDiff
    split_ifs
    · exact contDiff_const.mul hi
    · exact hi
  exact h.contMDiff.comp contMDiff_coe

/-- The differential of a coordinate function is the coordinate of the tangent vector in `ℂ^ι`. -/
theorem mfderiv_coord (k : ι) (z : Brieskorn a) (b : Euc n) :
    (mfderiv (𝓡 n) 𝓘(ℝ, ℂ) (coord k : Brieskorn a → ℂ) z b : ℂ) = tangentIncl z b k := by
  let p : EuclideanSpace ℂ ι →L[ℝ] ℂ :=
    (EuclideanSpace.proj k : EuclideanSpace ℂ ι →L[ℂ] ℂ).restrictScalars ℝ
  have h1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℂ ι) 𝓘(ℝ, ℂ) p z.1 :=
    p.differentiableAt.mdifferentiableAt
  have h := mfderiv_comp z h1 ((contMDiff_coe (n := n) z).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv, p.fderiv] at h
  exact congrArg (fun L : Euc n →L[ℝ] ℂ => L b) h

omit [∀ i, NeZero (a i)] in
/-- At a point with `z_k = 0` the vectors `(0, …, w, …, 0)` with the entry `w` at `k` are tangent to
`W_a`, `a_k = 2`. -/
theorem defDeriv_single {k : ι} (hk : a k = 2) {z : EuclideanSpace ℂ ι} (hz : z k = 0) (w : ℂ) :
    defDeriv a z (EuclideanSpace.single k w) = 0 := by
  have hs : ∀ i, i ≠ k → (EuclideanSpace.single k w : EuclideanSpace ℂ ι) i = 0 :=
    fun i hi => (PiLp.single_apply ..).trans (ite_eq_right hi)
  refine Prod.ext ?_ ?_
  · rw [defDeriv_fst]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i = k
    · rw [hi, hz, hk]
      simp
    · rw [hs i hi, mul_zero]
  · rw [defDeriv_snd]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
    by_cases hi : i = k
    · rw [hi, hz]
      simp
    · rw [hs i hi, mul_zero, Complex.zero_re]

/-- **`0` is a regular value of `z_k`**, `a_k = 2`. -/
theorem surjective_mfderiv_coord {k : ι} (hk : a k = 2) {z : Brieskorn a} (hz : coord k z = 0) :
    Surjective (mfderiv (𝓡 n) 𝓘(ℝ, ℂ) (coord k : Brieskorn a → ℂ) z) := by
  intro (w : ℂ)
  obtain ⟨b, hb⟩ :=
    (exists_tangentIncl_eq_iff (n := n) z (EuclideanSpace.single k w)).2 (defDeriv_single hk hz w)
  refine ⟨b, (mfderiv_coord k z b).trans ?_⟩
  rw [hb]
  exact (PiLp.single_apply ..).trans (ite_eq_left rfl)

end Smooth

/-! ### The zero set of a coordinate -/

/-- **The zero set of `z_k`** is the Brieskorn manifold of the exponents `aⱼ`, `j ≠ k`. -/
def zeroSetHomeomorph {k : ι} (hk : a k ≠ 0) :
    {z : Brieskorn a | coord k z = 0} ≃ₜ Brieskorn fun j : {j // j ≠ k} => a j.1 where
  toFun z := ⟨proj k z.1.1, by
    have h0 : z.1.1 k = 0 := z.2
    refine ⟨?_, ?_⟩
    · rw [← norm_eq_one z.1, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_eq_add_sum_subtype_ne _ k, h0, norm_zero, zero_pow two_ne_zero, zero_add]
      rfl
    · have h := sum_pow_eq_zero z.1
      rwa [sum_split k, h0, zero_pow hk, zero_add] at h⟩
  invFun v := ⟨⟨WithLp.toLp 2 fun i => if h : i = k then 0 else v.1 ⟨i, h⟩, by
    have h1 : ∀ j : {j // j ≠ k}, (if h : j.1 = k then (0 : ℂ) else v.1 ⟨j.1, h⟩) = v.1 j :=
      fun j => dite_eq_right j.2
    refine ⟨?_, ?_⟩
    · rw [← norm_eq_one v, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_eq_add_sum_subtype_ne _ k]
      simp [h1]
    · rw [Fintype.sum_eq_add_sum_subtype_ne _ k]
      simpa [h1, hk] using sum_pow_eq_zero v⟩, dite_eq_left rfl⟩
  left_inv z := by
    refine Subtype.ext (Subtype.ext (WithLp.ofLp_injective _ (funext fun i => ?_)))
    by_cases h : i = k
    · refine (dite_eq_left h).trans ?_
      rw [h]
      exact (show z.1.1 k = 0 from z.2).symm
    · exact dite_eq_right h
  right_inv v := Subtype.ext (WithLp.ofLp_injective _ (funext fun j => dite_eq_right j.2))
  continuous_toFun := by
    exact ((continuous_proj k).comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => ?_)) _) _
    by_cases h : i = k
    · simpa only [h, dite_true] using continuous_const
    · simp only [h, dite_false]
      exact (continuous_apply _).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)

/-! ### Connected Brieskorn manifolds -/

/-- **Connected Brieskorn manifolds**: `W_a` is connected if it has at least two coordinates and
`a_k` is prime to every other `aⱼ`. The orbit space of the roots of unity is a sphere, and each root
of unity preserves the sets that are open and closed. -/
theorem connectedSpace_of_coprime (ha : ∀ i, 0 < a i) {k : ι}
    (hk : ∀ j, j ≠ k → Nat.Coprime (a k) (a j)) (hι : 2 ≤ Fintype.card ι) :
    ConnectedSpace (Brieskorn a) := by
  have : NeZero (a k) := ⟨(ha k).ne'⟩
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℂ {j // j ≠ k}) := by
    rw [← finrank_eq_rank, finrank_euclideanSpace_complex, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq]
    exact_mod_cast (by omega : 1 < 2 * (Fintype.card ι - 1))
  have hS : ConnectedSpace (sphere (0 : EuclideanSpace ℂ {j // j ≠ k}) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere hrank 0 zero_le_one)
  let q : Brieskorn a → sphere (0 : EuclideanSpace ℂ {j // j ≠ k}) 1 :=
    fun z => orbitHomeomorph ha k (Quotient.mk _ z)
  have hq : Continuous q := (orbitHomeomorph ha k).continuous.comp continuous_quotient_mk'
  have hqo : IsOpenMap q :=
    (orbitHomeomorph ha k).isOpenMap.comp isOpenMap_quotient_mk'_mul
  have hqs : Surjective q := (orbitHomeomorph ha k).surjective.comp Quotient.mk_surjective
  have hne : Nonempty (Brieskorn a) := hqs.nonempty
  have : PreconnectedSpace (Brieskorn a) := by
    refine preconnectedSpace_iff_clopen.2 fun s hs => ?_
    have hsat : ∀ z v, q z = q v → z ∈ s → v ∈ s := fun z v h hz => by
      obtain ⟨g, hg⟩ := Quotient.exact ((orbitHomeomorph ha k).injective h)
      obtain ⟨H⟩ := homotopic_smul hk g
      have hv : Joined v z := ⟨⟨⟨fun t => H (t, v), by fun_prop⟩, H.apply_zero v,
        (H.apply_one v).trans hg⟩⟩
      obtain ⟨γ⟩ := hv.symm
      exact (isPreconnected_range γ.continuous).subset_isClopen hs ⟨z, ⟨0, γ.source⟩, hz⟩
        ⟨1, γ.target⟩
    have hcl : IsClopen (q '' s) := by
      refine ⟨?_, hqo _ hs.isOpen⟩
      rw [← isOpen_compl_iff]
      have : (q '' s)ᶜ = q '' sᶜ := by
        ext y
        obtain ⟨z, rfl⟩ := hqs y
        exact ⟨fun h => ⟨z, fun hz => h ⟨z, hz, rfl⟩, rfl⟩, fun ⟨v, hv, h⟩ ⟨v', hv', h'⟩ =>
          hv (hsat v' v (h'.trans h.symm) hv')⟩
      rw [this]
      exact hqo _ hs.compl.isOpen
    refine (isClopen_iff.1 hcl).imp image_eq_empty.1 fun h => eq_univ_of_forall fun z => ?_
    obtain ⟨v, hv, h⟩ := h.symm ▸ mem_univ (q z)
    exact hsat v z h hv
  exact ⟨hne⟩

/-- **The fixed set of `T` is connected** if it has at least two coordinates and one of the
exponents `a_u`, `u ≠ k`, is prime to all others except possibly `a_k`. -/
theorem isConnected_fixed (ha : ∀ i, 0 < a i) {k u : ι} (hk : a k = 2) (huk : u ≠ k)
    (hu : ∀ j, j ≠ u → j ≠ k → Nat.Coprime (a u) (a j)) (hι : 3 ≤ Fintype.card ι) :
    IsConnected {z : Brieskorn a | signChange hk z = z} := by
  have h : {z : Brieskorn a | signChange hk z = z} = {z : Brieskorn a | coord k z = 0} :=
    ext fun z => signChange_eq_iff hk
  rw [h, isConnected_iff_connectedSpace]
  have := connectedSpace_of_coprime (a := fun j : {j // j ≠ k} => a j.1) (fun j => ha j.1)
    (k := ⟨u, huk⟩) (fun j hj => hu j.1 (fun h => hj (Subtype.ext h)) j.2)
    (by rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega)
  exact (zeroSetHomeomorph (ha k).ne').symm.surjective.connectedSpace
    (zeroSetHomeomorph (ha k).ne').symm.continuous

end Brieskorn

end TopComb
