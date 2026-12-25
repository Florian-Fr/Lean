module

public import TopComb.TransformationGroups.BrieskornManifolds.Orientations
public import TopComb.TransformationGroups.BrieskornPages.BrieskornPage
public import TopComb.TransformationGroups.InvolutionOrder.OddSums

/-!
# Changes of signs of several coordinates of a Brieskorn manifold

Bredon, *Introduction to Compact Transformation Groups*, Section VI.8 (p. 346). Let `W_a ⊂ ℂ^ι` be a
Brieskorn manifold and `s` a set of coordinates with the exponent `2`. The involution `T` that
changes the signs of the coordinates in `s` is smooth, and its fixed set is given by the equations
`z_i = 0`, `i ∈ s`.

* `TopComb.Brieskorn.signsChange`, `TopComb.Brieskorn.signsChange_eq_iff`: the involution and its
  fixed set;
* `TopComb.Brieskorn.contMDiff_signsChange`, `TopComb.Brieskorn.nonempty_fixedOrientation_signs`:
  smoothness, and an orientation of the fixed set as a manifold of dimension `n - 2|s|`;
* `TopComb.Brieskorn.isRealRegularAt_coord`: `0` is a regular value of the real part of a
  coordinate with the exponent `2`;
* `TopComb.Brieskorn.homotopic_signsMap_odd`: if the number of the coordinates with the exponent `2`
  is odd and the other exponents are `3` and `5`, then the change of an odd number of signs is
  homotopic to the identity.
-/

@[expose] public section

noncomputable section

open Set Function Module Filter Topology

open scoped ContDiff Manifold ComplexConjugate

namespace TopComb

namespace Brieskorn

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a : ι → ℕ}

/-- **The change of the signs of the coordinates in `s`** as a linear map of `ℂ^ι`. -/
def signsChangeL (s : Finset ι) : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 fun i => if i ∈ s then -z i else z i
      map_add' := fun x y => by
        ext i
        change (if i ∈ s then -(x i + y i) else x i + y i) =
          (if i ∈ s then -x i else x i) + if i ∈ s then -y i else y i
        split_ifs
        exacts [neg_add _ _, rfl]
      map_smul' := fun r x => by
        ext i
        change (if i ∈ s then -(r • x i) else r • x i) = r • if i ∈ s then -x i else x i
        split_ifs
        exacts [(smul_neg _ _).symm, rfl] }

theorem signsChangeL_apply (s : Finset ι) (z : EuclideanSpace ℂ ι) (i : ι) :
    signsChangeL s z i = if i ∈ s then -z i else z i :=
  rfl

theorem signsChangeL_mem {s : Finset ι} (hs : ∀ i ∈ s, a i = 2) {z : EuclideanSpace ℂ ι}
    (hz : z ∈ brieskornSet a) : signsChangeL s z ∈ brieskornSet a := by
  refine ⟨?_, ?_⟩
  · rw [← hz.1, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [signsChangeL_apply]
    split_ifs
    · rw [norm_neg]
    · rfl
  · rw [← hz.2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [signsChangeL_apply]
    split_ifs with h
    · rw [hs i h, neg_sq]
    · rfl

/-- **The involution `T`** that changes the signs of the coordinates `z_i`, `i ∈ s`, where `a_i = 2`
for `i ∈ s`. -/
def signsChange {s : Finset ι} (hs : ∀ i ∈ s, a i = 2) (z : Brieskorn a) : Brieskorn a :=
  ⟨signsChangeL s z.1, signsChangeL_mem hs z.2⟩

section

variable {s : Finset ι} (hs : ∀ i ∈ s, a i = 2)

theorem signsChange_apply (z : Brieskorn a) (i : ι) :
    (signsChange hs z).1 i = if i ∈ s then -z.1 i else z.1 i :=
  rfl

theorem coord_signsChange {k : ι} (hk : k ∈ s) (z : Brieskorn a) :
    coord k (signsChange hs z) = -coord k z :=
  ite_eq_left hk

theorem signsChange_signsChange : Involutive (signsChange hs) := fun z => by
  ext i
  rw [signsChange_apply, signsChange_apply]
  split_ifs
  · exact neg_neg _
  · rfl

/-- **The fixed set** of `T` is given by the equations `z_i = 0`, `i ∈ s`. -/
theorem signsChange_eq_iff {z : Brieskorn a} :
    signsChange hs z = z ↔ ∀ i ∈ s, z.1 i = 0 := by
  refine ⟨fun h i hi => ?_, fun h => ?_⟩
  · have h1 := signsChange_apply hs z i
    rw [h, ite_eq_left hi] at h1
    exact self_eq_neg.1 h1
  · ext i
    rw [signsChange_apply]
    split_ifs with hi
    · rw [h i hi, neg_zero]
    · rfl

theorem continuous_signsChange : Continuous (signsChange hs) :=
  ((signsChangeL s).continuous.comp continuous_subtype_val).subtype_mk _

/-- **Points of `W_a` on the ray of a solution**: if `z ≠ 0` and `∑ z_i^{a_i} = 0`, then `W_a`
contains a point with the coordinates `c_i z_i`, `c_i > 0`. -/
theorem exists_pos_mul (ha : ∀ i, 0 < a i) {z : EuclideanSpace ℂ ι} (hz : z ≠ 0)
    (h : ∑ i, z i ^ a i = 0) :
    ∃ x : Brieskorn a, ∀ i, ∃ c : ℝ, 0 < c ∧ x.1 i = c * z i := by
  obtain ⟨h1, h2⟩ := normTime_spec (weight_ne_zero a ha) hz
  refine ⟨⟨wscale (weight a) (normTime (weight a) z) z, h2, ?_⟩, fun i =>
    ⟨normTime (weight a) z ^ weight a i, pow_pos h1 _, ?_⟩⟩
  · rw [sum_pow_wscale, h, mul_zero]
  · change (_ : ℂ) ^ _ * _ = _
    rw [Complex.ofReal_pow]

/-- **Fixed points of `T`**, if there are two coordinates `u, v ∉ s`, of which `a_u` is odd. -/
theorem exists_signsChange_eq (ha : ∀ i, 0 < a i) {u v : ι} (huv : u ≠ v) (hu : u ∉ s) (hv : v ∉ s)
    (hodd : Odd (a u)) : ∃ z : Brieskorn a, signsChange hs z = z := by
  let z : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i => if i = u then -1 else if i = v then 1 else 0
  have hzu : z u = -1 := ite_eq_left rfl
  have hzv : z v = 1 := (ite_eq_right huv.symm).trans (ite_eq_left rfl)
  have hz0 : ∀ i, i ≠ u → i ≠ v → z i = 0 := fun i h1 h2 =>
    (ite_eq_right h1).trans (ite_eq_right h2)
  obtain ⟨x, hx⟩ := exists_pos_mul ha (z := z) (fun h => by
    rw [h] at hzv
    exact zero_ne_one hzv) (by
    rw [Finset.sum_eq_add u v huv (fun i _ h => by rw [hz0 i h.1 h.2, zero_pow (ha i).ne'])
      (by simp) (by simp), hzu, hzv, hodd.neg_one_pow, one_pow, neg_add_cancel])
  refine ⟨x, (signsChange_eq_iff hs).2 fun i his => ?_⟩
  obtain ⟨c, -, hc⟩ := hx i
  rw [hc, hz0 i (fun h => hu (h ▸ his)) (fun h => hv (h ▸ his)), mul_zero]

end

/-! ### Smoothness and orientations -/

section Smooth

variable {n : ℕ} [ha : ∀ i, NeZero (a i)] [hn : Fact (2 * Fintype.card ι = n + 3)]
  {s : Finset ι} (hs : ∀ i ∈ s, a i = 2)

/-- **The involution `T` is smooth.** -/
theorem contMDiff_signsChange : ContMDiff (𝓡 n) (𝓡 n) ∞ (signsChange hs) :=
  contMDiff_iff.2 ((signsChangeL s).contMDiff.comp contMDiff_coe)

/-- **The differential of `T`** changes the signs of the coordinates in `s`. -/
theorem tangentIncl_mfderiv_signsChange (z : Brieskorn a) (b : Euc n) :
    tangentIncl (signsChange hs z) (mfderiv (𝓡 n) (𝓡 n) (signsChange hs) z b : Euc n) =
      signsChangeL s (tangentIncl z b) := by
  have h1 := mfderiv_comp z
    ((contMDiff_coe (n := n) (signsChange hs z)).mdifferentiableAt (by simp))
    ((contMDiff_signsChange (n := n) hs z).mdifferentiableAt (by simp))
  have h2 := mfderiv_comp z
    ((signsChangeL s).differentiableAt.mdifferentiableAt (x := z.1))
    ((contMDiff_coe (n := n) z).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv, (signsChangeL s).fderiv] at h2
  exact congrArg (fun L : Euc n →L[ℝ] EuclideanSpace ℂ ι => L b) (h1.symm.trans h2)

/-- The tangent vectors of the fixed set of `T` are the tangent vectors `v` of `W_a` with
`v_i = 0` for `i ∈ s`. -/
theorem mfderiv_signsChange_eq_iff {z : Brieskorn a} (hz : signsChange hs z = z) (b : Euc n) :
    (mfderiv (𝓡 n) (𝓡 n) (signsChange hs) z b : Euc n) = b ↔ ∀ i ∈ s, tangentIncl z b i = 0 := by
  have h := tangentIncl_mfderiv_signsChange hs z b
  rw [show tangentIncl (n := n) (signsChange hs z) = tangentIncl z from congrArg _ hz] at h
  refine (injective_tangentIncl (n := n) z).eq_iff.symm.trans ?_
  rw [h]
  refine ⟨fun h1 i hi => ?_, fun h1 => ?_⟩
  · have h2 := congrArg (fun v : EuclideanSpace ℂ ι => v i) h1
    simp only [signsChangeL_apply, ite_eq_left hi] at h2
    exact self_eq_neg.1 h2.symm
  · ext i
    rw [signsChangeL_apply]
    split_ifs with hi
    · rw [h1 i hi, neg_zero]
    · rfl

/-- The coordinates in `s`. -/
def signsProj (s : Finset ι) : EuclideanSpace ℂ ι →L[ℝ] (s → ℂ) :=
  ContinuousLinearMap.pi fun i =>
    (EuclideanSpace.proj i.1 : EuclideanSpace ℂ ι →L[ℂ] ℂ).restrictScalars ℝ

omit [∀ i, NeZero (a i)] in
/-- At a point with `z_i = 0` for `i ∈ s` the vectors with the entries `w_i`, `i ∈ s`, and the other
entries `0` are tangent to `W_a`. -/
theorem defDeriv_of_support {z v : EuclideanSpace ℂ ι} (hs : ∀ i ∈ s, a i = 2)
    (hz : ∀ i ∈ s, z i = 0) (hv : ∀ i ∉ s, v i = 0) : defDeriv a z v = 0 := by
  refine Prod.ext ?_ ?_
  · rw [defDeriv_fst]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ s
    · rw [hz i hi, hs i hi]
      simp
    · rw [hv i hi, mul_zero]
  · rw [defDeriv_snd]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
    by_cases hi : i ∈ s
    · rw [hz i hi]
      simp
    · rw [hv i hi, mul_zero, Complex.zero_re]

/-- **The fixed set of `T`** is orientable, as a manifold of dimension `d = n - 2|s| ≥ 1`. -/
theorem nonempty_fixedOrientation_signs {d : ℕ} [NeZero d] (hd : d + 2 * s.card = n) :
    Nonempty (FixedOrientation (𝓡 n) (signsChange hs) d) := by
  have hΛ : Continuous fun z : Brieskorn a => (defDeriv a z.1).prod (signsProj s) :=
    (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := EuclideanSpace ℂ ι) (F := ℂ × ℝ) (G := s → ℂ)
      ℝ).continuous.comp ((continuous_defDeriv.comp continuous_subtype_val).prodMk
        (continuous_const (y := signsProj s)))
  refine nonempty_fixedOrientation_of_ker (signsChange_signsChange hs) (contMDiff_signsChange hs)
    (contMDiff_coe (n := n)) hΛ
    (fun z _ => injective_tangentIncl z) (fun z hz => ?_) (fun z hz v => ?_) ?_
  · rintro ⟨w, c⟩
    obtain ⟨v, hv⟩ := surjective_defDeriv (fun i => (ha i).ne) z.2 w
    let e : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i => if h : i ∈ s then c ⟨i, h⟩ - v i else 0
    have he : ∀ i (h : i ∈ s), e i = c ⟨i, h⟩ - v i := fun i h => dite_eq_left h
    refine ⟨v + e, Prod.ext ?_ (funext fun i => ?_)⟩
    · change defDeriv a z.1 (v + e) = w
      rw [map_add, hv, defDeriv_of_support hs ((signsChange_eq_iff hs).1 hz)
        (fun i hi => dite_eq_right hi), add_zero]
    · change v i.1 + e i.1 = c i
      rw [he i.1 i.2, add_sub_cancel]
  · have h : (defDeriv a z.1).prod (signsProj s) v = 0 ↔
        defDeriv a z.1 v = 0 ∧ ∀ i ∈ s, v i = 0 := by
      refine Prod.mk_eq_zero.trans (and_congr_right fun _ => ?_)
      exact ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i.1 i.2⟩
    rw [h, ← exists_tangentIncl_eq_iff (n := n)]
    constructor
    · rintro ⟨b, h1, rfl⟩
      exact ⟨⟨b, rfl⟩, (mfderiv_signsChange_eq_iff hs hz b).1 h1⟩
    · rintro ⟨⟨b, rfl⟩, h1⟩
      exact ⟨b, (mfderiv_signsChange_eq_iff hs hz b).2 h1, rfl⟩
  · rw [finrank_euclideanSpace_complex, finrank_prod, finrank_prod, finrank_pi_fintype,
      Complex.finrank_real_complex, finrank_self, hn.out]
    simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, smul_eq_mul]
    omega

omit [∀ i, NeZero (a i)] hn in
/-- **The tangent vector of the circle action**, `(i w_j z_j)` with `w_j = ∏_{l ≠ j} a_l`. -/
theorem defDeriv_circle (hz : ∀ i, 0 < a i) (z : Brieskorn a) :
    defDeriv a z.1 (WithLp.toLp 2 fun j => Complex.I * (weight a j : ℂ) * z.1 j) = 0 := by
  refine Prod.ext ?_ ?_
  · rw [defDeriv_fst]
    have h : ∀ j, (a j : ℂ) * z.1 j ^ (a j - 1) * (Complex.I * (weight a j : ℂ) * z.1 j) =
        Complex.I * ((∏ i, a i : ℕ) : ℂ) * z.1 j ^ a j := fun j => by
      have h1 : z.1 j ^ a j = z.1 j ^ (a j - 1) * z.1 j := by
        rw [← pow_succ, Nat.sub_add_cancel (hz j)]
      rw [← mul_weight a j, h1]
      push_cast
      ring
    refine (Finset.sum_congr rfl fun j _ => h j).trans ?_
    rw [← Finset.mul_sum, sum_pow_eq_zero, mul_zero]
    rfl
  · rw [defDeriv_snd]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => ?_)
    change (conj (z.1 j) * (Complex.I * (weight a j : ℂ) * z.1 j)).re = 0
    have h : conj (z.1 j) * (Complex.I * (weight a j : ℂ) * z.1 j) =
        Complex.I * ((weight a j * Complex.normSq (z.1 j) : ℝ) : ℂ) := by
      push_cast
      rw [Complex.normSq_eq_conj_mul_self]
      ring
    rw [h, Complex.I_mul_re, Complex.ofReal_im, neg_zero]

/-- **`0` is a regular value of the real part of `z_k`**, `a_k = 2`: at a point with `z_k = iy`,
`y ≠ 0`, the circle action moves the real part of `z_k` with a speed different from `0`. -/
theorem isRealRegularAt_coord {k : ι} (hk : a k = 2) (z : Brieskorn a) :
    IsRealRegularAt (n := n) (coord k) z := by
  refine ⟨contMDiff_coord k z, fun h0 h => ?_⟩
  have hd : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℂ) (coord k : Brieskorn a → ℂ) z :=
    (contMDiff_coord (n := n) k z).mdifferentiableAt (by simp)
  have key : ∀ b : Euc n, (tangentIncl z b k).re = 0 := fun b => by
    have h1 := mfderiv_comp z
      (Complex.reCLM.differentiableAt.mdifferentiableAt (x := coord k z)) hd
    rw [mfderiv_eq_fderiv, Complex.reCLM.fderiv] at h1
    have h2 := congrArg (fun L : Euc n →L[ℝ] ℝ => L b) (h1.symm.trans h)
    have h3 := congrArg Complex.re (mfderiv_coord (n := n) k z b)
    exact h3.symm.trans h2
  by_cases h1 : coord k z = 0
  · obtain ⟨b, hb⟩ := surjective_mfderiv_coord (n := n) hk h1 (1 : ℂ)
    have h2 := key b
    rw [← mfderiv_coord k z b] at h2
    exact one_ne_zero ((congrArg Complex.re hb).symm.trans h2)
  · obtain ⟨b, hb⟩ := (exists_tangentIncl_eq_iff (n := n) z _).2
      (defDeriv_circle (fun i => (ha i).pos) z)
    have h2 := key b
    rw [hb] at h2
    change (Complex.I * (weight a k : ℂ) * z.1 k).re = 0 at h2
    have h3 : z.1 k = ((z.1 k).im : ℂ) * Complex.I := 
      Complex.ext (by simpa using show (z.1 k).re = 0 from h0) (by simp)
    rw [h3] at h2
    have h4 : -((weight a k : ℝ) * (z.1 k).im) = 0 := by simpa using h2
    have h5 : (z.1 k).im ≠ 0 := fun h => h1 (Complex.ext h0 h)
    exact mul_ne_zero (Nat.cast_ne_zero.2 (weight_ne_zero a (fun i => (ha i).pos) k)) h5
      (neg_eq_zero.1 h4)

end Smooth

/-! ### Homotopies -/

section Homotopy

/-- **The rotations of the phase `z_k/|z_k|`** in coordinates: `R_r(z)_i = e^{i r a_k/a_i} z_i`. -/
theorem rot_phase_apply (ha : ∀ i, 0 < a i) (k : ι) (r : ℝ) (z : Brieskorn a) (i : ι) :
    ((phase a ha k).rot r z).1 i =
      Complex.exp ((r * (a k / a i : ℝ) : ℝ) * Complex.I) * z.1 i := by
  change (Circle.exp (r / (weight a k : ℝ)) : ℂ) ^ weight a i * z.1 i = _
  have hk : (weight a k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (weight_ne_zero a ha k)
  have hi : (a i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ha i).ne'
  have h : (a i : ℝ) * weight a i = a k * weight a k := by
    exact_mod_cast (mul_weight a i).trans (mul_weight a k).symm
  have h1 : (weight a i : ℝ) * (r / weight a k) = r * (a k / a i) := by
    field_simp
    linear_combination r * h
  rw [Circle.coe_exp, ← Complex.exp_nat_mul, ← h1]
  congr 2
  push_cast
  ring

omit [DecidableEq ι] in
theorem sum_eq_sum_of_pair {M : Type*} [AddCommMonoid M] {f g : ι → M} {i j : ι} (hij : i ≠ j)
    (h : ∀ l, l ≠ i → l ≠ j → f l = g l) (h2 : f i + f j = g i + g j) :
    ∑ l, f l = ∑ l, g l := by
  classical
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ i), ← Finset.add_sum_erase _ f hj,
    ← Finset.add_sum_erase _ g (Finset.mem_univ i), ← Finset.add_sum_erase _ g hj,
    ← add_assoc, ← add_assoc, h2]
  refine congrArg _ (Finset.sum_congr rfl fun l hl => ?_)
  obtain ⟨h3, h4⟩ := Finset.mem_erase.1 hl
  exact h l (Finset.mem_erase.1 h4).1 h3

/-- The rotation of the coordinates `(z_i, z_j)` with the real matrix `(c, -d; d, c)`. -/
def pairRotation (i j : ι) (c d : ℝ) (z : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun l => if l = i then c * z i - d * z j else if l = j then d * z i + c * z j
    else z l

theorem pairRotation_mem {i j : ι} (hij : i ≠ j) (hi : a i = 2) (hj : a j = 2) {c d : ℝ}
    (hcd : c ^ 2 + d ^ 2 = 1) {z : EuclideanSpace ℂ ι} (hz : z ∈ brieskornSet a) :
    pairRotation i j c d z ∈ brieskornSet a := by
  have h1 : pairRotation i j c d z i = c * z i - d * z j := ite_eq_left rfl
  have h2 : pairRotation i j c d z j = d * z i + c * z j :=
    (ite_eq_right hij.symm).trans (ite_eq_left rfl)
  have h3 : ∀ l, l ≠ i → l ≠ j → pairRotation i j c d z l = z l := fun l h h' =>
    (ite_eq_right h).trans (ite_eq_right h')
  refine ⟨?_, ?_⟩
  · rw [← hz.1, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    refine sum_eq_sum_of_pair hij (fun l h h' => by rw [h3 l h h']) ?_
    rw [h1, h2, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    linear_combination ((z i).re ^ 2 + (z i).im ^ 2 + (z j).re ^ 2 + (z j).im ^ 2) * hcd
  · rw [← hz.2]
    refine sum_eq_sum_of_pair hij (fun l h h' => by rw [h3 l h h']) ?_
    have hcd' : (c : ℂ) ^ 2 + (d : ℂ) ^ 2 = 1 := by exact_mod_cast hcd
    rw [h1, h2, hi, hj]
    linear_combination (z i ^ 2 + z j ^ 2) * hcd'

/-- The change of signs as a map. -/
def signsMap {s : Finset ι} (hs : ∀ i ∈ s, a i = 2) : C(Brieskorn a, Brieskorn a) :=
  ⟨signsChange hs, continuous_signsChange hs⟩

/-- **The change of two signs** is homotopic to the identity: rotate `(z_i, z_j)` by the angles from
`0` to `π`. -/
theorem homotopic_signsMap_pair {i j : ι} (hij : i ≠ j) (hs : ∀ l ∈ ({i, j} : Finset ι), a l = 2) :
    (signsMap hs).Homotopic (.id (Brieskorn a)) := by
  have hi := hs i (by simp)
  have hj := hs j (by simp)
  refine ContinuousMap.Homotopic.symm ⟨
    { toFun := fun p => ⟨pairRotation i j (Real.cos (p.1 * Real.pi)) (Real.sin (p.1 * Real.pi))
        p.2.1, pairRotation_mem hij hi hj (Real.cos_sq_add_sin_sq _) p.2.2⟩
      continuous_toFun := ?_
      map_zero_left := fun z => ?_
      map_one_left := fun z => ?_ }⟩
  · refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun l => ?_)) _
    have h : ∀ l, Continuous fun p : unitInterval × Brieskorn a => p.2.1 l := fun l => by fun_prop
    have hc : Continuous fun p : unitInterval × Brieskorn a =>
        ((Real.cos (p.1 * Real.pi) : ℝ) : ℂ) := by fun_prop
    have hd : Continuous fun p : unitInterval × Brieskorn a =>
        ((Real.sin (p.1 * Real.pi) : ℝ) : ℂ) := by fun_prop
    by_cases h1 : l = i
    · simp only [h1, ite_true]
      exact (hc.mul (h i)).sub (hd.mul (h j))
    · by_cases h2 : l = j
      · simp only [h2, hij.symm, ite_true, ite_false]
        exact (hd.mul (h i)).add (hc.mul (h j))
      · simp only [h1, h2, ite_false]
        exact h l
  · ext l
    change (if l = i then ((Real.cos (((0 : unitInterval) : ℝ) * Real.pi) : ℝ) : ℂ) * z.1 i -
      ((Real.sin (((0 : unitInterval) : ℝ) * Real.pi) : ℝ) : ℂ) * z.1 j else if l = j then
        ((Real.sin (((0 : unitInterval) : ℝ) * Real.pi) : ℝ) : ℂ) * z.1 i +
      ((Real.cos (((0 : unitInterval) : ℝ) * Real.pi) : ℝ) : ℂ) * z.1 j else z.1 l) = z.1 l
    rw [Set.Icc.coe_zero, zero_mul, Real.cos_zero, Real.sin_zero, Complex.ofReal_one,
      Complex.ofReal_zero, one_mul, one_mul, zero_mul, zero_mul, sub_zero, zero_add]
    split_ifs with h1 h2
    exacts [by rw [h1], by rw [h2], rfl]
  · ext l
    change (if l = i then ((Real.cos (((1 : unitInterval) : ℝ) * Real.pi) : ℝ) : ℂ) * z.1 i -
      ((Real.sin (((1 : unitInterval) : ℝ) * Real.pi) : ℝ) : ℂ) * z.1 j else if l = j then
        ((Real.sin (((1 : unitInterval) : ℝ) * Real.pi) : ℝ) : ℂ) * z.1 i +
      ((Real.cos (((1 : unitInterval) : ℝ) * Real.pi) : ℝ) : ℂ) * z.1 j else z.1 l) =
        if l ∈ ({i, j} : Finset ι) then -z.1 l else z.1 l
    rw [Set.Icc.coe_one, one_mul, Real.cos_pi, Real.sin_pi, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_zero, neg_one_mul, neg_one_mul, zero_mul, zero_mul, sub_zero, zero_add]
    by_cases h1 : l = i
    · simp [h1]
    · by_cases h2 : l = j
      · simp [h2, hij.symm]
      · simp [h1, h2]

/-- **The change of an even number of signs** is homotopic to the identity. -/
theorem homotopic_signsMap_even {r : ℕ} : ∀ {s : Finset ι} (hs : ∀ i ∈ s, a i = 2),
    s.card = 2 * r → (signsMap hs).Homotopic (.id (Brieskorn a)) := by
  induction r with
  | zero =>
    intro s hs h
    obtain rfl : s = ∅ := Finset.card_eq_zero.1 h
    rw [show signsMap hs = .id (Brieskorn a) from ContinuousMap.ext fun z => Subtype.ext rfl]
  | succ r ih =>
    intro s hs h
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 (by omega : 1 < s.card)
    have hj' : j ∈ s.erase i := Finset.mem_erase.2 ⟨hij.symm, hj⟩
    have hs' : ∀ l ∈ (s.erase i).erase j, a l = 2 := fun l hl =>
      hs l (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl))
    have hp : ∀ l ∈ ({i, j} : Finset ι), a l = 2 := fun l hl => by
      rcases Finset.mem_insert.1 hl with rfl | h
      · exact hs _ hi
      · exact hs _ (Finset.mem_singleton.1 h ▸ hj)
    have h1 := ih hs' (by rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hi, h]; omega)
    have h2 := h1.comp (homotopic_signsMap_pair hij hp)
    rwa [show (signsMap hs').comp (signsMap hp) = signsMap hs from
      ContinuousMap.ext fun z => Subtype.ext (WithLp.ofLp_injective _ (funext fun l => ?_))] at h2
    change (if l ∈ (s.erase i).erase j then -(if l ∈ ({i, j} : Finset ι) then -z.1 l else z.1 l)
      else if l ∈ ({i, j} : Finset ι) then -z.1 l else z.1 l) = if l ∈ s then -z.1 l else z.1 l
    by_cases h3 : l = i
    · simp [h3, hi]
    · by_cases h4 : l = j
      · simp [h4, hj]
      · simp [h3, h4]

/-- **The change of all signs of the coordinates with the exponent `2`** is the rotation by `15π` of
the phase `z_k/|z_k|`, `a_k = 2`, if the other exponents are `3` and `5`. -/
theorem rot_phase_fifteen_pi (ha : ∀ i, 0 < a i) {k u v : ι} (hk : a k = 2) (h3 : a u = 3)
    (h5 : a v = 5) (h2 : ∀ j, j ≠ u → j ≠ v → a j = 2) {s : Finset ι} (hs : ∀ i, i ∈ s ↔ a i = 2) :
    (phase a ha k).rot (15 * Real.pi) = signsMap fun i hi => (hs i).1 hi := by
  ext z i
  rw [rot_phase_apply ha k]
  change _ = if i ∈ s then -z.1 i else z.1 i
  have e : ∀ (q : ℝ) (l : ℤ) , q = l * (2 * Real.pi) → Complex.exp (q * Complex.I) = 1 :=
    fun q l h => Complex.exp_eq_one_iff.2 ⟨l, by rw [h]; push_cast; ring⟩
  by_cases h1 : i = u
  · rw [ite_eq_right (by rw [hs, h1, h3]; norm_num), h1, hk, h3, e _ 5 (by push_cast; ring),
      one_mul]
  by_cases h4 : i = v
  · rw [ite_eq_right (by rw [hs, h4, h5]; norm_num), h4, hk, h5, e _ 3 (by push_cast; ring),
      one_mul]
  · rw [ite_eq_left ((hs i).2 (h2 i h1 h4)), hk, h2 i h1 h4,
      show ((15 * Real.pi * ((2 : ℕ) / (2 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I =
        ((7 * (2 * Real.pi) : ℝ) : ℂ) * Complex.I + Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, e _ 7 (by push_cast; ring), Complex.exp_pi_mul_I, one_mul, neg_one_mul]

/-- **The change of an odd number of signs is homotopic to the identity**, if the exponents are
`(3, 5, 2, …, 2)` with an odd number of entries `2`. For the proof, all signs of the coordinates
with the exponent `2` change under the rotation of the phase by `15π`, and the number of the other
changes is even. -/
theorem homotopic_signsMap_odd (ha : ∀ i, 0 < a i) {u v : ι} (huv : u ≠ v) (h3 : a u = 3)
    (h5 : a v = 5) (h2 : ∀ j, j ≠ u → j ≠ v → a j = 2) (hι : Odd (Fintype.card ι))
    {s : Finset ι} (hs : ∀ i ∈ s, a i = 2) (hodd : Odd s.card) :
    (signsMap hs).Homotopic (.id (Brieskorn a)) := by
  obtain ⟨k, hk⟩ := Finset.card_pos.1 hodd.pos
  let S : Finset ι := (Finset.univ.erase u).erase v
  have hS : ∀ i, i ∈ S ↔ a i = 2 := fun i => by
    rw [Finset.mem_erase, Finset.mem_erase]
    refine ⟨fun h => h2 i h.2.1 h.1, fun h => ⟨fun h' => ?_, fun h' => ?_, Finset.mem_univ i⟩⟩
    · rw [h', h5] at h
      omega
    · rw [h', h3] at h
      omega
  have hsS : s ⊆ S := fun i hi => (hS i).2 (hs i hi)
  have hcard : S.card = Fintype.card ι - 1 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨huv.symm, Finset.mem_univ v⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  have hd : ∀ i ∈ S \ s, a i = 2 := fun i hi => (hS i).1 (Finset.mem_sdiff.1 hi).1
  obtain ⟨r, hr⟩ : ∃ r, (S \ s).card = 2 * r := by
    have h1 := Finset.card_sdiff_add_card_eq_card hsS
    have h4 : 2 ≤ Fintype.card ι := by
      have := Finset.card_pos.2 ⟨k, hsS hk⟩
      omega
    obtain ⟨p, hp⟩ := hι
    obtain ⟨q, hq⟩ := hodd
    exact ⟨p - 1 - q, by omega⟩
  have h4 : (signsMap fun i hi => (hS i).1 hi).Homotopic (.id (Brieskorn a)) := by
    rw [← rot_phase_fifteen_pi ha (hs k hk) h3 h5 h2 hS]
    exact ⟨((phase a ha k).rotHomotopy _).symm⟩
  have h6 := h4.comp (homotopic_signsMap_even hd hr)
  rwa [show (signsMap fun i hi => (hS i).1 hi).comp (signsMap hd) = signsMap hs from
    ContinuousMap.ext fun z => Subtype.ext (WithLp.ofLp_injective _ (funext fun l => ?_))] at h6
  change (if l ∈ S then -(if l ∈ S \ s then -z.1 l else z.1 l)
    else if l ∈ S \ s then -z.1 l else z.1 l) = if l ∈ s then -z.1 l else z.1 l
  by_cases h7 : l ∈ s
  · simp [h7, hsS h7]
  · by_cases h8 : l ∈ S <;> simp [h7, h8]

end Homotopy

end Brieskorn

end TopComb
