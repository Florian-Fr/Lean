module

public import TopComb.BierSpheres.PolytopalSpheres
public import TopComb.RealAlg.Warren
public import TopComb.Simplicial.BierBistellar

/-!
# Counting Bier spheres with vectors in a given dimension

For a family `H` of subsets with `r` elements of a set `R` with `m` elements let `K_H` be the
complex of the subsets with fewer than `r` elements and the members of `H`
(`TopComb.Bier.levelComplex`). If there are vectors with supporting functionals for the Bier sphere
of `K_H` in `ℝ ^ m`, then the signs of the determinants of these vectors determine `H`. The theorem
of Warren gives an upper bound for the number of the sign patterns. If all `2 ^ C(m, r)` Bier
spheres have such vectors, for instance if all of them are polytopal, this number is at most the
bound. The count of polytopes with labelled vertices by determinants is due to J. E. Goodman and R.
Pollack and to N. Alon.

## Main results

* `TopComb.Bier.card_le_of_signs`: the number of the points at which given polynomials have
  pairwise different sign patterns.
* `TopComb.Bier.eq_of_sign_det_eq`: the signs of the determinants determine `H`.
* `TopComb.Bier.two_pow_choose_le`: the bound for `2 ^ C(m, r)`.

## References

* J. Matoušek, *Using the Borsuk–Ulam Theorem*, Springer, 2003, Section 5.6.
* A. Ferents, I. Limonchenko, *An explicit example of a nonpolytopal Bier sphere*,
  arXiv:2612.02875, Section 2.
-/

@[expose] public section

open Finset Module PreAbstractSimplicialComplex

namespace TopComb.Bier

/-! ### Sign patterns of polynomials -/

/-- The number of the subsets with at most `n` elements. -/
theorem card_filter_card_le {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ) :
    ((univ : Finset (Finset α)).filter fun S => S.card ≤ n).card ≤ (Fintype.card α + 1) ^ n := by
  induction n with
  | zero =>
    refine (card_le_one.mpr fun S hS T hT => ?_).trans (by simp)
    simp only [mem_filter, mem_univ, true_and, Nat.le_zero, card_eq_zero] at hS hT
    rw [hS, hT]
  | succ n ih =>
    have hsub : ((univ : Finset (Finset α)).filter fun S => S.card ≤ n + 1) ⊆
        (univ.filter fun S => S.card ≤ n) ∪ powersetCard (n + 1) univ := fun S hS => by
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_powersetCard, subset_univ] at hS ⊢
      omega
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    rw [card_powersetCard, card_univ]
    have h₁ : (Fintype.card α).choose (n + 1) ≤ Fintype.card α ^ (n + 1) := Nat.choose_le_pow _ _
    have h₂ : Fintype.card α ^ n ≤ (Fintype.card α + 1) ^ n := Nat.pow_le_pow_left (by omega) n
    calc _ ≤ (Fintype.card α + 1) ^ n + Fintype.card α ^ n * Fintype.card α := by
          rw [← pow_succ]
          omega
      _ ≤ (Fintype.card α + 1) ^ n + (Fintype.card α + 1) ^ n * Fintype.card α :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ h₂) _
      _ = (Fintype.card α + 1) ^ (n + 1) := by ring

/-- **The number of sign patterns.** Let `f i` be polynomials of degree at most `k`, and let `x a`
be points at which the families of the signs, which may be zero, are pairwise different. The number
of these points is at most `(8 k (2 s + 2 n + 1)) ^ n`, where `s` is the number of the polynomials
and `n` the number of the variables. This follows from the theorem of Warren for strict signs. -/
theorem card_le_of_signs {ι σ A : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    [Fintype A] (f : ι → MvPolynomial σ ℝ) {k : ℕ} (hk : 1 ≤ k) (hf : ∀ i, (f i).totalDegree ≤ k)
    (x : A → σ → ℝ) (hx : ∀ a b, (∀ i, SignType.sign (MvPolynomial.eval (x a) (f i)) =
      SignType.sign (MvPolynomial.eval (x b) (f i))) → a = b) :
    Fintype.card A ≤ (8 * k * (2 * Fintype.card ι + 2 * Fintype.card σ + 1)) ^ Fintype.card σ := by
  classical
  -- a number smaller than all values different from zero
  obtain ⟨ε, hε, hle⟩ := RealAlg.exists_pos_le_of_finset
    (s := ((univ : Finset (A × ι)).image fun p => |MvPolynomial.eval (x p.1) (f p.2)|).filter
      (0 < ·)) fun a ha => (mem_filter.mp ha).2
  have hval : ∀ a i, MvPolynomial.eval (x a) (f i) ≠ 0 →
      ε / 2 < |MvPolynomial.eval (x a) (f i)| := fun a i h => by
    have := hle _ (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ (a, i)), abs_pos.mpr h⟩)
    simp only at this
    linarith
  let F : ι × Bool → MvPolynomial σ ℝ := fun p =>
    f p.1 + MvPolynomial.C (if p.2 then ε / 2 else -(ε / 2))
  have hFt : ∀ (y : σ → ℝ) i, MvPolynomial.eval y (F (i, true)) =
      MvPolynomial.eval y (f i) + ε / 2 := fun y i => by simp [F]
  have hFf : ∀ (y : σ → ℝ) i, MvPolynomial.eval y (F (i, false)) =
      MvPolynomial.eval y (f i) - ε / 2 := fun y i => by simp [F, sub_eq_add_neg]
  have hinj : Function.Injective x := fun a b h => hx a b fun i => by rw [h]
  have key := RealAlg.card_le_of_strictSigns F hk (fun p => by
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (hf _) ?_)
      rw [MvPolynomial.totalDegree_C]
      exact Nat.zero_le _) (univ.image x) (by
      rintro _ hy ⟨i, b⟩
      obtain ⟨a, -, rfl⟩ := mem_image.mp hy
      have h := hval a i
      cases b with
      | true =>
        rw [hFt]
        intro h0
        have h1 : MvPolynomial.eval (x a) (f i) = -(ε / 2) := by linarith
        have h2 := h (by rw [h1]; linarith)
        rw [h1, abs_neg, abs_of_pos (by linarith)] at h2
        exact h2.false
      | false =>
        rw [hFf]
        intro h0
        have h1 : MvPolynomial.eval (x a) (f i) = ε / 2 := by linarith
        have h2 := h (by rw [h1]; linarith)
        rw [h1, abs_of_pos (by linarith)] at h2
        exact h2.false) (by
      intro _ hy _ hz hyz
      obtain ⟨a, -, rfl⟩ := mem_image.mp hy
      obtain ⟨b, -, rfl⟩ := mem_image.mp hz
      refine congrArg x (hx a b fun i => ?_)
      have h₁ := hyz (i, true)
      have h₂ := hyz (i, false)
      rw [hFt, hFt] at h₁
      rw [hFf, hFf] at h₂
      have ha := hval a i
      have hb := hval b i
      generalize MvPolynomial.eval (x a) (f i) = p at *
      generalize MvPolynomial.eval (x b) (f i) = q at *
      rcases lt_trichotomy p 0 with hp | hp | hp
      · have hp' := ha hp.ne
        rw [abs_of_neg hp] at hp'
        have hq : q < 0 := by
          by_contra hq
          nlinarith [mul_pos (show 0 < -(p + ε / 2) by linarith) (show 0 < q + ε / 2 by linarith)]
        rw [sign_neg hp, sign_neg hq]
      · subst hp
        have hq₁ : 0 < q + ε / 2 := by
          by_contra hq
          nlinarith
        have hq₂ : q - ε / 2 < 0 := by
          by_contra hq
          nlinarith
        have hq : q = 0 := by
          by_contra hq
          have := hb hq
          rcases lt_abs.mp this with h | h <;> linarith
        rw [hq]
      · have hp' := ha hp.ne'
        rw [abs_of_pos hp] at hp'
        have hq : 0 < q := by
          by_contra hq
          nlinarith [mul_pos (show 0 < p - ε / 2 by linarith) (show 0 < -(q - ε / 2) by linarith)]
        rw [sign_pos hp, sign_pos hq])
  rw [card_image_of_injective _ hinj, card_univ] at key
  refine key.trans ?_
  calc _ ≤ ∑ S ∈ (univ : Finset (Finset ((ι × Bool) ⊕ σ × Bool))).filter
        (fun S => S.card ≤ Fintype.card σ), (8 * k) ^ Fintype.card σ := by
        refine sum_le_sum fun S hS => ?_
        rw [show 8 * k = 4 * (2 * k) by ring, mul_pow 4]
        exact Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (show 0 < 4 by norm_num) (mem_filter.mp hS).2)
    _ ≤ (Fintype.card ((ι × Bool) ⊕ σ × Bool) + 1) ^ Fintype.card σ *
        (8 * k) ^ Fintype.card σ := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_filter_card_le _)
    _ = _ := by
        rw [← mul_pow]
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
        ring

/-! ### Complexes with a complete skeleton -/

section Level

variable {R : Type*} [Fintype R] [DecidableEq R] {r : ℕ}

/-- The subsets of `R` with `r` elements. -/
abbrev Level (R : Type*) (r : ℕ) : Type _ := {T : Finset R // T.card = r}

/-- The complex `K_H`: all subsets of `R` with fewer than `r` elements and the members of `H`. -/
def levelComplex (H : Finset (Level R r)) : Set (Finset R) :=
  {S | S.card < r ∨ ∃ h : S.card = r, (⟨S, h⟩ : Level R r) ∈ H}

omit [Fintype R] [DecidableEq R] in
theorem isLowerSet_levelComplex (H : Finset (Level R r)) : IsLowerSet (levelComplex H) := by
  intro S S' hsub hS
  have hle := card_le_card hsub
  rcases hS with hS | ⟨hS, hH⟩
  · exact .inl (hle.trans_lt hS)
  · rcases hle.lt_or_eq with h | h
    · exact .inl (h.trans_eq hS)
    · obtain rfl := eq_of_subset_of_card_le hsub h.ge
      exact .inr ⟨hS, hH⟩

/-- The Bier sphere of the complex `K_H`. -/
abbrev levelSphere (H : Finset (Level R r)) : PreAbstractSimplicialComplex (R ⊕ R) :=
  bierPre (levelComplex H) (isLowerSet_levelComplex H)

/-- All elements of both copies of `R` are vertices. -/
theorem mem_vertices_levelSphere (hr : 2 ≤ r) (hr' : r + 2 ≤ Fintype.card R)
    (H : Finset (Level R r)) (i : R ⊕ R) : i ∈ (levelSphere H).vertices := by
  change {i} ∈ levelSphere H
  refine mem_bierPre.mpr ⟨singleton_nonempty _, .inl ?_, fun h => ?_, ?_⟩
  · refine (card_le_card (show ({i} : Finset (R ⊕ R)).toLeft ⊆ ({i.elim id id} : Finset R) from
      fun a ha => ?_)).trans_lt (by rw [card_singleton]; omega)
    obtain rfl : Sum.inl a = i := by simpa using ha
    simp
  · have h₁ : (({i} : Finset (R ⊕ R)).toRight).card ≤ 1 := by
      refine (card_le_card (show ({i} : Finset (R ⊕ R)).toRight ⊆ ({i.elim id id} : Finset R) from
        fun a ha => ?_)).trans_eq (card_singleton _)
      obtain rfl : Sum.inr a = i := by simpa using ha
      simp
    have h₂ := card_compl_add_card (({i} : Finset (R ⊕ R)).toRight)
    rcases h with h | ⟨h, -⟩ <;> omega
  · cases i with
    | inl i => exact disjoint_left.mpr fun a _ ha => by simp at ha
    | inr i => exact disjoint_left.mpr fun a ha _ => by simp at ha

/-- The vertices `i` for `i ∈ T` and `i'` for `i ∉ T`. -/
def splitVertex (T : Finset R) (i : R) : R ⊕ R := if i ∈ T then .inl i else .inr i

omit [Fintype R] in
theorem injective_splitVertex (T : Finset R) : Function.Injective (splitVertex T) := by
  intro i j h
  unfold splitVertex at h
  split_ifs at h
  · exact Sum.inl_injective h
  · exact Sum.inr_injective h

/-- The vertices of `splitVertex T` without one of them form a face of the Bier sphere of `K_H`, if
the omitted vertex belongs to `T` and `T ∉ H`, or if it does not belong to `T` and `T ∈ H`. -/
theorem image_splitVertex_mem (hR : 2 ≤ Fintype.card R) (H : Finset (Level R r)) (T : Level R r)
    (e : R) (he : e ∈ T.1 ↔ T ∉ H) :
    (univ.erase e).image (splitVertex T.1) ∈ levelSphere H := by
  have h₁ : ((univ.erase e).image (splitVertex T.1)).toLeft = T.1.erase e := by
    ext i
    simp only [mem_toLeft, mem_image, mem_erase, mem_univ, and_true, splitVertex]
    constructor
    · rintro ⟨j, hj, h⟩
      split_ifs at h with hjT
      obtain rfl := Sum.inl_injective h
      exact ⟨hj, hjT⟩
    · exact fun ⟨hi, hiT⟩ => ⟨i, hi, by simp [hiT]⟩
  have h₂ : ((univ.erase e).image (splitVertex T.1)).toRight = T.1ᶜ.erase e := by
    ext i
    simp only [mem_toRight, mem_image, mem_erase, mem_univ, and_true, splitVertex, mem_compl]
    constructor
    · rintro ⟨j, hj, h⟩
      split_ifs at h with hjT
      obtain rfl := Sum.inr_injective h
      exact ⟨hj, hjT⟩
    · exact fun ⟨hi, hiT⟩ => ⟨i, hi, by simp [hiT]⟩
  refine mem_bierPre.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [image_nonempty, ← card_pos, card_erase_of_mem (mem_univ e), card_univ]
    omega
  · rw [h₁]
    by_cases hT : e ∈ T.1
    · refine .inl ?_
      rw [card_erase_of_mem hT, T.2]
      have := card_pos.mpr ⟨e, hT⟩
      have := T.2
      omega
    · rw [erase_eq_of_notMem hT]
      exact .inr ⟨T.2, by_contra fun h' => hT (he.mpr h')⟩
  · rw [h₂, compl_erase, compl_compl]
    by_cases hT : e ∈ T.1
    · rw [insert_eq_of_mem hT]
      rintro (h | ⟨_, h⟩)
      · exact h.ne T.2
      · exact he.mp hT h
    · intro h
      have := card_insert_of_notMem hT
      have := T.2
      rcases h with h | ⟨h, -⟩ <;> omega
  · rw [h₁, h₂]
    exact disjoint_compl_right.mono (erase_subset _ _) (erase_subset _ _)

/-! ### Determinants -/

/-- If a functional vanishes at the rows of a regular matrix except the row `e` and has the same
strict sign at the row `e` and at a vector `w`, then replacing the row `e` by `w` does not change
the sign of the determinant. -/
theorem det_updateRow_mul_pos (A : Matrix R R ℝ) (hA : A.det ≠ 0) (e : R) (w : R → ℝ)
    (g : Dual ℝ (R → ℝ)) (h₀ : ∀ i, i ≠ e → g (A i) = 0) (he : g (A e) < 0) (hw : g w < 0) :
    0 < (A.updateRow e w).det * A.det := by
  let c := Matrix.vecMul w A⁻¹
  have hc : ∑ i, c i • A i = w := by
    rw [← Matrix.vecMul_eq_sum, Matrix.vecMul_vecMul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA), Matrix.vecMul_one]
  have h₁ : (A.updateRow e w).det = c e * A.det := by
    conv_lhs => rw [← hc]
    exact Matrix.det_updateRow_sum A e c
  have h₂ : g w = c e * g (A e) := by
    conv_lhs => rw [← hc]
    rw [map_sum, sum_eq_single_of_mem e (mem_univ e) fun i _ hi => by
      rw [map_smul, h₀ i hi, smul_zero], map_smul, smul_eq_mul]
  have h₃ : 0 < c e := by
    by_contra h
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.mp h) he.le]
  rw [h₁, mul_assoc]
  exact mul_pos h₃ (mul_self_pos.mpr hA)

/-- The vectors of `splitVertex T` form a basis if the vertices without `e` form a face. -/
theorem det_splitVertex_ne_zero {K : PreAbstractSimplicialComplex (R ⊕ R)} {v : R ⊕ R → R → ℝ}
    (hv : IsConicSupport K v) (hK : ∀ i, i ∈ K.vertices) (T : Finset R) {e : R}
    (he : (univ.erase e).image (splitVertex T) ∈ K) :
    (Matrix.of fun i => v (splitVertex T i)).det ≠ 0 := by
  have hinj := injective_splitVertex T
  intro h0
  obtain ⟨c, hc, hsum⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  rw [Matrix.vecMul_eq_sum] at hsum
  have hsum : ∑ i, c i • v (splitVertex T i) = 0 := hsum
  -- the coefficient of `e`
  have hce : c e = 0 := by
    obtain ⟨g, h₁, h₂⟩ := hv _ (.inr he)
    have h₃ := congrArg g hsum
    rw [map_sum, map_zero, sum_eq_single_of_mem e (mem_univ e) fun i _ hi => by
      rw [map_smul, h₁ _ (mem_image_of_mem _ (mem_erase.mpr ⟨hi, mem_univ i⟩)), smul_zero],
      map_smul, smul_eq_mul] at h₃
    refine (mul_eq_zero.mp h₃).resolve_right (h₂ _ (hK _) fun h => ?_).ne
    obtain ⟨j, hj, hj'⟩ := mem_image.mp h
    exact (mem_erase.mp hj).1 (hinj hj')
  refine hc (funext fun i => ?_)
  by_cases hi : i = e
  · rw [hi, hce, Pi.zero_apply]
  · obtain ⟨g, h₁, h₂⟩ := hv _ (mem_or_eq_empty_of_subset (.inr he)
      (erase_subset (splitVertex T i) _))
    have h₃ := congrArg g hsum
    rw [map_sum, map_zero, sum_eq_single_of_mem i (mem_univ i) fun j _ hj => by
      by_cases hj' : j = e
      · rw [hj', hce, zero_smul, map_zero]
      · rw [map_smul, h₁ _ (mem_erase.mpr ⟨fun h => hj (hinj h),
          mem_image_of_mem _ (mem_erase.mpr ⟨hj', mem_univ j⟩)⟩), smul_zero],
      map_smul, smul_eq_mul] at h₃
    exact (mul_eq_zero.mp h₃).resolve_right (h₂ _ (hK _) (notMem_erase _ _)).ne

theorem sign_det_update_mul_pos {K : PreAbstractSimplicialComplex (R ⊕ R)} {v : R ⊕ R → R → ℝ}
    (hv : IsConicSupport K v) (hK : ∀ i, i ∈ K.vertices) (T : Finset R) {e : R}
    (he : (univ.erase e).image (splitVertex T) ∈ K) {w : R ⊕ R}
    (hw : w ∉ Set.range (splitVertex T)) :
    0 < (Matrix.of fun i => v (Function.update (splitVertex T) e w i)).det *
      (Matrix.of fun i => v (splitVertex T i)).det := by
  have hinj := injective_splitVertex T
  obtain ⟨g, h₁, h₂⟩ := hv _ (.inr he)
  have h := det_updateRow_mul_pos _ (det_splitVertex_ne_zero hv hK T he) e (v w) g
    (fun i hi => h₁ _ (mem_image_of_mem _ (mem_erase.mpr ⟨hi, mem_univ i⟩)))
    (h₂ _ (hK _) fun h => by
      obtain ⟨j, hj, hj'⟩ := mem_image.mp h
      exact (mem_erase.mp hj).1 (hinj hj'))
    (h₂ _ (hK _) fun h => by
      obtain ⟨j, -, hj⟩ := mem_image.mp h
      exact hw ⟨j, hj⟩)
  convert h using 3
  ext i j
  by_cases hi : i = e
  · subst hi
    simp
  · simp [hi]

/-- **The signs of the determinants determine the family.** Let `v` and `v'` support the Bier
spheres of `K_H` and `K_{H'}`. If the determinants of the families of `m` different vectors have the
same signs, then `H = H'`. -/
theorem eq_of_sign_det_eq (hr : 2 ≤ r) (hr' : r + 2 ≤ Fintype.card R) {H H' : Finset (Level R r)}
    {v v' : R ⊕ R → R → ℝ} (hv : IsConicSupport (levelSphere H) v)
    (hv' : IsConicSupport (levelSphere H') v')
    (hs : ∀ f : R → R ⊕ R, Function.Injective f →
      SignType.sign (Matrix.of fun i => v (f i)).det =
        SignType.sign (Matrix.of fun i => v' (f i)).det) : H = H' := by
  suffices key : ∀ {H H' : Finset (Level R r)} {v v' : R ⊕ R → R → ℝ},
      IsConicSupport (levelSphere H) v → IsConicSupport (levelSphere H') v' →
      (∀ f : R → R ⊕ R, Function.Injective f → SignType.sign (Matrix.of fun i => v (f i)).det =
        SignType.sign (Matrix.of fun i => v' (f i)).det) → H ⊆ H' from
    (key hv hv' hs).antisymm (key hv' hv fun f hf => (hs f hf).symm)
  clear hs hv hv' v v' H H'
  intro H H' v v' hv hv' hs T hT
  by_contra hT'
  have hR : 2 ≤ Fintype.card R := by omega
  have hK := mem_vertices_levelSphere hr hr' H
  have hK' := mem_vertices_levelSphere hr hr' H'
  have hinj := injective_splitVertex T.1
  obtain ⟨i₀, hi₀⟩ : T.1.Nonempty := card_pos.mp (by rw [T.2]; omega)
  let w : R ⊕ R := .inr i₀
  have hw : w ∉ Set.range (splitVertex T.1) := by
    rintro ⟨j, hj⟩
    simp only [splitVertex, w] at hj
    split_ifs at hj with h
    exact h (Sum.inr_injective hj ▸ hi₀)
  have hsplit := hs _ hinj
  -- the coordinates of `w` in the basis are positive
  have hpos : ∀ e, 0 < (Matrix.of fun i => v (Function.update (splitVertex T.1) e w i)).det *
      (Matrix.of fun i => v (splitVertex T.1 i)).det := by
    intro e
    by_cases he : e ∈ T.1
    · have h := sign_det_update_mul_pos hv' hK' T.1
        (image_splitVertex_mem hR H' T e (iff_of_true he hT')) hw
      have hu : Function.Injective (Function.update (splitVertex T.1) e w) :=
        fun i j hij => by
          by_cases hi : i = e <;> by_cases hj : j = e
          · rw [hi, hj]
          · rw [hi, Function.update_self, Function.update_of_ne hj] at hij
            exact (hw ⟨j, hij.symm⟩).elim
          · rw [hj, Function.update_self, Function.update_of_ne hi] at hij
            exact (hw ⟨i, hij⟩).elim
          · rw [Function.update_of_ne hi, Function.update_of_ne hj] at hij
            exact hinj hij
      rw [← sign_eq_one_iff, sign_mul] at h ⊢
      rwa [hs _ hu, hsplit]
    · exact sign_det_update_mul_pos hv hK T.1
        (image_splitVertex_mem hR H T e (iff_of_false he (not_not.mpr hT))) hw
  let A : Matrix R R ℝ := Matrix.of fun i => v (splitVertex T.1 i)
  have hA : A.det ≠ 0 := fun h => by
    have := hpos i₀
    rw [show (Matrix.of fun i => v (splitVertex T.1 i)).det = 0 from h, mul_zero] at this
    exact this.false
  let c := Matrix.vecMul (v w) A⁻¹
  have hc : ∑ i, c i • A i = v w := by
    rw [← Matrix.vecMul_eq_sum, Matrix.vecMul_vecMul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA), Matrix.vecMul_one]
  have hcpos : ∀ e, 0 < c e := by
    intro e
    have h₁ : (Matrix.of fun i => v (Function.update (splitVertex T.1) e w i)) =
        A.updateRow e (v w) := by
      ext i j
      by_cases hi : i = e
      · subst hi
        simp
      · simp [hi, A]
    have h₂ := hpos e
    rw [h₁, ← hc, Matrix.det_updateRow_sum, show (Matrix.of fun i => v (splitVertex T.1 i)) = A
      from rfl, smul_eq_mul, mul_assoc] at h₂
    by_contra h
    nlinarith [mul_nonneg (neg_nonneg.mpr (not_lt.mp h)) (mul_self_nonneg A.det)]
  -- the functional of the vertex `w`
  obtain ⟨g, h₁, h₂⟩ := hv {w} (.inr (hK w))
  have h₃ := congrArg g hc
  rw [h₁ w (mem_singleton_self w), map_sum] at h₃
  refine (sum_neg (fun i _ => ?_) ⟨i₀, mem_univ i₀⟩).ne h₃
  rw [map_smul, smul_eq_mul]
  exact mul_neg_of_pos_of_neg (hcpos i) (h₂ _ (hK _) fun h => hw ⟨i, mem_singleton.mp h⟩)

/-- **The bound.** Let `R` have `m` elements and let `2 ≤ r ≤ m - 2`. If for all families `H` of
subsets with `r` elements there are vectors in `ℝ ^ m` that support the Bier sphere of `K_H`, then
`2 ^ C(m, r)` is at most the bound for the number of the sign patterns of the determinants. -/
theorem two_pow_choose_le (hr : 2 ≤ r) (hr' : r + 2 ≤ Fintype.card R)
    (h : ∀ H : Finset (Level R r), HasConicSupport (levelSphere H) (Fintype.card R)) :
    2 ^ (Fintype.card R).choose r ≤ (8 * Fintype.card R *
      (2 * (2 * Fintype.card R).choose (Fintype.card R) +
        2 * (2 * Fintype.card R * Fintype.card R) + 1)) ^
          (2 * Fintype.card R * Fintype.card R) := by
  choose v hv using fun H => (h H).exists_vectors rfl
  -- an enumeration of each set of `m` vertices
  let ι := Level (R ⊕ R) (Fintype.card R)
  have en : ∀ S : ι, Nonempty (R ≃ S.1) := fun S =>
    Fintype.card_eq.mp (by rw [Fintype.card_coe, S.2])
  let e : ∀ S : ι, R ≃ S.1 := fun S => (en S).some
  let f : ι → MvPolynomial ((R ⊕ R) × R) ℝ := fun S =>
    (Matrix.of fun i j => MvPolynomial.X ((e S i : R ⊕ R), j)).det
  have hdeg : ∀ S, (f S).totalDegree ≤ Fintype.card R := fun S => by
    simp only [f, Matrix.det_apply]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => ?_)
    refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    simp [MvPolynomial.totalDegree_X]
  have hval : ∀ (u : R ⊕ R → R → ℝ) S, MvPolynomial.eval (fun p => u p.1 p.2) (f S) =
      (Matrix.of fun i => u (e S i)).det := fun u S => by
    simp only [f]
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp
  have key := card_le_of_signs f (by omega) hdeg (fun H p => v H p.1 p.2) fun H H' hs => by
    refine eq_of_sign_det_eq hr hr' (hv H) (hv H') fun g hg => ?_
    -- the family `g` is an enumeration up to a permutation
    let S : ι := ⟨univ.image g, by rw [card_image_of_injective _ hg, card_univ]⟩
    let g' : R ≃ S.1 := (Equiv.ofInjective g hg).trans
      (Equiv.subtypeEquivRight fun x => by simp [S])
    have hg' : ∀ i, (g' i : R ⊕ R) = g i := fun i => rfl
    let π : Equiv.Perm R := g'.trans (e S).symm
    have hπ : ∀ i, (e S (π i) : R ⊕ R) = g i := fun i => by simp [π, hg']
    have hdet : ∀ u : R ⊕ R → R → ℝ, (Matrix.of fun i => u (g i)).det =
        Equiv.Perm.sign π * (Matrix.of fun i => u (e S i)).det := fun u => by
      rw [← Matrix.det_permute]
      congr 1
      ext i j
      simp [hπ]
    have h := hs S
    rw [hval, hval] at h
    rw [hdet, hdet, sign_mul, sign_mul, h]
  simp only [Fintype.card_finset, Fintype.card_prod, Fintype.card_sum] at key
  rw [show Fintype.card (Level R r) = (Fintype.card R).choose r from Fintype.card_finset_len r,
    show Fintype.card ι = (2 * Fintype.card R).choose (Fintype.card R) by
      rw [show Fintype.card ι = (Fintype.card (R ⊕ R)).choose (Fintype.card R) from
        Fintype.card_finset_len _, Fintype.card_sum, two_mul], ← two_mul] at key
  exact key

end Level

end TopComb.Bier
