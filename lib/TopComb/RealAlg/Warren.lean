module

public import TopComb.RealAlg.Generic

@[expose] public section

/-!
# Strict sign patterns of real polynomials

`card_le_of_strictSigns`: let `f_i`, `i : ι`, be real polynomials of degree at most `k ≥ 1` in
`m` variables. A set of points at which no `f_i` vanishes, with pairwise distinct sign vectors
`(sign f_i(x))_i`, has at most `(2k)^m ∑ 4^{|S|}` elements, the sum over the sets `S` of at most
`m` of the `t + 2m` polynomials `f_i` and `x_l` (twice). This is the core of Warren's bound
(H. E. Warren, *Lower bounds for approximation by nonlinear manifolds*, 1968).

Shift the `f_i` by small generic `δ_i`, which keeps the signs at the given points, and add the
`2m` faces `x_l = δ_{l,±}` of a box containing the points, with generic `δ_{l,±}`. Distinct
sign vectors lie in distinct components of the complement of the hypersurfaces, and these
components lie in the box, so `card_le_of_generic` applies.
-/

noncomputable section

open MvPolynomial Set Function

namespace TopComb.RealAlg

variable {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]

/-- The polynomials `f_i` and the coordinates `x_l`, once for each face `x_l = ±R` of a box. -/
def boxFamily (f : ι → MvPolynomial σ ℝ) : ι ⊕ (σ × Bool) → MvPolynomial σ ℝ
  | .inl i => f i
  | .inr lb => X lb.1

theorem exists_pos_le_of_finset {s : Finset ℝ} (h : ∀ a ∈ s, 0 < a) :
    ∃ η > 0, ∀ a ∈ s, η ≤ a := by
  rcases s.eq_empty_or_nonempty with hs | hs
  · exact ⟨1, one_pos, by simp [hs]⟩
  · exact ⟨s.min' hs, h _ (s.min'_mem hs), fun a ha => s.min'_le a ha⟩

theorem mul_pos_of_sub_mul_sub {u v d : ℝ} (h : 0 < (u - d) * (v - d)) (hu : |d| < |u|)
    (hv : |d| < |v|) : 0 < u * v := by
  have hd := abs_nonneg d
  rcases lt_or_ge 0 u with hu0 | hu0 <;> rcases lt_or_ge 0 v with hv0 | hv0
  · exact mul_pos hu0 hv0
  · rw [abs_of_pos hu0] at hu; rw [abs_of_nonpos hv0] at hv
    have h1 : 0 < u - d := by linarith [le_abs_self d]
    have h2 : v - d < 0 := by linarith [neg_abs_le d]
    nlinarith
  · rw [abs_of_nonpos hu0] at hu; rw [abs_of_pos hv0] at hv
    have h1 : u - d < 0 := by linarith [neg_abs_le d]
    have h2 : 0 < v - d := by linarith [le_abs_self d]
    nlinarith
  · rw [abs_of_nonpos hu0] at hu; rw [abs_of_nonpos hv0] at hv
    have h1 : u < 0 := by linarith
    have h2 : v < 0 := by linarith
    exact mul_pos_of_neg_of_neg h1 h2

/-- **Strict sign patterns.** Points where no `f_i` vanishes, with pairwise distinct sign vectors,
number at most `(2k)^m ∑_{|S| ≤ m} 4^{|S|}`, `S` ranging over sets of the `t + 2m` polynomials
`f_i` and `x_l` (twice). -/
theorem card_le_of_strictSigns (f : ι → MvPolynomial σ ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hf : ∀ i, (f i).totalDegree ≤ k) (P : Finset (σ → ℝ)) (hP0 : ∀ x ∈ P, ∀ i, eval x (f i) ≠ 0)
    (hPinj : ∀ x ∈ P, ∀ x' ∈ P, (∀ i, 0 < eval x (f i) * eval x' (f i)) → x = x') :
    P.card ≤ ∑ S ∈ (Finset.univ : Finset (Finset (ι ⊕ σ × Bool))).filter
      (fun S => S.card ≤ Fintype.card σ), 4 ^ S.card * (2 * k) ^ Fintype.card σ := by
  classical
  have hempty : (∅ : Finset (ι ⊕ σ × Bool)) ∈ (Finset.univ : Finset (Finset (ι ⊕ σ × Bool))).filter
      (fun S => S.card ≤ Fintype.card σ) := by simp
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · -- no variables: at most one point
    have h1 : P.card ≤ 1 := Finset.card_le_one.mpr fun x _ y _ => Subsingleton.elim x y
    refine h1.trans ?_
    refine le_trans ?_ (Finset.single_le_sum (fun S _ => Nat.zero_le _) hempty)
    simp
  -- the size of the shifts and of the box
  obtain ⟨η, hη, hηP⟩ := exists_pos_le_of_finset (s := (P ×ˢ Finset.univ).image
    fun q : (σ → ℝ) × ι => |eval q.1 (f q.2)|) (by
      intro a ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ha
      exact abs_pos.mpr (hP0 q.1 (Finset.mem_product.mp hq).1 q.2))
  have hη' : ∀ x ∈ P, ∀ i, η ≤ |eval x (f i)| := fun x hx i =>
    hηP _ (Finset.mem_image.mpr ⟨(x, i), Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩, rfl⟩)
  set R : ℝ := 1 + ∑ x ∈ P, ∑ l, |x l|
  have hR : ∀ x ∈ P, ∀ l, |x l| < R := by
    intro x hx l
    have h1 : |x l| ≤ ∑ l', |x l'| :=
      Finset.single_le_sum (f := fun l' => |x l'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
    have h2 : ∑ l', |x l'| ≤ ∑ x' ∈ P, ∑ l', |x' l'| :=
      Finset.single_le_sum (f := fun x' : σ → ℝ => ∑ l', |x' l'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hx
    simp only [R]; linarith
  have hR0 : 0 ≤ R - 1 := by
    simp only [R, add_sub_cancel_left]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  -- the open set of admissible parameters
  set I : (ι ⊕ σ × Bool) ⊕ σ → Set ℝ := fun q => match q with
    | .inl (.inl _) => Ioo (-η) η
    | .inl (.inr (_, true)) => Ioo R (R + 1)
    | .inl (.inr (_, false)) => Ioo (-R - 1) (-R)
    | .inr _ => univ
  have hIopen : ∀ q, IsOpen (I q) := by
    rintro ((_ | ⟨_, _ | _⟩) | _) <;> simp [I, isOpen_Ioo]
  have hIne : ∀ q, (I q).Nonempty := by
    rintro ((_ | ⟨_, _ | _⟩) | _) <;> simp [I, hη]
  obtain ⟨p, hpO, hgen⟩ := exists_generic (boxFamily f)
    (isOpen_set_pi finite_univ fun q _ => hIopen q) (univ_pi_nonempty_iff.mpr hIne)
  have hpI : ∀ q, p q ∈ I q := fun q => hpO q (mem_univ q)
  set δ : ι ⊕ σ × Bool → ℝ := fun j => p (.inl j)
  have hδi : ∀ i, |δ (.inl i)| < η := fun i => abs_lt.mpr (hpI (.inl (.inl i)))
  have hδt : ∀ l, R < δ (.inr (l, true)) ∧ δ (.inr (l, true)) < R + 1 :=
    fun l => hpI (.inl (.inr (l, true)))
  have hδf : ∀ l, -R - 1 < δ (.inr (l, false)) ∧ δ (.inr (l, false)) < -R :=
    fun l => hpI (.inl (.inr (l, false)))
  have hdeg : ∀ j, (boxFamily f j).totalDegree ≤ k := by
    rintro (i | ⟨l, b⟩)
    · exact hf i
    · simp [boxFamily, totalDegree_X]; omega
  have hevX : ∀ x l b, eval x (boxFamily f (.inr (l, b))) = x l := by simp [boxFamily]
  have hshift : ∀ x ∈ P, ∀ i, |δ (.inl i)| < |eval x (f i)| :=
    fun x hx i => (hδi i).trans_le (hη' x hx i)
  refine card_le_of_generic hk hdeg hgen P ?_ ?_ ?_
  · -- the points lie in the complement
    intro x hx j
    rcases j with i | ⟨l, b⟩
    · intro h
      have := hshift x hx i
      simp only [boxFamily] at h
      rw [h] at this; exact lt_irrefl _ this
    · rw [hevX]
      have := abs_lt.mp (hR x hx l)
      cases b
      · have := (hδf l).2; intro h; linarith
      · have := (hδt l).1; intro h; linarith
  · -- distinct sign vectors lie in distinct components
    intro x hx x' hx' hxx'
    refine hPinj x hx x' hx' fun i => ?_
    have h := mul_pos_of_mem_component hxx' (.inl i)
    exact mul_pos_of_sub_mul_sub h (hshift x hx i) (hshift x' hx' i)
  · -- the components lie in the box
    intro x hx
    set B : Set (σ → ℝ) := univ.pi fun l => Icc (δ (.inr (l, false))) (δ (.inr (l, true)))
    have hB : IsCompact B := isCompact_univ_pi fun l => isCompact_Icc
    refine hB.of_isClosed_subset isClosed_closure (closure_minimal ?_ hB.isClosed)
    intro x' hx' l _
    have hxl := abs_lt.mp (hR x hx l)
    have h1 := mul_pos_of_mem_component hx' (.inr (l, true))
    have h2 := mul_pos_of_mem_component hx' (.inr (l, false))
    rw [hevX, hevX] at h1 h2
    have ht := (hδt l).1
    have hf' := (hδf l).2
    constructor
    · by_contra hlt; push Not at hlt; nlinarith
    · by_contra hlt; push Not at hlt; nlinarith

end TopComb.RealAlg
