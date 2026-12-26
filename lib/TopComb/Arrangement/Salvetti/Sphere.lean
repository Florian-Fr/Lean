module

public import TopComb.Arrangement.Salvetti.FacePoset
public import TopComb.Nerve.LevelN
public import TopComb.Simplicial.StraightLine

/-!
# The cell decomposition of the sphere by a central arrangement

Let `l i : V →ₗ[ℝ] ℝ` be a finite family of linear forms on a real normed space `V` whose only
common zero is the origin; that is, the hyperplanes `ker (l i)` form an essential central
arrangement. The faces of the arrangement other than the origin are cones, and their intersections
with the unit sphere are the open cells of a regular cell decomposition of the sphere. The module
`TopComb.Arrangement.Salvetti.SphereCells` shows that the closed cells are balls.

## Main definitions

* `AffineArrangement.centralForms l`: the family of linear forms as an affine arrangement;
* `AffineArrangement.SphereCell l`: the poset of the faces other than the origin.

## Main results

* `AffineArrangement.exists_homeomorph_sphere`: **the order complex of the poset of the cells is
  homeomorphic to the unit sphere**, and the homeomorphism maps the chains of the cells below `σ`
  onto the closed cell of `σ`, and the chains with the greatest element `σ` onto the open cell.

The homeomorphism in the first theorem maps a point with the barycentric coordinates `c σ` to the
radial projection of `∑ σ, c σ • p σ`, where `p σ` is a point of the face `σ`. It is bijective,
since every point of `V` is in a unique way a combination with positive coefficients of the points
`p σ` for the elements `σ` of a chain of cells.

## References

* A. Björner, M. Las Vergnas, B. Sturmfels, N. White, G. M. Ziegler, *Oriented Matroids*, Cambridge
  University Press, 1999.
* P. Orlik, H. Terao, *Arrangements of Hyperplanes*, Springer, 1992.
-/

@[expose] public section

open Module Set TauCeti.AbstractSimplicialComplex Metric
open scoped TopComb.SignVector

namespace TopComb.AffineArrangement

section Combinations

variable {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A family of linear forms as an arrangement of affine forms. -/
abbrev centralForms (l : ι → V →ₗ[K] K) : ι → V →ᵃ[K] K := fun i => (l i).toAffineMap

variable [LinearOrder K]

/-- **The cells of the sphere** for a central arrangement: the faces other than the origin. -/
abbrev SphereCell (l : ι → V →ₗ[K] K) : Type _ := {σ : Face (centralForms l) // σ.signs ≠ 0}

variable [IsStrictOrderedRing K]

theorem sign_eq_iff_pos_mul {s : SignType} (hs : s ≠ 0) {x : K} :
    SignType.sign x = s ↔ 0 < (s : K) * x := by
  rcases SignType.trichotomy s with rfl | rfl | rfl
  · simp [sign_eq_neg_one_iff]
  · exact absurd rfl hs
  · simp [sign_eq_one_iff]

variable {l : ι → V →ₗ[K] K} {p : SphereCell l → V} {c d : SphereCell l → K}

section

variable [Fintype (SphereCell l)]

/-- A combination with nonnegative coefficients of points of the cells of a chain lies in the
greatest cell with a positive coefficient. -/
theorem faceOf_sum (hp : ∀ σ, faceOf (centralForms l) (p σ) = σ.1) (hc : ∀ σ, 0 ≤ c σ)
    {τ : SphereCell l} (hτ : c τ ≠ 0) (h : ∀ σ, c σ ≠ 0 → σ ≤ τ) :
    faceOf (centralForms l) (∑ σ, c σ • p σ) = τ.1 := by
  have hs : ∀ σ i, SignType.sign (l i (p σ)) = σ.1.signs i := fun σ i =>
    congrFun (congrArg Face.signs (hp σ)) i
  refine Face.ext (funext fun i => ?_)
  change SignType.sign (l i (∑ σ, c σ • p σ)) = _
  simp only [map_sum, map_smul, smul_eq_mul]
  have key : ∀ σ, c σ ≠ 0 → σ.1.signs i ≠ 0 → σ.1.signs i = τ.1.signs i := fun σ hσ => h σ hσ i
  by_cases hi : τ.1.signs i = 0
  · rw [hi, sign_eq_zero_iff]
    refine Finset.sum_eq_zero fun σ _ => ?_
    by_cases hσ : c σ = 0
    · rw [hσ, zero_mul]
    · have h1 : σ.1.signs i = 0 := by
        by_contra h1
        exact h1 ((key σ hσ h1).trans hi)
      rw [sign_eq_zero_iff.1 ((hs σ i).trans h1), mul_zero]
  · rw [sign_eq_iff_pos_mul hi, Finset.mul_sum]
    have h0 : ∀ σ, c σ ≠ 0 → σ.1.signs i ≠ 0 → 0 < (τ.1.signs i : K) * (c σ * l i (p σ)) :=
      fun σ hσ h1 => by
        rw [mul_left_comm]
        exact mul_pos ((hc σ).lt_of_ne' hσ)
          ((sign_eq_iff_pos_mul hi).1 ((hs σ i).trans (key σ hσ h1)))
    refine Finset.sum_pos' (fun σ _ => ?_) ⟨τ, Finset.mem_univ _, h0 τ hτ hi⟩
    by_cases hσ : c σ = 0
    · rw [hσ, zero_mul, mul_zero]
    by_cases h1 : σ.1.signs i = 0
    · rw [sign_eq_zero_iff.1 ((hs σ i).trans h1), mul_zero, mul_zero]
    · exact (h0 σ hσ h1).le

omit [IsStrictOrderedRing K] in
theorem exists_greatest_of_isChain (h : IsChain (· ≤ ·) {σ | c σ ≠ 0}) (hc : c ≠ 0) :
    ∃ τ, c τ ≠ 0 ∧ ∀ σ, c σ ≠ 0 → σ ≤ τ := by
  obtain ⟨σ, hσ⟩ := Function.ne_iff.1 hc
  obtain ⟨τ, -, hτ⟩ := (Set.toFinite {σ | c σ ≠ 0}).exists_le_maximal hσ
  exact ⟨τ, hτ.1, fun ρ hρ => (h.total hρ hτ.1).elim id fun h' => hτ.2 hρ h'⟩

theorem sum_ne_zero_of_isChain (hp : ∀ σ, faceOf (centralForms l) (p σ) = σ.1)
    (hc : ∀ σ, 0 ≤ c σ) (h : IsChain (· ≤ ·) {σ | c σ ≠ 0}) (h0 : c ≠ 0) :
    ∑ σ, c σ • p σ ≠ 0 := by
  obtain ⟨τ, hτ, h1⟩ := exists_greatest_of_isChain h h0
  intro h2
  have h3 := faceOf_sum hp hc hτ h1
  rw [h2] at h3
  refine τ.2 (h3 ▸ funext fun i => ?_)
  change SignType.sign (l i 0) = 0
  rw [map_zero, sign_zero]

/-- The coefficients of a combination of points of the cells of a chain are unique. -/
theorem eq_of_sum_eq (hp : ∀ σ, faceOf (centralForms l) (p σ) = σ.1)
    (hc : ∀ σ, 0 ≤ c σ) (h : IsChain (· ≤ ·) {σ | c σ ≠ 0})
    (hd : ∀ σ, 0 ≤ d σ) (h' : IsChain (· ≤ ·) {σ | d σ ≠ 0})
    (heq : ∑ σ, c σ • p σ = ∑ σ, d σ • p σ) : c = d := by
  classical
  induction hn : {σ | c σ ≠ 0}.ncard + {σ | d σ ≠ 0}.ncard using Nat.strong_induction_on
    generalizing c d with
  | _ n ih =>
  subst hn
  by_cases hc0 : c = 0
  · by_contra h0
    refine sum_ne_zero_of_isChain hp hd h' (fun h1 => h0 (hc0.trans h1.symm)) ?_
    rw [← heq, hc0]
    simp
  by_cases hd0 : d = 0
  · refine absurd ?_ (sum_ne_zero_of_isChain hp hc h hc0)
    rw [heq, hd0]
    simp
  obtain ⟨τ, hτ, h1⟩ := exists_greatest_of_isChain h hc0
  obtain ⟨τ', hτ', h1'⟩ := exists_greatest_of_isChain h' hd0
  obtain rfl : τ = τ' := Subtype.ext <| by
    rw [← faceOf_sum hp hc hτ h1, heq, faceOf_sum hp hd hτ' h1']
  -- Subtract the smaller one of the coefficients of the greatest cell.
  have key : ∀ {c d : SphereCell l → K}, (∀ σ, 0 ≤ c σ) → IsChain (· ≤ ·) {σ | c σ ≠ 0} →
      (∀ σ, 0 ≤ d σ) → IsChain (· ≤ ·) {σ | d σ ≠ 0} → ∑ σ, c σ • p σ = ∑ σ, d σ • p σ →
      c τ ≠ 0 → c τ ≤ d τ → (∀ m < {σ | c σ ≠ 0}.ncard + {σ | d σ ≠ 0}.ncard,
        ∀ {c d : SphereCell l → K}, (∀ σ, 0 ≤ c σ) → IsChain (· ≤ ·) {σ | c σ ≠ 0} →
        (∀ σ, 0 ≤ d σ) → IsChain (· ≤ ·) {σ | d σ ≠ 0} → ∑ σ, c σ • p σ = ∑ σ, d σ • p σ →
        {σ | c σ ≠ 0}.ncard + {σ | d σ ≠ 0}.ncard = m → c = d) → c = d := by
    intro c d hc h hd h' heq hτ hle ih
    have hτ' : d τ ≠ 0 := ((hc τ).lt_of_ne' hτ |>.trans_le hle).ne'
    have hval : ∀ e : SphereCell l → K, ∀ σ, (e - Pi.single τ (c τ) : SphereCell l → K) σ =
        if σ = τ then e τ - c τ else e σ := fun e σ => by
      by_cases hσ : σ = τ
      · subst hσ
        simp
      · simp [hσ]
    have hsub : ∀ {e : SphereCell l → K}, e τ ≠ 0 →
        {σ | (e - Pi.single τ (c τ) : SphereCell l → K) σ ≠ 0} ⊆ {σ | e σ ≠ 0} := by
      intro e he σ hσ
      rw [mem_ofPred_eq, hval] at hσ
      split_ifs at hσ with h2
      · exact h2 ▸ he
      · exact hσ
    have hnn : ∀ {e : SphereCell l → K}, (∀ σ, 0 ≤ e σ) → c τ ≤ e τ →
        ∀ σ, 0 ≤ (e - Pi.single τ (c τ) : SphereCell l → K) σ := by
      intro e he h2 σ
      rw [hval]
      split_ifs
      exacts [sub_nonneg.2 h2, he σ]
    refine sub_left_injective (ih _ (add_lt_add_of_lt_of_le ?_ ?_) (hnn hc le_rfl)
      (h.mono (hsub hτ)) (hnn hd hle) (h'.mono (hsub hτ')) ?_ rfl)
    · refine Set.ncard_lt_ncard ⟨hsub hτ, fun h2 => ?_⟩ (Set.toFinite _)
      have h3 := h2 hτ
      simp at h3
    · exact Set.ncard_le_ncard (hsub hτ') (Set.toFinite _)
    · simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, heq]
  rcases le_total (c τ) (d τ) with h2 | h2
  · exact key hc h hd h' heq hτ h2 fun m hm _ _ a b a' b' e e' => ih m hm a b a' b' e e'
  · refine (key hd h' hc h heq.symm hτ' h2 fun m hm _ _ a b a' b' e e' => ?_).symm
    exact ih m (by rwa [add_comm]) a b a' b' e e'

/-- **Every point is a combination of points of the cells of a chain**, if the only common zero of
the forms is the origin. -/
theorem exists_sum_eq [Finite ι] (h0 : ∀ x, (∀ i, l i x = 0) → x = 0)
    (hp : ∀ σ, faceOf (centralForms l) (p σ) = σ.1) (x : V) :
    ∃ c : SphereCell l → K, (∀ σ, 0 ≤ c σ) ∧ IsChain (· ≤ ·) {σ | c σ ≠ 0} ∧
      (∀ σ, c σ ≠ 0 → σ.1 ≤ faceOf (centralForms l) x) ∧ ∑ σ, c σ • p σ = x := by
  classical
  induction hF : faceOf (centralForms l) x using WellFoundedLT.induction generalizing x with
  | _ F ih =>
  subst hF
  by_cases hx : ∀ i, l i x = 0
  · refine ⟨0, fun _ => le_rfl, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp [h0 x hx]
  push Not at hx
  let τ : SphereCell l := ⟨faceOf (centralForms l) x, fun h => by
    obtain ⟨i, hi⟩ := hx
    exact hi (sign_eq_zero_iff.1 (congrFun h i))⟩
  have hs : ∀ i, SignType.sign (l i (p τ)) = SignType.sign (l i x) := fun i =>
    congrFun (congrArg Face.signs (hp τ)) i
  have hpos : ∀ i, l i x ≠ 0 → 0 < l i x / l i (p τ) := fun i hi => by
    rw [← sign_eq_one_iff, div_eq_mul_inv, sign_mul]
    have h1 : l i (p τ) ≠ 0 := fun h => hi (sign_eq_zero_iff.1 (by rw [← hs, h, sign_zero]))
    rcases lt_or_gt_of_ne h1 with h2 | h2
    · have h3 : l i x < 0 := by rwa [← sign_eq_neg_one_iff, ← hs, sign_eq_neg_one_iff]
      rw [sign_neg h3, sign_neg (inv_lt_zero.2 h2)]
      rfl
    · have h3 : 0 < l i x := by rwa [← sign_eq_one_iff, ← hs, sign_eq_one_iff]
      rw [sign_pos h3, sign_pos (inv_pos.2 h2), one_mul]
  obtain ⟨j, hj, hmin⟩ := Set.exists_min_image {i | l i x ≠ 0} (fun i => l i x / l i (p τ))
    (Set.toFinite _) hx
  set r := l j x / l j (p τ) with hr
  have hr0 : 0 < r := hpos j hj
  have hpτ : ∀ i, l i x ≠ 0 → l i (p τ) ≠ 0 := fun i hi h => by
    have := hpos i hi
    rw [h, div_zero] at this
    exact this.false
  have hval : ∀ i, l i x ≠ 0 → l i (x - r • p τ) = l i (p τ) * (l i x / l i (p τ) - r) :=
    fun i hi => by
      have := hpτ i hi
      rw [map_sub, map_smul, smul_eq_mul]
      field_simp
  have hlt : faceOf (centralForms l) (x - r • p τ) < faceOf (centralForms l) x := by
    refine lt_of_le_of_ne (fun i hi => ?_) fun h => ?_
    · change SignType.sign (l i (x - r • p τ)) ≠ 0 at hi
      change SignType.sign (l i (x - r • p τ)) = SignType.sign (l i x)
      by_cases h1 : l i x = 0
      · have h2 : l i (p τ) = 0 := sign_eq_zero_iff.1 (by rw [hs, h1, sign_zero])
        rw [map_sub, map_smul, h1, h2, smul_zero, sub_zero, sign_zero] at hi
        exact absurd rfl hi
      · rw [hval i h1, sign_mul] at hi ⊢
        have h2 : 0 < l i x / l i (p τ) - r :=
          (sub_nonneg.2 (hmin i h1)).lt_of_ne' fun h => hi (by rw [h, sign_zero, mul_zero])
        rw [sign_pos h2, mul_one, hs]
    · have h1 : SignType.sign (l j (x - r • p τ)) = SignType.sign (l j x) :=
        congrFun (congrArg Face.signs h) j
      rw [hval j hj, sub_self, mul_zero, sign_zero, eq_comm, sign_eq_zero_iff] at h1
      exact hj h1
  obtain ⟨c, hc, hch, hle, hsum⟩ := ih _ hlt (x - r • p τ) rfl
  have hcτ : c τ = 0 := by
    by_contra h
    exact (hle τ h).not_gt hlt
  have hval' : ∀ σ, (c + Pi.single τ r : SphereCell l → K) σ = if σ = τ then r else c σ :=
    fun σ => by
      by_cases hσ : σ = τ
      · subst hσ
        simp [hcτ]
      · simp [hσ]
  refine ⟨c + Pi.single τ r, fun σ => ?_, ?_, fun σ hσ => ?_, ?_⟩
  · rw [hval']
    split_ifs
    exacts [hr0.le, hc σ]
  · refine (hch.insert (a := τ) fun σ hσ _ => Or.inr ((hle σ hσ).trans hlt.le)).mono fun σ hσ => ?_
    rw [mem_ofPred_eq, hval'] at hσ
    split_ifs at hσ with h1
    exacts [Or.inl h1, Or.inr hσ]
  · rw [hval'] at hσ
    split_ifs at hσ with h1
    · exact h1 ▸ le_refl τ.1
    · exact (hle σ hσ).trans hlt.le
  · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hsum]
    rw [Finset.sum_eq_single τ (fun σ _ hσ => by simp [hσ]) (by simp)]
    simp

end

theorem faceOf_smul {r : K} (hr : 0 < r) (x : V) :
    faceOf (centralForms l) (r • x) = faceOf (centralForms l) x := by
  refine Face.ext (funext fun i => ?_)
  change SignType.sign (l i (r • x)) = SignType.sign (l i x)
  rw [map_smul, smul_eq_mul, sign_mul, sign_pos hr, one_mul]

end Combinations

section Sphere

variable {ι V : Type*} [Finite ι] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {l : ι → V →ₗ[ℝ] ℝ}

/-- **The faces of an essential central arrangement decompose the unit sphere**: the order complex
of the poset of the faces other than the origin is homeomorphic to the unit sphere. A point is
mapped into the open cell of the greatest element of its carrier, and into the closed cell of `σ` if
and only if all elements of its carrier are below `σ`. -/
theorem exists_homeomorph_sphere (h0 : ∀ x, (∀ i, l i x = 0) → x = 0) :
    ∃ e : (orderComplex (SphereCell l)).Realization ≃ₜ sphere (0 : V) 1, ∀ x σ,
      ((e x : V) ∈ faceSet (centralForms l) σ.1.signs ↔ IsGreatest (x.1.support : Set _) σ) ∧
      ((e x : V) ∈ closure (faceSet (centralForms l) σ.1.signs) ↔ ∀ τ ∈ x.1.support, τ ≤ σ) := by
  classical
  have := Fintype.ofFinite (SphereCell l)
  choose p hp using fun σ : SphereCell l => exists_faceOf_eq σ.1
  let X := (orderComplex (SphereCell l)).Realization
  have hsupp : ∀ x : X, {σ | x.1 σ ≠ 0} = (x.1.support : Set (SphereCell l)) := fun x => by
    ext σ
    simp
  have hchain : ∀ x : X, IsChain (· ≤ ·) {σ | x.1 σ ≠ 0} := fun x => by
    rw [hsupp]
    exact (mem_orderComplex_iff.1 (AbstractSimplicialComplex.support_mem _ x)).2
  have hsum1 : ∀ x : X, ∑ σ, x.1 σ = 1 := fun x => by
    rw [← AbstractSimplicialComplex.Realization.sum_eq_one _ x,
      Finsupp.sum_fintype _ _ fun _ => rfl]
  have hnn : ∀ (x : X) σ, 0 ≤ x.1 σ := fun x σ =>
    AbstractSimplicialComplex.Realization.nonneg _ x σ
  have hne : ∀ x : X, (x.1 : SphereCell l → ℝ) ≠ 0 := fun x h => by
    have := hsum1 x
    simp [h] at this
  let S : X → V := fun x => ∑ σ, x.1 σ • p σ
  have hS0 : ∀ x, S x ≠ 0 := fun x => sum_ne_zero_of_isChain hp (hnn x) (hchain x) (hne x)
  have hScont : Continuous S := continuous_finsetSum _ fun σ _ =>
    ((continuous_apply σ).comp (AbstractSimplicialComplex.continuous_realization_coe _)).smul
      continuous_const
  let Ψ : X → sphere (0 : V) 1 := fun x => ⟨‖S x‖⁻¹ • S x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hS0 x))]⟩
  have hΨ : Continuous Ψ :=
    ((hScont.norm.inv₀ fun x => norm_ne_zero_iff.2 (hS0 x)).smul hScont).subtype_mk _
  have hinj : Function.Injective Ψ := by
    intro x y hxy
    have h1 : ‖S x‖⁻¹ • S x = ‖S y‖⁻¹ • S y := congrArg Subtype.val hxy
    set r := ‖S x‖ * ‖S y‖⁻¹
    have hr : 0 < r := mul_pos (norm_pos_iff.2 (hS0 x)) (inv_pos.2 (norm_pos_iff.2 (hS0 y)))
    have h2 : S x = ∑ σ, (r * y.1 σ) • p σ := by
      simp only [mul_smul, ← Finset.smul_sum]
      change S x = (‖S x‖ * ‖S y‖⁻¹) • S y
      rw [mul_smul, ← h1, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hS0 x)), one_smul]
    have h3 : (x.1 : SphereCell l → ℝ) = fun σ => r * y.1 σ := by
      refine eq_of_sum_eq hp (hnn x) (hchain x) (fun σ => mul_nonneg hr.le (hnn y σ)) ?_ h2
      exact (hchain y).mono fun σ (hσ : r * y.1 σ ≠ 0) => right_ne_zero_of_mul hσ
    have h4 : r = 1 := by
      have h5 := hsum1 x
      rwa [h3, ← Finset.mul_sum, hsum1 y, mul_one] at h5
    refine Subtype.ext (Finsupp.ext fun σ => ?_)
    rw [h3, h4]
    exact one_mul _
  have hsurj : Function.Surjective Ψ := by
    rintro ⟨v, hv⟩
    rw [mem_sphere_zero_iff_norm] at hv
    obtain ⟨c, hc, hch, -, hsum⟩ := exists_sum_eq h0 hp v
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at hsum
      rw [← hsum, norm_zero] at hv
      exact zero_ne_one hv
    set t := ∑ σ, c σ with ht
    obtain ⟨τ, hτ, -⟩ := exists_greatest_of_isChain hch hc0
    have ht0 : 0 < t := Finset.sum_pos' (fun σ _ => hc σ) ⟨τ, Finset.mem_univ _,
      (hc τ).lt_of_ne' hτ⟩
    let y : SphereCell l →₀ ℝ := Finsupp.equivFunOnFinite.symm fun σ => t⁻¹ * c σ
    have hy : ∀ σ, y σ = t⁻¹ * c σ := fun _ => rfl
    have hy0 : ∀ σ, y σ ≠ 0 ↔ c σ ≠ 0 := fun σ => by
      rw [hy, mul_ne_zero_iff]
      exact and_iff_right (inv_ne_zero ht0.ne')
    have hmem : y.support ∈ orderComplex (SphereCell l) := by
      rw [mem_orderComplex_iff]
      refine ⟨⟨τ, Finsupp.mem_support_iff.2 ((hy0 τ).2 hτ)⟩, hch.mono fun σ hσ => ?_⟩
      exact (hy0 σ).1 (Finsupp.mem_support_iff.1 (Finset.mem_coe.1 hσ))
    let x : X := Nerve.realizationMk y y.support hmem
      (fun σ => mul_nonneg (inv_pos.2 ht0).le (hc σ)) (by
        rw [Finsupp.sum_fintype _ _ fun _ => rfl]
        simp only [hy, ← Finset.mul_sum]
        exact inv_mul_cancel₀ ht0.ne') subset_rfl
    have hSx : S x = t⁻¹ • v := by
      rw [← hsum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun σ _ => mul_smul _ _ _
    refine ⟨x, Subtype.ext ?_⟩
    change ‖S x‖⁻¹ • S x = v
    rw [hSx, norm_smul, hv, mul_one, norm_inv, inv_inv, Real.norm_of_nonneg ht0.le, smul_smul,
      mul_inv_cancel₀ ht0.ne', one_smul]
  have : CompactSpace X :=
    AbstractSimplicialComplex.compactSpace_realization_of_finite_faces _ (Set.toFinite _)
  let e := hΨ.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Ψ ⟨hinj, hsurj⟩)
  have hface : ∀ x τ, x.1 τ ≠ 0 → (∀ σ, x.1 σ ≠ 0 → σ ≤ τ) →
      faceOf (centralForms l) (e x : V) = τ.1 := fun x τ hτ h => by
    change faceOf (centralForms l) (‖S x‖⁻¹ • S x) = τ.1
    rw [faceOf_smul (inv_pos.2 (norm_pos_iff.2 (hS0 x)))]
    exact faceOf_sum hp (hnn x) hτ h
  refine ⟨e, fun x σ => ?_⟩
  obtain ⟨τ, hτ, h⟩ := exists_greatest_of_isChain (hchain x) (hne x)
  have hF := hface x τ hτ h
  constructor
  · constructor
    · intro hx
      have h1 : τ = σ := Subtype.ext (hF.symm.trans (Face.ext hx))
      subst h1
      exact ⟨Finset.mem_coe.2 (Finsupp.mem_support_iff.2 hτ), fun ρ hρ =>
        h ρ (Finsupp.mem_support_iff.1 (Finset.mem_coe.1 hρ))⟩
    · rintro ⟨h1, h2⟩
      have h3 : τ = σ := le_antisymm (h2 (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 hτ)))
        (h σ (Finsupp.mem_support_iff.1 (Finset.mem_coe.1 h1)))
      subst h3
      exact congrArg Face.signs hF
  · rw [closure_faceSet, mem_ofPred_eq, hF]
    exact ⟨fun h1 ρ hρ => (h ρ (Finsupp.mem_support_iff.1 hρ)).trans h1,
      fun h1 => h1 τ (Finsupp.mem_support_iff.2 hτ)⟩

end Sphere

end TopComb.AffineArrangement
