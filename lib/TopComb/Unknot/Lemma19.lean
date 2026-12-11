module

public import TopComb.Unknot.Glue
public import TopComb.Unknot.ConeBall
public import TopComb.Unknot.ExpansionTools

@[expose] public section

/-!
# Zeeman's Lemma 19: gluing two standard ball pairs along a common face

This file proves Lemma 19 of Zeeman's *Seminar on combinatorial topology*, Ch. IV, in the
cross-polytope model of `TopComb.Unknot.Pair` (A5(b) of the gluing statements): two
standard `(q, n)` ball pairs that meet exactly in a common face `F` form a standard pair, provided
the face and the two complementary faces are standard `(q−1, n−1)` pairs.

## Main results

* `TopComb.Lemma19.exists_extend_hemisphere`: a PL homeomorphism of the lower hemisphere pair of the
  model sphere extends to a PL homeomorphism of the model ball pair (cone it over the upper
  hemisphere, glue, then the Alexander trick A3).
* `TopComb.Lemma19.exists_plEquiv_double`: the model ball glued to its image under the fold `W`
  (an involution that fixes the lower hemisphere and swaps the model ball with the region below it)
  is a gauge body, hence PL homeomorphic to the model ball, preserving coordinate subspaces.
* **Lemma 19** `TopComb.IsStdBallPair.union_of_face`.

## Route

* A5(b) (`TopComb.IsStdBallPair.exists_face`) gives charts `eᵢ : crossBall ≅ Bᵢ` carrying the lower
  hemisphere `H₋` onto `F`.
* The face map `g = e₂⁻¹ ∘ e₁ : H₋ ≅ H₋` extends to `G : crossBall ≅ crossBall`, so `e₂ ∘ G` agrees
  with `e₁` on `H₋`.
* With `σ(x) = ∑_{i ≥ 1} |xᵢ|`, the fold `W x = x − (2x₀ + 2(1 − σ x)) e₀` is a PL involution that
  fixes `H₋ = {x₀ = σ − 1, σ ≤ 1}` pointwise and maps `crossBall = {|x₀| ≤ 1 − σ}` onto
  `{3σ − 3 ≤ x₀ ≤ σ − 1}`. The union is the gauge body `{max (x₀ + σ) (σ − x₀/3) ≤ 1}`.
* Glue `e₁` on `crossBall` with `e₂ ∘ G ∘ W` on `W(crossBall)` (`TopComb.PLEquiv.exists_union`).

## References

* E. C. Zeeman, *Seminar on combinatorial topology*, IHES (1963), Ch. IV, Lemmas 18, 19.
-/

noncomputable section

open Set TauCeti

namespace TopComb

namespace Lemma19

variable {m : ℕ}

/-! ### Hemispheres -/

theorem hemisphere_subset_crossBall {s : ℝ} : hemisphere (m + 1) s ⊆ crossBall (m + 2) :=
  fun _ hx => crossSphere_subset_crossBall hx.1

/-- The hemispheres of the model sphere are PL balls with boundary the equator. -/
theorem isPLBall_hemisphere {s : ℝ} (hs : |s| = 1) : IsPLBallE (m + 1) (hemisphere (m + 1) s) := by
  obtain ⟨Ψ, -, -, -⟩ := exists_plEquiv_hemisphere (m := m) (n := 0) (Nat.zero_le _) hs
  exact (isPLBall_crossBall (m + 1)).of_plEquiv Ψ

theorem isCompactPolyhedron_hemisphere {s : ℝ} (hs : |s| = 1) :
    IsCompactPolyhedron (hemisphere (m + 1) s) := by
  obtain ⟨Ψ, -, -, -⟩ := exists_plEquiv_hemisphere (m := m) (n := 0) (Nat.zero_le _) hs
  exact Ψ.isCompactPolyhedron (isCompactPolyhedron_crossBall _)

theorem plBoundary_hemisphere {s : ℝ} (hs : |s| = 1) :
    plBoundary (m + 1) (hemisphere (m + 1) s) = equator (m + 1) := by
  obtain ⟨Ψ, -, hΨe, -⟩ := exists_plEquiv_hemisphere (m := m) (n := 0) (Nat.zero_le _) hs
  rw [Ψ.plBoundary_target (isPLBall_crossBall (m + 1)), plBoundary_crossBall]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hΨe x).2 hx
  · intro hy
    have hyH : y ∈ hemisphere (m + 1) s := equator_subset_hemisphere s hy
    refine ⟨Ψ.toHomeomorph.symm ⟨y, hyH⟩, ?_, by simp⟩
    rw [← hΨe]
    simpa using hy

theorem isPLSphere_equator : IsPLSphere m (equator (m + 1)) :=
  (isPLSphere_crossSphere m).of_plEquiv (plEquivEquator (m + 1))

/-- A point of the cone from `e₀` lies in `coordSub (m+2) n` (`n ≥ 1`) iff it is the apex or its
base point does. -/
theorem cone_mem_coordSub_iff {n : ℕ} (hn : 1 ≤ n) (y : Fin (m + 2) → ℝ) (t : ℝ) :
    t • y + (1 - t) • ((1 : ℝ) • Pi.single 0 1 : Fin (m + 2) → ℝ) ∈ coordSub (m + 2) n ↔
      t = 0 ∨ y ∈ coordSub (m + 2) n := by
  have hi : ∀ i : Fin (m + 2), n ≤ (i : ℕ) →
      (t • y + (1 - t) • ((1 : ℝ) • Pi.single 0 1 : Fin (m + 2) → ℝ)) i = t * y i := fun i hi => by
    have : i ≠ 0 := fun h => by subst h; simp at hi; omega
    simp [this]
  constructor
  · intro h
    by_cases ht0 : t = 0
    · exact Or.inl ht0
    · exact Or.inr fun i hi' => by
        have := h i hi'
        rw [hi i hi'] at this
        exact (mul_eq_zero.1 this).resolve_left ht0
  · rintro (rfl | h) i hi'
    · rw [hi i hi', zero_mul]
    · rw [hi i hi', h i hi', mul_zero]

/-- **Extension from the lower hemisphere.** A PL homeomorphism `g` of the lower hemisphere `H₋`
of the model sphere preserving `coordSub (m+2) n` (`1 ≤ n ≤ m + 2`) extends to a PL homeomorphism
of the model ball preserving `coordSub (m+2) n`. -/
theorem exists_extend_hemisphere {n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m + 2)
    (g : PLEquiv (hemisphere (m + 1) (-1)) (hemisphere (m + 1) (-1)))
    (hg : g.MapsPair (coordSub (m + 2) n) (coordSub (m + 2) n)) :
    ∃ G : PLEquiv (crossBall (m + 2)) (crossBall (m + 2)),
      G.MapsPair (coordSub (m + 2) n) (coordSub (m + 2) n) ∧
      ∀ y (hy : y ∈ hemisphere (m + 1) (-1)),
        (G.toHomeomorph ⟨y, hemisphere_subset_crossBall hy⟩ : Fin (m + 2) → ℝ) =
          g.toHomeomorph ⟨y, hy⟩ := by
  have hsm : |(-1 : ℝ)| = 1 := by simp
  have hsp : |(1 : ℝ)| = 1 := by simp
  have hB := isPLBall_hemisphere (m := m) hsm
  -- `g` preserves the equator
  have hgE : g.MapsPair (equator (m + 1)) (equator (m + 1)) := fun x => by
    rw [← plBoundary_hemisphere (m := m) hsm, g.image_plBoundary hB]
  let gE := g.restrictPair (equator_subset_hemisphere _) (equator_subset_hemisphere _) hgE
  have hgE_apply : ∀ x : equator (m + 1), (gE.toHomeomorph x : Fin (m + 2) → ℝ) =
      g.toHomeomorph ⟨x, equator_subset_hemisphere _ x.2⟩ := PLEquiv.restrictPair_apply _ _ _ _
  -- cone `gE` over the upper hemisphere
  have ha : IsConeInjective ((1 : ℝ) • Pi.single 0 1 : Fin (m + 2) → ℝ) (equator (m + 1)) :=
    isConeInjective_hemisphere one_ne_zero
  obtain ⟨Φ, hΦ⟩ := gE.exists_coneExtension isPLSphere_equator ha ha
  have hcone : coneSet ((1 : ℝ) • Pi.single 0 1) (equator (m + 1)) = hemisphere (m + 1) 1 :=
    coneSet_hemisphere (Nat.succ_pos m) hsp
  let Φ' := Φ.cast hcone hcone
  have hΦ' : ∀ y (hy : y ∈ equator (m + 1)), ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ hx : t • y + (1 - t) • ((1 : ℝ) • Pi.single 0 1 : Fin (m + 2) → ℝ) ∈ hemisphere (m + 1) 1,
        (Φ'.toHomeomorph ⟨_, hx⟩ : Fin (m + 2) → ℝ) =
          t • (gE.toHomeomorph ⟨y, hy⟩ : Fin (m + 2) → ℝ) +
            (1 - t) • ((1 : ℝ) • Pi.single 0 1 : Fin (m + 2) → ℝ) := fun y hy t ht hx => by
    rw [PLEquiv.cast_apply]
    exact hΦ y hy t ht _
  -- on the equator, `Φ'` is `g`
  have hΦE : ∀ x (h₁ : x ∈ hemisphere (m + 1) 1) (h₂ : x ∈ hemisphere (m + 1) (-1)),
      (Φ'.toHomeomorph ⟨x, h₁⟩ : Fin (m + 2) → ℝ) = g.toHomeomorph ⟨x, h₂⟩ := fun x h₁ h₂ => by
    have hxE : x ∈ equator (m + 1) := by
      rw [← hemisphere_inter_hemisphere]
      exact ⟨h₁, h₂⟩
    have h1 : (1 : ℝ) • x + ((1 : ℝ) - 1) • ((1 : ℝ) • Pi.single 0 1 : Fin (m + 2) → ℝ) = x := by simp
    have hx1 : (1 : ℝ) • x + ((1 : ℝ) - 1) • ((1 : ℝ) • Pi.single 0 1 : Fin (m + 2) → ℝ) ∈
        hemisphere (m + 1) 1 := by rw [h1]; exact h₁
    rw [show (⟨x, h₁⟩ : hemisphere (m + 1) 1) = ⟨_, hx1⟩ from Subtype.ext h1.symm,
      hΦ' x hxE 1 ⟨zero_le_one, le_rfl⟩ hx1]
    simp only [one_smul, sub_self, zero_smul, add_zero]
    rw [hgE_apply]
  have hPm := isCompactPolyhedron_hemisphere (m := m) hsm
  have hPp := isCompactPolyhedron_hemisphere (m := m) hsp
  obtain ⟨h, hh₁, hh₂⟩ := PLEquiv.exists_union hPm hPp g Φ' (fun x h₂ h₁ => (hΦE x h₁ h₂).symm)
    (fun y hy => by
      have hyE : y ∈ equator (m + 1) := by rw [← hemisphere_inter_hemisphere, inter_comm]; exact hy
      let x := gE.toHomeomorph.symm ⟨y, hyE⟩
      refine ⟨x, equator_subset_hemisphere _ x.2, equator_subset_hemisphere _ x.2, ?_⟩
      rw [← hgE_apply]
      simp [x])
  have hU : hemisphere (m + 1) (-1) ∪ hemisphere (m + 1) 1 = crossSphere (m + 2) := by
    rw [union_comm]; exact hemisphere_union_hemisphere (m + 1)
  let h' := h.cast hU hU
  have hxU : ∀ x ∈ crossSphere (m + 2), x ∈ hemisphere (m + 1) (-1) ∪ hemisphere (m + 1) 1 :=
    fun x hx => by rw [hU]; exact hx
  have hh' : ∀ x : crossSphere (m + 2), (h'.toHomeomorph x : Fin (m + 2) → ℝ) =
      h.toHomeomorph ⟨x, hxU x x.2⟩ := fun x => PLEquiv.cast_apply _ _ _ _
  -- `h'` preserves `coordSub`
  have hpair : h'.MapsPair (coordSub (m + 2) n) (coordSub (m + 2) n) := fun x => by
    rw [hh']
    have hx2 : (x : Fin (m + 2) → ℝ) ∈ hemisphere (m + 1) (-1) ∪ hemisphere (m + 1) 1 := by
      rw [hU]; exact x.2
    rcases hx2 with hx | hx
    · rw [show (⟨x, hxU x x.2⟩ : (hemisphere (m + 1) (-1) ∪ hemisphere (m + 1) 1 :
        Set (Fin (m + 2) → ℝ))) = ⟨x, Or.inl hx⟩ from rfl, hh₁ x hx]
      exact hg ⟨x, hx⟩
    · rw [show (⟨x, hxU x x.2⟩ : (hemisphere (m + 1) (-1) ∪ hemisphere (m + 1) 1 :
        Set (Fin (m + 2) → ℝ))) = ⟨x, Or.inr hx⟩ from rfl, hh₂ x hx]
      have hxc : (x : Fin (m + 2) → ℝ) ∈ coneSet ((1 : ℝ) • Pi.single 0 1) (equator (m + 1)) := by
        rw [hcone]; exact hx
      obtain ⟨y, hy, t, ht, hxy⟩ := hxc
      have hx' : t • y + (1 - t) • ((1 : ℝ) • Pi.single 0 1 : Fin (m + 2) → ℝ) ∈
          hemisphere (m + 1) 1 := by rw [← hxy]; exact hx
      rw [show (⟨x, hx⟩ : hemisphere (m + 1) 1) = ⟨_, hx'⟩ from Subtype.ext hxy, hΦ' y hy t ht hx',
        cone_mem_coordSub_iff hn, hxy, cone_mem_coordSub_iff hn, hgE_apply]
      exact or_congr_right (hg ⟨y, equator_subset_hemisphere _ hy⟩)
  obtain ⟨H, hH, hHb⟩ := exists_extend_crossSphere (m := m + 1) hnm h' hpair
  refine ⟨H, hH, fun y hy => ?_⟩
  rw [hHb y hy.1, hh']
  exact hh₁ y hy

/-! ### The fold and the double of the model ball -/

/-- The side norm `σ x = ∑_{i ≥ 1} |xᵢ|`. -/
def sideNorm (x : Fin (m + 2) → ℝ) : ℝ := ∑ i : Fin (m + 1), |x i.succ|

theorem l1Norm_eq_sideNorm (x : Fin (m + 2) → ℝ) : l1Norm x = |x 0| + sideNorm x :=
  l1Norm_succ x

theorem sideNorm_nonneg (x : Fin (m + 2) → ℝ) : 0 ≤ sideNorm x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem sideNorm_smul (t : ℝ) (x : Fin (m + 2) → ℝ) (ht : 0 ≤ t) :
    sideNorm (t • x) = t * sideNorm x := by
  simp [sideNorm, abs_mul, abs_of_nonneg ht, Finset.mul_sum]

theorem isPLOn_sideNorm (s : Set (Fin (m + 2) → ℝ)) : TauCeti.IsPLOn (sideNorm (m := m)) s :=
  ((isPLOn_l1Norm univ).comp (isPLOn_continuousAffineMap (dropZero (m + 1)).toContinuousAffineMap s)
    fun _ _ => mem_univ _).congr fun _ _ => rfl

/-- `x + c e₀` in coordinates. -/
theorem add_smul_single_zero (x : Fin (m + 2) → ℝ) (c : ℝ) :
    x + c • (Pi.single 0 1 : Fin (m + 2) → ℝ) = Fin.cons (x 0 + c) (fun i => x i.succ) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simp [Fin.succ_ne_zero]

theorem sideNorm_add_smul (x : Fin (m + 2) → ℝ) (c : ℝ) :
    sideNorm (x + c • (Pi.single 0 1 : Fin (m + 2) → ℝ)) = sideNorm x := by
  simp [sideNorm, Fin.succ_ne_zero]

/-- The **fold** `W x = x − (2 x₀ + 2 (1 − σ x)) e₀`: a PL involution fixing the lower hemisphere
`{x₀ = σ − 1}` and changing only the coordinate `x₀`. -/
def fold (x : Fin (m + 2) → ℝ) : Fin (m + 2) → ℝ :=
  x + (-(2 * x 0 + 2 * (1 - sideNorm x))) • (Pi.single 0 1 : Fin (m + 2) → ℝ)

theorem fold_apply_zero (x : Fin (m + 2) → ℝ) : fold x 0 = -x 0 - 2 + 2 * sideNorm x := by
  simp [fold]; ring

theorem fold_apply_succ (x : Fin (m + 2) → ℝ) (i : Fin (m + 1)) : fold x i.succ = x i.succ := by
  simp [fold, Fin.succ_ne_zero]

theorem fold_apply_ne (x : Fin (m + 2) → ℝ) {i : Fin (m + 2)} (hi : i ≠ 0) : fold x i = x i := by
  simp [fold, hi]

theorem sideNorm_fold (x : Fin (m + 2) → ℝ) : sideNorm (fold x) = sideNorm x :=
  sideNorm_add_smul _ _

theorem fold_fold (x : Fin (m + 2) → ℝ) : fold (fold x) = x := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [fold_apply_zero, sideNorm_fold, fold_apply_zero]; ring
  · rw [fold_apply_succ, fold_apply_succ]

theorem fold_eq_self {x : Fin (m + 2) → ℝ} (hx : x 0 = sideNorm x - 1) : fold x = x := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [fold_apply_zero, hx]; ring
  · rw [fold_apply_succ]

theorem isPLOn_fold (s : Set (Fin (m + 2) → ℝ)) : TauCeti.IsPLOn (fold (m := m)) s := by
  have hc : TauCeti.IsPLOn (fun x : Fin (m + 2) → ℝ => -(2 * x 0 + 2 * (1 - sideNorm x))) s := by
    have h0 : TauCeti.IsPLOn (fun x : Fin (m + 2) → ℝ => x 0) s :=
      isPLOn_continuousAffineMap (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (m + 2) => ℝ) 0).toContinuousAffineMap s
    have h1 : TauCeti.IsPLOn (fun x : Fin (m + 2) → ℝ => (1 : ℝ)) s :=
      isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ _ (1 : ℝ)) s
    refine (isPLOn_neg (isPLOn_add (isPLOn_const_mul h0 2) (isPLOn_const_mul
      (isPLOn_add h1 (isPLOn_neg (isPLOn_sideNorm s))) 2))).congr fun x _ => ?_
    simp only [sub_eq_add_neg]
  let A : ((Fin (m + 2) → ℝ) × ℝ) →L[ℝ] (Fin (m + 2) → ℝ) :=
    ContinuousLinearMap.fst ℝ _ ℝ +
      (ContinuousLinearMap.snd ℝ (Fin (m + 2) → ℝ) ℝ).smulRight (Pi.single 0 1)
  exact ((isPLOn_continuousAffineMap A.toContinuousAffineMap univ).comp
    ((isPLOn_id s).prodMk hc) fun _ _ => mem_univ _).congr fun x _ => by simp [A, fold]

theorem fold_mem_coordSub_iff {n : ℕ} (hn : 1 ≤ n) (x : Fin (m + 2) → ℝ) :
    fold x ∈ coordSub (m + 2) n ↔ x ∈ coordSub (m + 2) n := by
  have : ∀ i : Fin (m + 2), n ≤ (i : ℕ) → fold x i = x i := fun i hi =>
    fold_apply_ne x fun h => by subst h; simp at hi; omega
  exact ⟨fun h i hi => (this i hi) ▸ h i hi, fun h i hi => (this i hi).symm ▸ h i hi⟩

theorem mem_crossBall_iff_side {x : Fin (m + 2) → ℝ} :
    x ∈ crossBall (m + 2) ↔ |x 0| ≤ 1 - sideNorm x := by
  rw [mem_crossBall, l1Norm_eq_sideNorm]; constructor <;> intro h <;> linarith

/-- The image of the model ball under the fold. -/
theorem mem_image_fold_iff {x : Fin (m + 2) → ℝ} :
    x ∈ fold '' crossBall (m + 2) ↔ 3 * sideNorm x - 3 ≤ x 0 ∧ x 0 ≤ sideNorm x - 1 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_crossBall_iff_side, abs_le] at hy
    rw [fold_apply_zero, sideNorm_fold]
    constructor <;> linarith [hy.1, hy.2]
  · rintro ⟨h1, h2⟩
    refine ⟨fold x, ?_, fold_fold x⟩
    rw [mem_crossBall_iff_side, abs_le, fold_apply_zero, sideNorm_fold]
    constructor <;> linarith

theorem crossBall_inter_image_fold :
    crossBall (m + 2) ∩ fold '' crossBall (m + 2) = hemisphere (m + 1) (-1) := by
  ext x
  rw [mem_inter_iff, mem_image_fold_iff, mem_crossBall_iff_side]
  simp only [hemisphere, mem_inter_iff, mem_crossSphere, l1Norm_eq_sideNorm, mem_ofPred_eq,
    neg_one_mul, neg_nonneg]
  have hσ := sideNorm_nonneg x
  constructor
  · rintro ⟨h, -, h2⟩
    rw [abs_le] at h
    have : x 0 ≤ 0 := by linarith
    rw [abs_of_nonpos this]
    exact ⟨by linarith, this⟩
  · rintro ⟨h, h0⟩
    rw [abs_of_nonpos h0] at h
    rw [abs_of_nonpos h0]
    refine ⟨by linarith, by linarith, by linarith⟩

theorem hemisphere_subset_image_fold : hemisphere (m + 1) (-1) ⊆ fold '' crossBall (m + 2) := by
  rw [← crossBall_inter_image_fold]; exact inter_subset_right

/-- The gauge of the double `crossBall ∪ fold crossBall`. -/
def doubleGauge (x : Fin (m + 2) → ℝ) : ℝ := max (x 0 + sideNorm x) (sideNorm x - x 0 / 3)

theorem doubleGauge_le_one_iff (x : Fin (m + 2) → ℝ) :
    doubleGauge x ≤ 1 ↔ x ∈ crossBall (m + 2) ∪ fold '' crossBall (m + 2) := by
  rw [doubleGauge, max_le_iff, mem_union, mem_image_fold_iff, mem_crossBall_iff_side, abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases h : sideNorm x - 1 ≤ x 0
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have := sideNorm_nonneg x
      constructor <;> linarith
    · constructor <;> linarith

theorem isPLOn_doubleGauge : TauCeti.IsPLOn (doubleGauge (m := m)) univ := by
  have h0 : TauCeti.IsPLOn (fun x : Fin (m + 2) → ℝ => x 0) univ :=
    isPLOn_continuousAffineMap (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (m + 2) => ℝ) 0).toContinuousAffineMap univ
  refine (isPLOn_max (isPLOn_add h0 (isPLOn_sideNorm univ))
    (isPLOn_add (isPLOn_sideNorm univ) (isPLOn_const_mul (isPLOn_neg h0) (1 / 3)))).congr
    fun x _ => ?_
  simp only [doubleGauge]
  congr 1
  ring

theorem doubleGauge_smul (t : ℝ) (x : Fin (m + 2) → ℝ) (ht : 0 ≤ t) :
    doubleGauge (t • x) = t * doubleGauge x := by
  simp only [doubleGauge, sideNorm_smul t x ht, Pi.smul_apply, smul_eq_mul]
  rw [mul_max_of_nonneg _ _ ht]
  congr 1 <;> ring

theorem doubleGauge_pos (x : Fin (m + 2) → ℝ) (hx : x ≠ 0) : 0 < doubleGauge x := by
  by_contra h
  push Not at h
  have h1 : x 0 + sideNorm x ≤ 0 := (le_max_left _ _).trans h
  have h2 : sideNorm x - x 0 / 3 ≤ 0 := (le_max_right _ _).trans h
  have hσ := sideNorm_nonneg x
  have hx0 : x 0 = 0 := by linarith
  have hs0 : sideNorm x = 0 := by linarith
  apply hx
  have hl : l1Norm x = 0 := by rw [l1Norm_eq_sideNorm, hx0, hs0]; simp
  exact l1Norm_eq_zero_iff.1 hl

/-- **The double of the model ball.** `crossBall ∪ fold crossBall` is PL homeomorphic to the model
ball, preserving every coordinate subspace. -/
theorem exists_plEquiv_double :
    ∃ T : PLEquiv (crossBall (m + 2)) (crossBall (m + 2) ∪ fold '' crossBall (m + 2)),
      ∀ n, T.MapsPair (coordSub (m + 2) n) (coordSub (m + 2) n) := by
  obtain ⟨T, T', hT, hT', hTm, hT'm, hT'T, hTT', -, hTL⟩ := exists_plGaugeChart
    (isPLOn_l1Norm (q := m + 2) univ) isPLOn_doubleGauge
    (fun t x ht => by rw [l1Norm_smul, abs_of_nonneg ht])
    (fun t x ht => doubleGauge_smul t x ht)
    (fun x hx => lt_of_le_of_ne (l1Norm_nonneg x) (Ne.symm (mt l1Norm_eq_zero_iff.1 hx)))
    doubleGauge_pos
  have hset : {x : Fin (m + 2) → ℝ | doubleGauge x ≤ 1} =
      crossBall (m + 2) ∪ fold '' crossBall (m + 2) := by
    ext x; exact doubleGauge_le_one_iff x
  let e := PLEquiv.ofInverse (X := crossBall (m + 2))
    (Y := {x : Fin (m + 2) → ℝ | doubleGauge x ≤ 1}) T T' hT hT' hTm hT'm hT'T hTT'
  refine ⟨e.cast rfl hset, fun n x => ?_⟩
  rw [PLEquiv.cast_apply]
  exact hTL n x x.2

/-- The fold as a PL homeomorphism of the model ball onto its image. -/
def foldEquiv (m : ℕ) : PLEquiv (crossBall (m + 2)) (fold '' crossBall (m + 2)) :=
  PLEquiv.ofInjOn' (isCompactPolyhedron_crossBall _) (isPLOn_fold _)
    (fun x _ y _ h => by rw [← fold_fold x, h, fold_fold]) rfl

theorem fold_mem_crossBall {x : Fin (m + 2) → ℝ} (hx : x ∈ fold '' crossBall (m + 2)) :
    fold x ∈ crossBall (m + 2) := by
  obtain ⟨y, hy, rfl⟩ := hx
  rwa [fold_fold]

theorem foldEquiv_apply (x : crossBall (m + 2)) :
    ((foldEquiv m).toHomeomorph x : Fin (m + 2) → ℝ) = fold x :=
  PLEquiv.ofInjOn'_apply _ _ _ _ _

end Lemma19

open Lemma19

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Lemma 19** (Zeeman, Seminar Ch. IV). Let `(B₁, D₁)`, `(B₂, D₂)` be standard `(m+2, n)` ball
pairs, `n ≥ 1`, meeting exactly in a common face `F = B₁ ∩ B₂` with `F ∩ D₁ = F ∩ D₂`. Suppose each
boundary `∂Bᵢ` is `F ∪ Fᵢ` with `F ∩ Fᵢ = ∂F = ∂Fᵢ`, and `(F, F ∩ D₁)`, `(Fᵢ, Fᵢ ∩ Dᵢ)` are standard
`(m+1, n−1)` ball pairs. Then `(B₁ ∪ B₂, D₁ ∪ D₂)` is a standard `(m+2, n)` ball pair. -/
theorem IsStdBallPair.union_of_face {m n : ℕ} (hn : 1 ≤ n) {B₁ D₁ B₂ D₂ F F₁ F₂ : Set E}
    (h₁ : IsStdBallPair (m + 2) n B₁ D₁) (h₂ : IsStdBallPair (m + 2) n B₂ D₂)
    (hF : IsStdBallPair (m + 1) (n - 1) F (F ∩ D₁)) (hFD : F ∩ D₂ = F ∩ D₁)
    (hF₁ : IsStdBallPair (m + 1) (n - 1) F₁ (F₁ ∩ D₁))
    (hF₂ : IsStdBallPair (m + 1) (n - 1) F₂ (F₂ ∩ D₂))
    (hFF₁ : F ∪ F₁ = plBoundary (m + 2) B₁) (hI₁ : F ∩ F₁ = plBoundary (m + 1) F)
    (hbd₁ : plBoundary (m + 1) F₁ = plBoundary (m + 1) F)
    (hFF₂ : F ∪ F₂ = plBoundary (m + 2) B₂) (hI₂ : F ∩ F₂ = plBoundary (m + 1) F)
    (hbd₂ : plBoundary (m + 1) F₂ = plBoundary (m + 1) F) (hB : B₁ ∩ B₂ = F) :
    IsStdBallPair (m + 2) n (B₁ ∪ B₂) (D₁ ∪ D₂) := by
  have hnm : n ≤ m + 2 := h₁.1
  have hDB₁ : D₁ ⊆ B₁ := h₁.2.1
  have hDB₂ : D₂ ⊆ B₂ := h₂.2.1
  obtain ⟨e₁, he₁D, he₁F⟩ := h₁.exists_face hn hF hF₁ hFF₁ hI₁ hbd₁
  obtain ⟨e₂, he₂D, he₂F⟩ := h₂.exists_face hn (hFD ▸ hF) hF₂ hFF₂ hI₂ hbd₂
  have hFB₁ : F ⊆ B₁ := hB ▸ inter_subset_left
  have hFB₂ : F ⊆ B₂ := hB ▸ inter_subset_right
  let f₁ := e₁.restrictPair hemisphere_subset_crossBall hFB₁ he₁F
  let f₂ := e₂.restrictPair hemisphere_subset_crossBall hFB₂ he₂F
  have hf₁ : ∀ y : hemisphere (m + 1) (-1), (f₁.toHomeomorph y : E) =
      e₁.toHomeomorph ⟨y, hemisphere_subset_crossBall y.2⟩ := PLEquiv.restrictPair_apply _ _ _ _
  have hf₂ : ∀ y : hemisphere (m + 1) (-1), (f₂.toHomeomorph y : E) =
      e₂.toHomeomorph ⟨y, hemisphere_subset_crossBall y.2⟩ := PLEquiv.restrictPair_apply _ _ _ _
  let g := f₁.trans f₂.symm
  have hg₂ : ∀ y : hemisphere (m + 1) (-1), (f₂.toHomeomorph (g.toHomeomorph y) : E) =
      f₁.toHomeomorph y := fun y => by
    show (f₂.toHomeomorph (f₂.toHomeomorph.symm (f₁.toHomeomorph y)) : E) = _
    rw [Homeomorph.apply_symm_apply]
  have hgp : g.MapsPair (coordSub (m + 2) n) (coordSub (m + 2) n) := fun y => by
    have h2 := he₂D ⟨g.toHomeomorph y, hemisphere_subset_crossBall (g.toHomeomorph y).2⟩
    have h1 := he₁D ⟨y, hemisphere_subset_crossBall y.2⟩
    rw [← hf₂, hg₂, hf₁] at h2
    rw [← h2, ← h1]
    have hF' : (e₁.toHomeomorph ⟨y, hemisphere_subset_crossBall y.2⟩ : E) ∈ F := by
      rw [← hf₁]; exact (f₁.toHomeomorph y).2
    constructor
    · intro h; exact ((hFD.symm ▸ (⟨hF', h⟩ : _ ∈ F ∩ D₂)) : _ ∈ F ∩ D₁).2
    · intro h; exact ((hFD ▸ (⟨hF', h⟩ : _ ∈ F ∩ D₁)) : _ ∈ F ∩ D₂).2
  obtain ⟨G, hGp, hGg⟩ := exists_extend_hemisphere hn hnm g hgp
  -- the second chart, on the folded ball
  let Φ₂ := (foldEquiv m).symm.trans (G.trans e₂)
  have hΦ₂ : ∀ x : fold '' crossBall (m + 2), (Φ₂.toHomeomorph x : E) =
      e₂.toHomeomorph (G.toHomeomorph ⟨fold x, fold_mem_crossBall x.2⟩) := fun x => by
    show (e₂.toHomeomorph (G.toHomeomorph ((foldEquiv m).toHomeomorph.symm x)) : E) = _
    have hs : (foldEquiv m).toHomeomorph.symm x = ⟨fold x, fold_mem_crossBall x.2⟩ := by
      apply Subtype.ext
      have := congrArg Subtype.val ((foldEquiv m).toHomeomorph.apply_symm_apply x)
      rw [foldEquiv_apply] at this
      show _ = fold (x : Fin (m + 2) → ℝ)
      rw [← this, fold_fold]
    rw [hs]
  have hΦ₂p : Φ₂.MapsPair (coordSub (m + 2) n) D₂ := fun x => by
    rw [hΦ₂, he₂D, hGp]
    exact fold_mem_coordSub_iff hn (x : Fin (m + 2) → ℝ)
  -- agreement on the lower hemisphere
  have hagree : ∀ x (h₁ : x ∈ crossBall (m + 2)) (h₂ : x ∈ fold '' crossBall (m + 2)),
      (e₁.toHomeomorph ⟨x, h₁⟩ : E) = Φ₂.toHomeomorph ⟨x, h₂⟩ := fun x h₁ h₂ => by
    have hxH : x ∈ hemisphere (m + 1) (-1) := crossBall_inter_image_fold ▸ ⟨h₁, h₂⟩
    have hfx : fold x = x := by
      have h := hxH
      simp only [hemisphere, mem_inter_iff, mem_crossSphere, l1Norm_eq_sideNorm, mem_ofPred_eq,
        neg_one_mul, neg_nonneg] at h
      refine fold_eq_self ?_
      rw [abs_of_nonpos h.2] at h
      linarith [h.1]
    rw [hΦ₂]
    have hG := hGg x hxH
    have : (⟨fold x, fold_mem_crossBall h₂⟩ : crossBall (m + 2)) =
        ⟨x, hemisphere_subset_crossBall hxH⟩ := Subtype.ext hfx
    rw [this, show G.toHomeomorph ⟨x, hemisphere_subset_crossBall hxH⟩ =
      ⟨g.toHomeomorph ⟨x, hxH⟩, hemisphere_subset_crossBall (g.toHomeomorph ⟨x, hxH⟩).2⟩ from
      Subtype.ext hG, ← hf₂, hg₂, hf₁]
  have hP₁ := isCompactPolyhedron_crossBall (m + 2)
  have hP₂ := (foldEquiv m).isCompactPolyhedron hP₁
  obtain ⟨Φ, hΦ₁, hΦ₂'⟩ := PLEquiv.exists_union hP₁ hP₂ e₁ Φ₂ hagree (fun y hy => by
    rw [hB] at hy
    let x := e₁.toHomeomorph.symm ⟨y, hFB₁ hy⟩
    have hxH : (x : Fin (m + 2) → ℝ) ∈ hemisphere (m + 1) (-1) := by
      exact (he₁F x).1 (by simpa [x] using hy)
    exact ⟨x, x.2, hemisphere_subset_image_fold hxH, by simp [x]⟩)
  obtain ⟨T, hT⟩ := exists_plEquiv_double (m := m)
  refine ⟨hnm, union_subset_union hDB₁ hDB₂, T.trans Φ, fun x => ?_⟩
  show (Φ.toHomeomorph (T.toHomeomorph x) : E) ∈ D₁ ∪ D₂ ↔ _
  rw [← hT n x]
  set z := T.toHomeomorph x
  rcases z.2 with hz | hz
  · rw [show z = ⟨z, Or.inl hz⟩ from rfl, hΦ₁ z hz, ← he₁D ⟨z, hz⟩]
    have hzB := (e₁.toHomeomorph ⟨z, hz⟩).2
    constructor
    · rintro (h | h)
      · exact h
      · have h3 : (e₁.toHomeomorph ⟨z, hz⟩ : E) ∈ F ∩ D₁ := by
          rw [← hFD, ← hB]; exact ⟨⟨hzB, hDB₂ h⟩, h⟩
        exact h3.2
    · exact Or.inl
  · rw [show z = ⟨z, Or.inr hz⟩ from rfl, hΦ₂' z hz, ← hΦ₂p ⟨z, hz⟩]
    have hzB := (Φ₂.toHomeomorph ⟨z, hz⟩).2
    constructor
    · rintro (h | h)
      · have h3 : (Φ₂.toHomeomorph ⟨z, hz⟩ : E) ∈ F ∩ D₂ := by
          rw [hFD, ← hB]; exact ⟨⟨hDB₁ h, hzB⟩, h⟩
        exact h3.2
      · exact h
    · exact Or.inr

/-! ### Lemma 19 with proper-face hypotheses -/

section Proper

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A standard face and its complement.** Let `(B, D)` be a standard `(m+2, n)` ball pair,
`n ≥ 1`, and `F ⊆ ∂B` with `(F, F ∩ D)` a proper `(m+1, n−1)` ball pair of codimension `≥ 3`. Then
`F` and its complement `F' = cl(∂B − F)` are standard `(m+1, n−1)` pairs, and `F, F'` decompose
`∂B` along `∂F = ∂F'` (given `P_{n−1}` and `BallComplementStmt`). -/
theorem IsStdBallPair.face_data {m n : ℕ} (hn : 1 ≤ n) (hq : n + 3 ≤ m + 2)
    (hP : UnknotBallStmt (n - 1)) (hBC : BallComplementStmt) {B D F : Set E}
    (h : IsStdBallPair (m + 2) n B D) (hF : IsProperBallPair (m + 1) (n - 1) F (F ∩ D))
    (hFB : F ⊆ plBoundary (m + 2) B) :
    IsStdBallPair (m + 1) (n - 1) F (F ∩ D) ∧
      IsStdBallPair (m + 1) (n - 1) (closure (plBoundary (m + 2) B \ F))
        (closure (plBoundary (m + 2) B \ F) ∩ D) ∧
      F ∪ closure (plBoundary (m + 2) B \ F) = plBoundary (m + 2) B ∧
      F ∩ closure (plBoundary (m + 2) B \ F) = plBoundary (m + 1) F ∧
      plBoundary (m + 1) (closure (plBoundary (m + 2) B \ F)) = plBoundary (m + 1) F := by
  have hpr := h.isProperBallPair
  set S := plBoundary (m + 2) B with hSdef
  set F' := closure (S \ F) with hF'def
  have hS : IsPLSphere (m + 1) S := hpr.1.1.isPLSphere_plBoundary
  have hSc : IsClosed S := hS.isCompact.isClosed
  obtain ⟨hF'ball, hF'bd, hF'F⟩ := hBC (m + 1) E S F hS hF.1.1 hFB
  have hF'S : F' ⊆ S := closure_minimal sdiff_subset hSc
  -- the sub-ball side
  have hn' : n - 1 + 1 = n := by omega
  have hDball : IsPLBallE (n - 1 + 1) D := hn'.symm ▸ hpr.1.2.1
  set T := plBoundary (n - 1 + 1) D with hTdef
  have hT : IsPLSphere (n - 1) T := hDball.isPLSphere_plBoundary
  have hTc : IsClosed T := hT.isCompact.isClosed
  have hTDS : T = D ∩ S := by rw [hTdef, hn', hpr.2]
  have hFDT : F ∩ D ⊆ T := fun y hy => hTDS ▸ ⟨hy.2, hFB hy.1⟩
  obtain ⟨hT'ball, hT'bd, hT'F⟩ := hBC (n - 1) E T (F ∩ D) hT hF.1.2.1 hFDT
  have hTD : T ⊆ D := fun y hy => (hTDS ▸ hy : y ∈ D ∩ S).1
  have hF'D : F' ∩ D = closure (T \ (F ∩ D)) := by
    apply Subset.antisymm
    · rintro y ⟨hyF', hyD⟩
      by_cases hyF : y ∈ F
      · have hy1 : y ∈ plBoundary (m + 1) F := hF'F ▸ ⟨hyF', hyF⟩
        have hy2 : y ∈ plBoundary (n - 1) (F ∩ D) := hF.2 ▸ ⟨⟨hyF, hyD⟩, hy1⟩
        exact (hT'F ▸ hy2 : y ∈ closure (T \ (F ∩ D)) ∩ (F ∩ D)).1
      · exact subset_closure ⟨hTDS ▸ ⟨hyD, hF'S hyF'⟩, fun h' => hyF h'.1⟩
    · intro y hy
      have hyT : y ∈ T := closure_minimal sdiff_subset hTc hy
      have hsub : T \ (F ∩ D) ⊆ S \ F := fun z hz =>
        ⟨(hTDS ▸ hz.1 : z ∈ D ∩ S).2, fun hzF => hz.2 ⟨hzF, hTD hz.1⟩⟩
      exact ⟨closure_mono hsub hy, hTD hyT⟩
  have hFstd : IsStdBallPair (m + 1) (n - 1) F (F ∩ D) := hP (m + 1) (by omega) E F (F ∩ D) hF
  have hF'prop : IsProperBallPair (m + 1) (n - 1) F' (F' ∩ D) := by
    refine ⟨⟨hF'ball, hF'D ▸ hT'ball, inter_subset_left⟩, ?_⟩
    rw [hF'bd, hF'D, hT'bd, ← hF.2]
    ext y
    constructor
    · rintro ⟨hy, hyb⟩
      have hyF : y ∈ F := plBoundary_subset _ _ hyb
      exact ⟨⟨hyF, (closure_minimal sdiff_subset hTc |>.trans hTD) hy⟩, hyb⟩
    · rintro ⟨⟨hyF, hyD⟩, hyb⟩
      have hyF' : y ∈ F' := (hF'F ▸ hyb : y ∈ F' ∩ F).1
      rw [← hF'D]
      exact ⟨⟨hyF', hyD⟩, hyb⟩
  refine ⟨hFstd, hP (m + 1) (by omega) E F' (F' ∩ D) hF'prop, ?_, ?_, hF'bd⟩
  · apply Subset.antisymm (union_subset hFB hF'S)
    intro y hy
    by_cases hyF : y ∈ F
    · exact Or.inl hyF
    · exact Or.inr (subset_closure ⟨hy, hyF⟩)
  · rw [inter_comm, hF'F]

/-- **Lemma 19, proper-face form** (Zeeman, Seminar Ch. IV). Two standard `(m+2, n)` ball pairs
(`n ≥ 1`, codimension `≥ 3`) meeting exactly in `F = B₁ ∩ B₂ ⊆ ∂B₁ ∩ ∂B₂`, with
`F ∩ D₁ = F ∩ D₂` and `(F, F ∩ D₁)` a proper `(m+1, n−1)` ball pair, form a standard pair, given
`P_{n−1}` and `BallComplementStmt`. -/
theorem IsStdBallPair.union_of_properFace {m n : ℕ} (hn : 1 ≤ n) (hq : n + 3 ≤ m + 2)
    (hP : UnknotBallStmt (n - 1)) (hBC : BallComplementStmt) {B₁ D₁ B₂ D₂ F : Set E}
    (h₁ : IsStdBallPair (m + 2) n B₁ D₁) (h₂ : IsStdBallPair (m + 2) n B₂ D₂)
    (hF : IsProperBallPair (m + 1) (n - 1) F (F ∩ D₁)) (hFD : F ∩ D₂ = F ∩ D₁)
    (hF₁ : F ⊆ plBoundary (m + 2) B₁) (hF₂ : F ⊆ plBoundary (m + 2) B₂) (hB : B₁ ∩ B₂ = F) :
    IsStdBallPair (m + 2) n (B₁ ∪ B₂) (D₁ ∪ D₂) := by
  obtain ⟨hFs, hF₁s, hU₁, hI₁, hbd₁⟩ := h₁.face_data hn hq hP hBC hF hF₁
  obtain ⟨-, hF₂s, hU₂, hI₂, hbd₂⟩ := h₂.face_data hn hq hP hBC (hFD ▸ hF) hF₂
  exact h₁.union_of_face hn h₂ hFs hFD hF₁s hF₂s hU₁ hI₁ hbd₁ hU₂ hI₂ hbd₂ hB

end Proper

end TopComb
