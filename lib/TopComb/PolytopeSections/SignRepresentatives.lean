module

public import TopComb.Computability.VectorsAndDeterminants
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Sign.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Integer representatives of the sign patterns of a linear hyperplane arrangement

Let `S` be a finite set of vectors that span `ℝ ^ m`. For every `x` there are vectors
`w₁, …, w_m ∈ S` with nonzero determinant and numbers `c₁, …, c_m ∈ {-1, 0, 1}` such that the
solution `y` of the equations `⟨w_i, y⟩ = c_i` satisfies `sign ⟨w, y⟩ = sign ⟨w, x⟩` for all
`w ∈ S`. The point `y` is a vertex of the polyhedron given by `⟨w, y⟩ ≥ 1`, `⟨w, y⟩ ≤ -1` or
`⟨w, y⟩ = 0` for all `w ∈ S`, according to the sign of `⟨w, x⟩`.

If the elements of `S` are integer vectors, then by Cramer's rule a positive multiple of `y` is
`adj(M) c`, where `M` is the matrix with the rows `± w_i`. So `|S| ^ m 3 ^ m` integer vectors
represent all sign patterns, and for fixed `m` they are computable in polynomial time.

* `TopComb.PolytopeSections.exists_sign_eq_of_span_eq_top`: the vertex.
* `TopComb.PolytopeSections.signCandidates`, `exists_mem_signCandidates`: the integer vectors.
* `TopComb.PolytopeSections.computableInPolyTime_signCandidates`: they are computable in polynomial
  time for fixed `m`.

## References

* M.-C. Brandenburg, J. A. De Loera, C. Meroni, *The Best Ways to Slice a Polytope*,
  arXiv:2304.14239, Section 4.1.
-/

@[expose] public section

open Matrix Turing.MultiTapeTM TopComb.TropicalConvexity TopComb.Computability

namespace TopComb.PolytopeSections

variable {m : ℕ}

/-! ### The vertex of the normalized cell -/

/-- The points `y` with `⟨w, y⟩ = 0` if `s w = 0` and `s w ⟨w, y⟩ ≥ 1` otherwise. -/
private def Normalized (S : Finset (Fin m → ℝ)) (s : (Fin m → ℝ) → SignType) (y : Fin m → ℝ) :
    Prop := ∀ w ∈ S, (s w = 0 → w ⬝ᵥ y = 0) ∧ (s w ≠ 0 → 1 ≤ (s w : ℝ) * (w ⬝ᵥ y))

private theorem coe_mul_coe {t : SignType} (h : t ≠ 0) : (t : ℝ) * t = 1 := by
  cases t <;> simp at h ⊢

/-- If the equations that hold at `y` do not determine `y`, then more of them hold at another
point. -/
private theorem exists_more_equations {S : Finset (Fin m → ℝ)} {s : (Fin m → ℝ) → SignType}
    {y z : Fin m → ℝ} (hy : Normalized S s y) (hz : ∀ w ∈ S, w ⬝ᵥ y = s w → w ⬝ᵥ z = 0)
    {w₀ : Fin m → ℝ} (hw₀ : w₀ ∈ S) (hw₀z : w₀ ⬝ᵥ z ≠ 0) :
    ∃ y', Normalized S s y' ∧ {w ∈ S | w ⬝ᵥ y = s w} ⊂ {w ∈ S | w ⬝ᵥ y' = s w} := by
  classical
  -- it suffices to consider the case that `s w₀ ⟨w₀, z⟩` is negative
  wlog hneg : (s w₀ : ℝ) * (w₀ ⬝ᵥ z) < 0 generalizing z
  · have h0 : s w₀ ≠ 0 := fun h => hw₀z (hz w₀ hw₀ (by simp [(hy w₀ hw₀).1 h, h]))
    have h1 : (s w₀ : ℝ) * (w₀ ⬝ᵥ z) ≠ 0 := mul_ne_zero (fun h => by
      have := coe_mul_coe h0
      rw [h, zero_mul] at this
      exact zero_ne_one this) hw₀z
    refine this (z := -z) (fun w hw h => by rw [dotProduct_neg, hz w hw h, neg_zero])
      (by rwa [dotProduct_neg, neg_ne_zero]) ?_
    rw [dotProduct_neg, mul_neg, neg_lt_zero]
    exact lt_of_le_of_ne (not_lt.1 hneg) h1.symm
  obtain ⟨w₁, hw₁, hmin⟩ := Finset.exists_min_image {w ∈ S | (s w : ℝ) * (w ⬝ᵥ z) < 0}
    (fun w => ((s w : ℝ) * (w ⬝ᵥ y) - 1) / -((s w : ℝ) * (w ⬝ᵥ z)))
    ⟨w₀, Finset.mem_filter.2 ⟨hw₀, hneg⟩⟩
  rw [Finset.mem_filter] at hw₁
  set t := ((s w₁ : ℝ) * (w₁ ⬝ᵥ y) - 1) / -((s w₁ : ℝ) * (w₁ ⬝ᵥ z))
  have hne {w : Fin m → ℝ} (h : (s w : ℝ) * (w ⬝ᵥ z) < 0) : s w ≠ 0 := by
    intro h0
    simp [h0] at h
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 ((hy w₁ hw₁.1).2 (hne hw₁.2))) (by linarith)
  have h1 (w : Fin m → ℝ) : (s w : ℝ) * (w ⬝ᵥ (y + t • z)) =
      (s w : ℝ) * (w ⬝ᵥ y) + t * ((s w : ℝ) * (w ⬝ᵥ z)) := by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  have h2 : (s w₁ : ℝ) * (w₁ ⬝ᵥ (y + t • z)) = 1 := by
    have h3 : t * -((s w₁ : ℝ) * (w₁ ⬝ᵥ z)) = (s w₁ : ℝ) * (w₁ ⬝ᵥ y) - 1 :=
      div_mul_cancel₀ _ (by linarith)
    rw [h1]
    linarith
  refine ⟨y + t • z, fun w hw => ⟨fun h => ?_, fun h => ?_⟩,
    Finset.ssubset_iff_of_subset (fun w hw => ?_) |>.2 ⟨w₁, ?_, ?_⟩⟩
  · have h3 := (hy w hw).1 h
    rw [dotProduct_add, dotProduct_smul, hz w hw (by simp [h, h3]), h3, smul_zero, add_zero]
  · have h3 := (hy w hw).2 h
    rw [h1]
    rcases le_or_gt 0 ((s w : ℝ) * (w ⬝ᵥ z)) with h4 | h4
    · nlinarith
    · have h5 := hmin w (Finset.mem_filter.2 ⟨hw, h4⟩)
      rw [le_div_iff₀ (by linarith)] at h5
      linarith
  · rw [Finset.mem_filter] at hw ⊢
    refine ⟨hw.1, ?_⟩
    rw [dotProduct_add, dotProduct_smul, hz w hw.1 hw.2, smul_zero, add_zero, hw.2]
  · refine Finset.mem_filter.2 ⟨hw₁.1, ?_⟩
    calc w₁ ⬝ᵥ (y + t • z) = ((s w₁ : ℝ) * s w₁) * (w₁ ⬝ᵥ (y + t • z)) := by
          rw [coe_mul_coe (hne hw₁.2), one_mul]
      _ = s w₁ := by rw [mul_assoc, h2, mul_one]
  · intro h
    rw [Finset.mem_filter] at h
    have := hw₁.2
    rw [hz w₁ h.1 h.2, mul_zero] at this
    exact lt_irrefl _ this

/-- A nonempty normalized cell contains a point that is determined by the equations that hold
there. -/
private theorem exists_vertex {S : Finset (Fin m → ℝ)}
    (hS : Submodule.span ℝ (S : Set (Fin m → ℝ)) = ⊤) {s : (Fin m → ℝ) → SignType}
    {y : Fin m → ℝ} (hy : Normalized S s y) :
    ∃ y', Normalized S s y' ∧ Submodule.span ℝ {w | w ∈ S ∧ w ⬝ᵥ y' = s w} = ⊤ := by
  classical
  induction hn : S.card - {w ∈ S | w ⬝ᵥ y = s w}.card using Nat.strong_induction_on
    generalizing y with
  | _ n ih =>
    by_cases h : Submodule.span ℝ {w | w ∈ S ∧ w ⬝ᵥ y = s w} = ⊤
    · exact ⟨y, hy, h⟩
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    have hfz (w : Fin m → ℝ) : f w = w ⬝ᵥ fun i => f (Pi.single i 1) := by
      conv_lhs => rw [pi_eq_sum_univ' w]
      simp [dotProduct]
    have h1 : ∃ w ∈ S, f w ≠ 0 := by
      by_contra! h1
      refine hf0 (LinearMap.ker_eq_top.1 (top_le_iff.1 (hS ▸ Submodule.span_le.2 ?_)))
      exact h1
    obtain ⟨w₀, hw₀, hw₀f⟩ := h1
    rw [hfz] at hw₀f
    obtain ⟨y', hy', hlt⟩ := exists_more_equations hy
      (fun w hw hwy => by rw [← hfz]; exact hf (Submodule.subset_span ⟨hw, hwy⟩)) hw₀ hw₀f
    refine ih _ ?_ hy' rfl
    have h2 := Finset.card_lt_card hlt
    have h3 := Finset.card_le_card (Finset.filter_subset (fun w => w ⬝ᵥ y' = s w) S)
    omega

/-- **A vertex with the same signs.** Let `S` be a finite set of vectors that span `ℝ ^ m`. For
every `x` there are `m` elements `T i` of `S` with nonzero determinant and signs `c i` such that the
solution `y` of the equations `⟨T i, y⟩ = c i` satisfies `sign ⟨w, y⟩ = sign ⟨w, x⟩` for all
`w ∈ S`. -/
theorem exists_sign_eq_of_span_eq_top {S : Finset (Fin m → ℝ)}
    (hS : Submodule.span ℝ (S : Set (Fin m → ℝ)) = ⊤) (x : Fin m → ℝ) :
    ∃ (T : Fin m → Fin m → ℝ) (c : Fin m → SignType) (y : Fin m → ℝ), (∀ i, T i ∈ S) ∧
      (Matrix.of T).det ≠ 0 ∧ (∀ i, T i ⬝ᵥ y = c i) ∧
      ∀ w ∈ S, SignType.sign (w ⬝ᵥ y) = SignType.sign (w ⬝ᵥ x) := by
  classical
  let s : (Fin m → ℝ) → SignType := fun w => SignType.sign (w ⬝ᵥ x)
  -- a multiple of `x` lies in the normalized cell
  have h1 : Normalized S s ((∑ w ∈ S, |w ⬝ᵥ x|⁻¹) • x) := by
    intro w hw
    rw [dotProduct_smul, smul_eq_mul]
    refine ⟨fun h => by rw [sign_eq_zero_iff.1 h, mul_zero], fun h => ?_⟩
    have h0 : 0 < |w ⬝ᵥ x| := abs_pos.2 fun h0 => h (by simp [s, h0])
    calc (1 : ℝ) = |w ⬝ᵥ x|⁻¹ * |w ⬝ᵥ x| := (inv_mul_cancel₀ h0.ne').symm
      _ ≤ (∑ w ∈ S, |w ⬝ᵥ x|⁻¹) * |w ⬝ᵥ x| := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun w => |w ⬝ᵥ x|⁻¹)
            (fun w _ => inv_nonneg.2 (abs_nonneg _)) hw) h0.le
      _ = s w * ((∑ w ∈ S, |w ⬝ᵥ x|⁻¹) * w ⬝ᵥ x) := by
          rw [← sign_mul_self (w ⬝ᵥ x)]
          ring
  obtain ⟨y, hy, hspan⟩ := exists_vertex hS h1
  obtain ⟨b, hbA, hbspan, hbli⟩ := exists_linearIndependent ℝ {w | w ∈ S ∧ w ⬝ᵥ y = s w}
  let B := Module.Basis.mk hbli (by rw [Subtype.range_coe, hbspan, hspan])
  have : Finite b := Module.Finite.finite_basis B
  have := Fintype.ofFinite b
  have hcard : Fintype.card b = m := by
    simpa using (Module.finrank_eq_card_basis B).symm
  let e : Fin m ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i => e i, fun i => s (e i), y, fun i => (hbA (e i).2).1, ?_,
    fun i => (hbA (e i).2).2, fun w hw => ?_⟩
  · have h2 : LinearIndependent ℝ (Matrix.of fun i => (e i : Fin m → ℝ)).row :=
      hbli.comp e e.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).1
      (Matrix.linearIndependent_row_iff_isUnit.1 h2)).ne_zero
  · have h2 := hy w hw
    change _ = s w
    rcases h3 : s w with _ | _ | _
    · exact sign_eq_zero_iff.2 (h2.1 h3)
    · have h4 := h2.2 (by simp [h3])
      rw [h3] at h4
      exact sign_eq_neg_one_iff.2 (by simp at h4; linarith)
    · have h4 := h2.2 (by simp [h3])
      rw [h3] at h4
      exact sign_eq_one_iff.2 (by simp at h4; linarith)

/-! ### Integer candidates -/

/-- The vectors `adj(M) c`, where the rows of the `m × m`-matrix `M` are elements of `l` and the
entries of `c` are `-1`, `0` or `1`. -/
def signCandidates (m : ℕ) (l : List (Fin m → ℤ)) : List (Fin m → ℤ) :=
  (tuples m l).flatMap fun T => (tuples m [-1, 0, 1]).map fun c => (Matrix.of T).adjugate *ᵥ c

/-- **Integer representatives of all sign patterns.** Let `l` be a list of integer vectors that
contains the standard basis. For every real vector `x` there is an element `y` of
`signCandidates m l` such that `⟨w, y⟩` and `⟨w, x⟩` have the same sign for all `w` in `l`. -/
theorem exists_mem_signCandidates {l : List (Fin m → ℤ)} (hl : ∀ i, Pi.single i 1 ∈ l)
    (x : Fin m → ℝ) : ∃ y ∈ signCandidates m l, ∀ w ∈ l,
      SignType.sign (w ⬝ᵥ y) = SignType.sign ((fun i => (w i : ℝ)) ⬝ᵥ x) := by
  classical
  let φ : (Fin m → ℤ) → Fin m → ℝ := fun w i => (w i : ℝ)
  have hφ (v w : Fin m → ℤ) : ((v ⬝ᵥ w : ℤ) : ℝ) = φ v ⬝ᵥ φ w := by simp [dotProduct, φ]
  have hS : Submodule.span ℝ ((l.toFinset.image φ : Finset (Fin m → ℝ)) : Set (Fin m → ℝ)) = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun ℝ (Fin m)).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image.2
      ⟨Pi.single i 1, List.mem_toFinset.2 (hl i), ?_⟩))
    funext j
    by_cases h : j = i
    · subst h
      simp [φ]
    · simp [φ, h]
  obtain ⟨T, c, y, hT, hdet, hy, hsign⟩ := exists_sign_eq_of_span_eq_top hS x
  choose T' hT' hTT' using fun i => Finset.mem_image.1 (hT i)
  obtain rfl : (fun i => φ (T' i)) = T := funext hTT'
  let M : Matrix (Fin m) (Fin m) ℤ := Matrix.of T'
  have hM : Matrix.of (fun i => φ (T' i)) = M.map (Int.castRingHom ℝ) := rfl
  -- the sign `ε` of the determinant
  obtain ⟨ε, hε, hε0⟩ : ∃ ε : SignType, ε ≠ 0 ∧ 0 < (ε : ℝ) * (M.map (Int.castRingHom ℝ)).det := by
    refine ⟨SignType.sign (M.map (Int.castRingHom ℝ)).det, sign_ne_zero.2 hdet, ?_⟩
    rw [sign_mul_self]
    exact abs_pos.2 hdet
  let c' : Fin m → ℤ := fun i => ((ε * c i : SignType) : ℤ)
  refine ⟨M.adjugate *ᵥ c', List.mem_flatMap.2 ⟨T', mem_tuples.2 fun i =>
    List.mem_toFinset.1 (hT' i), List.mem_map.2 ⟨c', mem_tuples.2 fun i => ?_, rfl⟩⟩,
    fun w hw => ?_⟩
  · change ((ε * c i : SignType) : ℤ) ∈ _
    cases ε * c i <;> simp
  have h1 : φ (M.adjugate *ᵥ c') = ((ε : ℝ) * (M.map (Int.castRingHom ℝ)).det) • y := by
    have h2 : φ c' = (ε : ℝ) • (M.map (Int.castRingHom ℝ) *ᵥ y) := by
      funext i
      have h3 : (M.map (Int.castRingHom ℝ) *ᵥ y) i = c i := hy i
      change (((ε * c i : SignType) : ℤ) : ℝ) = (ε : ℝ) * _
      rw [h3]
      cases ε <;> cases c i <;> simp
    have h4 : φ (M.adjugate *ᵥ c') = (M.map (Int.castRingHom ℝ)).adjugate *ᵥ φ c' := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]
      funext i
      simp [φ, mulVec, dotProduct]
    rw [h4, h2, mulVec_smul, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
      smul_smul]
  have h5 := hsign (φ w) (Finset.mem_image.2 ⟨w, List.mem_toFinset.2 hw, rfl⟩)
  rw [show (fun i => (w i : ℝ)) = φ w from rfl, ← h5, ← sign_intCast (α := ℝ), hφ, h1,
    dotProduct_smul, smul_eq_mul, sign_mul, sign_pos hε0, one_mul]

/-- For fixed `m` the integer representatives of the sign patterns are computable in polynomial
time. -/
theorem computableInPolyTime_signCandidates {α : Type} {enc : α ↪ List Bool}
    {f : α → List (Fin m → ℤ)}
    (hf : ComputableInPolyTime f enc (encList (encVec m encInt))) :
    ComputableInPolyTime (fun a => signCandidates m (f a)) enc (encList (encVec m encInt)) := by
  refine ComputableInPolyTime.flatMapWithInput (computableInPolyTime_tuples m hf)
    (ComputableInPolyTime.mapWithInput (encA := encVec m encInt)
      (list := fun _ => tuples m [-1, 0, 1]) (.const _) ?_)
  exact computableInPolyTime_adjugate_mulVec ((ComputableInPolyTime.snd _ _).comp (.fst _ _))
    (.snd _ _)

end TopComb.PolytopeSections
