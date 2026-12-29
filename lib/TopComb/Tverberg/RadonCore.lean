module

public import TopComb.Dimension.FiberGenus
public import TopComb.Index.ZeroSetGenus
public import TopComb.Index.Crosspolytope

@[expose] public section

/-!
# Deletion cores of Radon points

A continuous map from the `n`-simplex to a `d`-dimensional real normed space
whose Radon set has covering dimension at most `k` has a common Radon point
after arbitrary deletion of `t` vertices, provided `n ≥ d+1+t(k+1)`.
This is the case `r=2` of Theorem 3 of P. Soberón, *Tverberg cores and Kalai's
cascade conjecture*, arXiv:2605.21305v2. The proof uses the genus of the zero
set of the deleted-join test map.
-/

noncomputable section
open Set Finset Module

namespace TopComb
open Examples GroupGenus

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two points of disjoint faces, with common image `y`, avoiding a set of vertices `A`. -/
def IsRadonWitness (f : (Fin (n + 1) → ℝ) → E) (y : E) (A : Finset (Fin (n + 1))) : Prop :=
  ∃ a b : Fin (n + 1) → ℝ, a ∈ Simplex n ∧ b ∈ Simplex n ∧
    Disjoint (supp a) (supp b) ∧ f a = y ∧ f b = y ∧ ∀ i ∈ A, a i = 0 ∧ b i = 0

/-- The set of Radon points of a map from the simplex. -/
def radonPoints (f : (Fin (n + 1) → ℝ) → E) : Set E :=
  {y | IsRadonWitness f y ∅}

/-- **The Radon core theorem.** If the Radon set of a continuous map of the
`n`-simplex to a real normed vector space of dimension `d` has covering dimension
at most `k`, and `n ≥ d+1+t(k+1)`, a single Radon point survives every deletion
of at most `t` vertices. (arXiv:2605.21305v2, Theorem 3 for two parts.) -/
theorem exists_radon_core [FiniteDimensional ℝ E] {k t : ℕ}
    {f : (Fin (n + 1) → ℝ) → E} (hf : ContinuousOn f (Simplex n))
    (hdim : CoveringDimLE (radonPoints f) k)
    (hn : finrank ℝ E + 1 + t * (k + 1) ≤ n) :
    ∃ y, ∀ A : Finset (Fin (n + 1)), A.card ≤ t → IsRadonWitness f y A := by
  classical
  let c : Sphere n → Fin (n + 1) → ℝ := fun x i => x.1 i
  have hc : Continuous c := by fun_prop
  have hco (x : Sphere n) : c (-x) = -c x := rfl
  let φ : Sphere n → E × ℝ := simplexJoinMap f ∘ c
  have hφc : Continuous φ := (continuous_simplexJoinMap hf).comp hc
  have hφo (x : Sphere n) : φ (-x) = -φ x := by
    exact (congrArg (simplexJoinMap f) (hco x)).trans (simplexJoinMap_neg f (c x))
  let Z := sphereOddZeros φ hφo
  have hZ : IsClosed (Z : Set (Sphere n)) := isClosed_eq hφc continuous_const
  have : CompactSpace Z := isCompact_iff_compactSpace.mp hZ.isCompact
  have : ContinuousConstSMul ℤˣ Z :=
    ⟨fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩
  let z : Z → Fin (n + 1) → ℝ := fun x => c x.1
  have hzc : Continuous z := hc.comp continuous_subtype_val
  have hzn (x : Z) : z x ≠ 0 := sphere_coords_ne_zero x.1
  have hz0 (x : Z) : simplexJoinMap f (z x) = 0 := x.2
  have hm_eq (x : Z) : posMass (z x) = posMass (-z x) := by
    have h := congrArg Prod.snd (hz0 x)
    exact sub_eq_zero.mp h
  have hm_pos (x : Z) : 0 < posMass (z x) := by
    have hs := sum_abs_pos (hzn x)
    rw [← posMass_add_posMass_neg, ← hm_eq] at hs
    linarith
  have hm_neg (x : Z) : 0 < posMass (-z x) := hm_eq x ▸ hm_pos x
  let a (x : Z) := (posMass (z x))⁻¹ • posCoords (z x)
  let b (x : Z) := (posMass (-z x))⁻¹ • posCoords (-z x)
  have hac : Continuous a :=
    ((continuous_posMass.comp hzc).inv₀ fun x => (hm_pos x).ne').smul
      (continuous_posCoords.comp hzc)
  have ha (x : Z) : a x ∈ Simplex n := inv_posMass_smul_mem_Simplex (hm_pos x)
  have hb (x : Z) : b x ∈ Simplex n := inv_posMass_smul_mem_Simplex (hm_neg x)
  have hab (x : Z) : Disjoint (supp (a x)) (supp (b x)) :=
    (disjoint_posSupp_negSupp (z x)).mono (supp_inv_posMass_smul_subset (z x))
      ((supp_inv_posMass_smul_subset (-z x)).trans (posSupp_neg (z x)).le)
  have hfab (x : Z) : f (a x) = f (b x) := by
    have h := congrArg Prod.fst (hz0 x)
    change simplexHalfJoin f (z x) - simplexHalfJoin f (-z x) = 0 at h
    have he := sub_eq_zero.mp h
    simp only [simplexHalfJoin, hm_pos x, hm_neg x, ↓reduceIte] at he
    change posMass (z x) • f (a x) = posMass (-z x) • f (b x) at he
    rw [← hm_eq x] at he
    exact smul_right_injective E (hm_pos x).ne' he
  have hzero (x : Z) (i : Fin (n + 1)) (hi : z x i = 0) : a x i = 0 ∧ b x i = 0 := by
    simp [a, b, posCoords, hi]
  have hr (x : Z) : f (a x) ∈ radonPoints f :=
    ⟨a x, b x, ha x, hb x, hab x, rfl, (hfab x).symm, by simp⟩
  let ρ : Z → radonPoints f := fun x => ⟨f (a x), hr x⟩
  have hρc : Continuous ρ := (hf.comp_continuous hac ha).subtype_mk _
  have hzinv (x : Z) : z ((-1 : ℤˣ) • x) = -z x := by
    change c ((-1 : ℤˣ) • x.1) = -c x.1
    rw [TauCeti.Sphere.neg_one_smul, hco]
  have hρinv (g : ℤˣ) (x : Z) : ρ (g • x) = ρ x := by
    rcases Int.units_eq_one_or g with h | h
    · simp [h]
    · apply Subtype.ext
      simp only [h, ρ, a, hzinv]
      exact (hfab x).symm
  let v (i : Fin (n + 1)) : Set Z := {x | 0 < z x i}
  have hv (i : Fin (n + 1)) : IsOpenSlice ℤˣ (v i) := by
    refine ⟨isOpen_lt continuous_const ((continuous_apply i).comp hzc), ?_⟩
    intro g x hx hgx
    rcases Int.units_eq_one_or g with h | h
    · exact h
    · change 0 < z x i at hx
      change 0 < z (g • x) i at hgx
      rw [h, hzinv, Pi.neg_apply] at hgx
      linarith
  have hsat (x : Z) (i : Fin (n + 1)) : z x i ≠ 0 → x ∈ sat ℤˣ (v i) := by
    intro h
    rcases lt_or_gt_of_ne h with h | h
    · exact mem_sat.mpr ⟨-1, by change 0 < z ((-1 : ℤˣ) • x) i; rw [hzinv, Pi.neg_apply]; linarith⟩
    · exact mem_sat.mpr ⟨1, by simpa [v] using h⟩
  by_contra! hno
  have hcover : ∀ y : radonPoints f, ∃ A : Finset (Fin (n + 1)), A.card ≤ t ∧
      ρ ⁻¹' {y} ⊆ ⋃ i ∈ A, sat ℤˣ (v i) := by
    intro y
    obtain ⟨A, hA, hmiss⟩ := hno y.1
    refine ⟨A, hA, fun x hx => ?_⟩
    by_contra hx'
    have hxy : f (a x) = y.1 := congrArg Subtype.val hx
    apply hmiss
    refine ⟨a x, b x, ha x, hb x, hab x, hxy, (hfab x).symm.trans hxy, fun i hi => ?_⟩
    apply hzero
    by_contra hne
    exact hx' (mem_iUnion₂.mpr ⟨i, hi, hsat x i hne⟩)
  have hgen := genusLE_of_fiber_cover hρc hρinv hdim v hv hcover
  exact not_genusLE_sphereOddZeros hφc hφo (by simpa [Module.finrank_prod] using hn) hgen

end TopComb
