module

public import TopComb.KSets.Counting
public import TopComb.KSets.StarCrossings
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import TopComb.KSets.Interleaving

/-!
# The stars of halving triangles

For points in general position in space the halving triangles with a common vertex `o` form a star.
In suitable linear coordinates `(a, b, c)` with the origin `o` the star is generic: different points
have different heights `a`, no plane of a triangle contains the direction of the axis of `c`, and
the planes of different triangles have different slopes. By the interleaving lemma the star has the
property of balance in `TopComb.KSets.IsGenericStar`. The same coordinates can be used for all
points `o`.

A star and its reflection in the plane `b = 0` give a lower bound for the number of crossings in
terms of all triangles for which `o` has the middle height.

## Main definitions

* `TopComb.KSets.HalvingPair p o u v`: `o, u, v` are the vertices of a halving triangle.

## Main results

* `TopComb.KSets.IsGenericStar.sq_ncard_le`: **the number of crossings in a star**.
* `TopComb.KSets.exists_forall_isGenericStar`: **generic coordinates** for all stars of halving
  triangles.

## References

* M. Sharir, S. Smorodinsky, G. Tardos, *An improved bound for k-sets in three dimensions*, Discrete
  Comput. Geom. 26 (2001), 195–204.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 11.4.
-/

@[expose] public section

open Module Finset EuclideanSpace

namespace TopComb.KSets

variable {ι : Type*}

/-! ### Reflection -/

section Reflection

variable {a b c : ι → ℝ} {o : ι} {G : ι → ι → Prop}

private theorem minor_neg_left (f g : ι → ℝ) (u v : ι) : minor (-f) g u v = -minor f g u v := by
  simp only [minor, Pi.neg_apply]
  ring

private theorem minor_neg_right (f g : ι → ℝ) (u v : ι) : minor f (-g) u v = -minor f g u v := by
  simp only [minor, Pi.neg_apply]
  ring

private theorem planeSlope_neg (a b c : ι → ℝ) (u v : ι) :
    planeSlope a (-b) c u v = -planeSlope a b c u v := by
  rw [planeSlope, minor_neg_left, div_neg, planeSlope]

private theorem ConesCross.neg_swap {e e' : ι × ι} (h : ConesCross a (-b) c e e') :
    ConesCross a b c e'.swap e.swap := by
  obtain ⟨x, hx, y, hy, x', hx', y', hy', h1, h2, h3⟩ := h
  simp only [Pi.neg_apply] at h2
  exact ⟨y', hy', x', hx', y, hy, x, hx, by simp only [Prod.fst_swap, Prod.snd_swap]; linarith,
    by simp only [Prod.fst_swap, Prod.snd_swap]; linarith,
    by simp only [Prod.fst_swap, Prod.snd_swap]; linarith⟩

variable [Fintype ι]

/-- The reflection of a generic star. -/
private theorem IsGenericStar.neg (h : IsGenericStar a b c o G) :
    IsGenericStar a (-b) c o G where
  a_zero := h.a_zero
  b_zero := by rw [Pi.neg_apply, h.b_zero, neg_zero]
  c_zero := h.c_zero
  a_ne := h.a_ne
  minor_ne u hu v hv huv := by
    rw [minor_neg_left]
    exact neg_ne_zero.2 (h.minor_ne u hu v hv huv)
  notMem_plane u hu v hv w hw h1 h2 h3 h4 := by
    refine h.notMem_plane u hu v hv w hw h1 h2 h3 ?_
    rw [minor_neg_left, minor_neg_right, Pi.neg_apply] at h4
    linarith
  slope_inj u hu v hv u' hu' v' hv' h1 h2 h3 := by
    rw [planeSlope_neg, planeSlope_neg] at h3
    exact h.slope_inj u hu v hv u' hu' v' hv' h1 h2 (neg_injective h3)
  symm := h.symm
  ne := h.ne
  balance w hw x y z h1 h2 := by
    have h3 : ∀ v, x * a v + y * (-b) v + z * c v = x * a v + -y * b v + z * c v := fun v => by
      rw [Pi.neg_apply]
      ring
    simp only [h3] at h1 h2 ⊢
    exact h.balance w hw x (-y) z h1 h2

/-- **Crossings in a star.** Let the star have `m` triangles, and let `r` be the number of those
that have one vertex below `o` and one vertex above `o`. Then the number of crossings is at least
`r ^ 2 / 16 - 2 n m - 1 / 4`. -/
theorem IsGenericStar.sq_ncard_le (h : IsGenericStar a b c o G) :
    {e : ι × ι | G e.1 e.2 ∧ a e.1 < 0 ∧ 0 < a e.2}.ncard ^ 2 ≤
      16 * (starCrossings a b c G).ncard +
        32 * (Fintype.card ι * {e : ι × ι | G e.1 e.2 ∧ 0 < minor b a e.1 e.2}.ncard) + 4 := by
  have h1 := h.sq_le
  have h2 := h.neg.sq_le
  have h3 : (starCrossings a (-b) c G).ncard ≤ (starCrossings a b c G).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun e => (e.2.swap, e.1.swap)) ?_ ?_ (Set.toFinite _)
    · rintro ⟨⟨u, v⟩, u', v'⟩ ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
      dsimp only at h1 h2 h3 h4 h5
      rw [minor_neg_left, ← minor_swap] at h2 h4
      rw [planeSlope_neg, planeSlope_neg, neg_lt_neg_iff] at h5
      refine ⟨⟨h.symm _ _ h3, h4⟩, ⟨h.symm _ _ h1, h2⟩, ?_, h6.neg_swap⟩
      simp only [Prod.fst_swap, Prod.snd_swap]
      rwa [planeSlope_comm a b c u' v', planeSlope_comm a b c u v]
    · rintro ⟨e, e'⟩ - ⟨f, f'⟩ - h1
      obtain ⟨h2, h3⟩ := Prod.mk.inj h1
      exact Prod.ext (Prod.swap_injective h3) (Prod.swap_injective h2)
  have h4 : {e : ι × ι | G e.1 e.2 ∧ 0 < minor (-b) a e.1 e.2}.ncard ≤
      {e : ι × ι | G e.1 e.2 ∧ 0 < minor b a e.1 e.2}.ncard := by
    refine Set.ncard_le_ncard_of_injOn Prod.swap ?_ Prod.swap_injective.injOn (Set.toFinite _)
    rintro ⟨u, v⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    rw [minor_neg_left, ← minor_swap] at h2
    exact ⟨h.symm _ _ h1, h2⟩
  have h5 : {e : ι × ι | G e.1 e.2 ∧ a e.1 < 0 ∧ 0 < a e.2}.ncard ≤
      {e : ι × ι | (G e.1 e.2 ∧ 0 < minor b a e.1 e.2) ∧ a e.1 < 0 ∧ 0 < a e.2}.ncard +
      {e : ι × ι | (G e.1 e.2 ∧ 0 < minor (-b) a e.1 e.2) ∧ a e.1 < 0 ∧ 0 < a e.2}.ncard := by
    refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    rintro ⟨u, v⟩ ⟨h1, h2⟩
    obtain ⟨h6, h7, h8⟩ := h.ne _ _ h1
    rcases (h.minor_ne u h6 v h7 h8).lt_or_gt with h9 | h9
    · refine .inr ⟨⟨h1, ?_⟩, h2⟩
      rw [minor_neg_left]
      exact neg_pos.2 h9
    · exact .inl ⟨⟨h1, h9⟩, h2⟩
  have h6 := Nat.mul_le_mul_left (Fintype.card ι) h4
  generalize {e : ι × ι | G e.1 e.2 ∧ a e.1 < 0 ∧ 0 < a e.2}.ncard = q at *
  generalize {e : ι × ι | (G e.1 e.2 ∧ 0 < minor b a e.1 e.2) ∧ a e.1 < 0 ∧ 0 < a e.2}.ncard = q₁
    at *
  generalize {e : ι × ι | (G e.1 e.2 ∧ 0 < minor (-b) a e.1 e.2) ∧ a e.1 < 0 ∧
    0 < a e.2}.ncard = q₂ at *
  have h7 : q ^ 2 ≤ 4 * max (q₁ ^ 2) (q₂ ^ 2) := by
    rcases le_total q₁ q₂ with h8 | h8
    · rw [max_eq_right (Nat.pow_le_pow_left h8 2)]
      calc q ^ 2 ≤ (2 * q₂) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = _ := by ring
    · rw [max_eq_left (Nat.pow_le_pow_left h8 2)]
      calc q ^ 2 ≤ (2 * q₁) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = _ := by ring
  omega

end Reflection

/-! ### Generic coordinates -/

section Frame

/-- Space. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {p : ι → ℝ³}

/-- The relation of the star of `o`: `o, u, v` are the vertices of a halving triangle. -/
def HalvingPair [DecidableEq ι] (p : ι → ℝ³) (o u v : ι) : Prop :=
  u ≠ o ∧ v ≠ o ∧ u ≠ v ∧ {o, u, v} ∈ halvingFacets p

/-- Three vectors from one of the points to other points are linearly independent. -/
theorem eq_zero_of_smul_add_smul_add_smul (hp : InGeneralPosition p) {o u v w : ι} (hu : u ≠ o)
    (hv : v ≠ o) (hw : w ≠ o) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) {x y z : ℝ}
    (h : x • (p u - p o) + y • (p v - p o) + z • (p w - p o) = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have h1 : Function.Injective ![o, u, v, w] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have h2 := (hp.comp_injective h1).affineIndependent_of_card_le (by simp)
  have h3 := affineIndependent_iff.1 h2 univ ![-(x + y + z), x, y, z]
    (by simp [Fin.sum_univ_four]; ring) (by
      rw [← h]
      simp [Fin.sum_univ_four]
      module)
  exact ⟨h3 1 (mem_univ _), h3 2 (mem_univ _), h3 3 (mem_univ _)⟩

private theorem eq_zero_of_smul_add_smul (hp : InGeneralPosition p) {o u v : ι} (hu : u ≠ o)
    (hv : v ≠ o) (huv : u ≠ v) {x y : ℝ} (h : x • (p u - p o) + y • (p v - p o) = 0) :
    x = 0 ∧ y = 0 := by
  have h1 : Function.Injective ![o, u, v] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have h2 := (hp.comp_injective h1).affineIndependent_of_card_le (by simp)
  have h3 := affineIndependent_iff.1 h2 univ ![-(x + y), x, y]
    (by simp [Fin.sum_univ_three]) (by
      rw [← h]
      simp [Fin.sum_univ_three]
      module)
  exact ⟨h3 1 (mem_univ _), h3 2 (mem_univ _)⟩

private theorem minor_comp (f g : ℝ³ →ₗ[ℝ] ℝ) (o u v : ι) :
    minor (fun u => f (p u - p o)) (fun u => g (p u - p o)) u v =
      f (g (p v - p o) • (p u - p o) - g (p u - p o) • (p v - p o)) := by
  simp only [minor, map_sub, map_smul, smul_eq_mul]
  ring

/-- The planes of two different triangles with the common vertex `o` have a line in common. -/
private theorem exists_span_inf_le (hp : InGeneralPosition p) {o u v u' v' : ι} (hu : u ≠ o)
    (hv : v ≠ o) (hu' : u' ≠ o) (hv' : v' ≠ o) (huv : u ≠ v) (huv' : u' ≠ v')
    (h : ¬ (u = u' ∧ v = v' ∨ u = v' ∧ v = u')) : ∃ z : ℝ³, z ≠ 0 ∧
      Submodule.span ℝ {p u - p o, p v - p o} ⊓ Submodule.span ℝ {p u' - p o, p v' - p o} ≤
        Submodule.span ℝ {z} := by
  set S := Submodule.span ℝ {p u - p o, p v - p o}
  set S' := Submodule.span ℝ {p u' - p o, p v' - p o}
  obtain ⟨w, hw, hwS', hwu, hwv⟩ : ∃ w ≠ o, p w - p o ∈ S' ∧ w ≠ u ∧ w ≠ v := by
    by_cases h1 : u' = u ∨ u' = v
    · refine ⟨v', hv', Submodule.subset_span (by simp), fun h2 => h ?_, fun h2 => h ?_⟩
      · rcases h1 with h1 | h1
        · exact absurd (h1.trans h2.symm) huv'
        · exact .inr ⟨h2.symm, h1.symm⟩
      · rcases h1 with h1 | h1
        · exact .inl ⟨h1.symm, h2.symm⟩
        · exact absurd (h1.trans h2.symm) huv'
    · rw [not_or] at h1
      exact ⟨u', hu', Submodule.subset_span (by simp), h1.1, h1.2⟩
  have hwS : p w - p o ∉ S := fun h1 => by
    obtain ⟨x, y, h2⟩ := Submodule.mem_span_pair.1 h1
    have h3 := eq_zero_of_smul_add_smul_add_smul hp hu hv hw huv hwu.symm hwv.symm
      (x := x) (y := y) (z := -1) (by rw [h2]; module)
    exact absurd h3.2.2 (by norm_num)
  have h1 : S ⊓ S' < S' := lt_of_le_of_ne inf_le_right fun h1 => hwS (h1.symm ▸ hwS' :
    p w - p o ∈ S ⊓ S').1
  have h2 : finrank ℝ S' ≤ 2 := by
    have := finrank_span_finset_le_card (R := ℝ) ({p u' - p o, p v' - p o} : Finset ℝ³)
    rw [coe_pair] at this
    exact this.trans card_le_two
  have h3 : finrank ℝ (S ⊓ S' : Submodule ℝ ℝ³) ≤ 1 := by
    have := Submodule.finrank_lt_finrank_of_lt h1
    omega
  obtain ⟨z, hz⟩ := finrank_le_one_iff.1 h3
  by_cases hz0 : z = 0
  · refine ⟨p w - p o, fun h4 => hwS (h4 ▸ S.zero_mem), fun x hx => ?_⟩
    obtain ⟨t, ht⟩ := hz ⟨x, hx⟩
    rw [hz0, smul_zero] at ht
    have h5 : x = 0 := (congrArg Subtype.val ht).symm
    rw [h5]
    exact Submodule.zero_mem _
  · refine ⟨z, fun h4 => hz0 (Subtype.ext h4), fun x hx => ?_⟩
    obtain ⟨t, ht⟩ := hz ⟨x, hx⟩
    exact Submodule.mem_span_singleton.2 ⟨t, congrArg Subtype.val ht⟩

/-- **Generic coordinates.** For finitely many points of space in general position there are linear
coordinates such that the star of the halving triangles at each of the points is generic. -/
theorem exists_forall_isGenericStar [Fintype ι] [DecidableEq ι] (hp : InGeneralPosition p)
    (h3 : 3 ≤ Fintype.card ι) (hn : Even (Fintype.card ι + 3)) :
    ∃ f g h : ℝ³ →ₗ[ℝ] ℝ, (∀ z, f z = 0 → g z = 0 → h z = 0 → z = 0) ∧
      ∀ o, IsGenericStar (fun u => f (p u - p o)) (fun u => g (p u - p o))
        (fun u => h (p u - p o)) o (HalvingPair p o) := by
  -- the exceptional directions for `f`
  let J₀ := {a : ι × ι // a.1 ≠ a.2}
  let J₁ := {a : ι × (ι × ι) × (ι × ι) // a.2.1.1 ≠ a.1 ∧ a.2.1.2 ≠ a.1 ∧ a.2.2.1 ≠ a.1 ∧
    a.2.2.2 ≠ a.1 ∧ a.2.1.1 ≠ a.2.1.2 ∧ a.2.2.1 ≠ a.2.2.2 ∧
    ¬ (a.2.1.1 = a.2.2.1 ∧ a.2.1.2 = a.2.2.2 ∨ a.2.1.1 = a.2.2.2 ∧ a.2.1.2 = a.2.2.1)}
  choose z hz0 hz using fun a : J₁ => exists_span_inf_le hp a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1
    a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (Sum.elim (fun a : J₀ => p a.1.1 - p a.1.2) z) fun a => by
      rcases a with a | a
      · exact sub_ne_zero.2 ((hp.injective (by norm_num)).ne a.2)
      · exact hz0 a
  have hf0 : ∀ u o, u ≠ o → f (p u - p o) ≠ 0 := fun u o huo => hf (.inl ⟨(u, o), huo⟩)
  -- the horizontal directions of the planes
  let y : ι → ι → ι → ℝ³ := fun o u v =>
    f (p v - p o) • (p u - p o) - f (p u - p o) • (p v - p o)
  have hy : ∀ o u v, u ≠ o → v ≠ o → u ≠ v → y o u v ≠ 0 := fun o u v hu hv huv h0 => by
    have h1 := (eq_zero_of_smul_add_smul hp hu hv huv (x := f (p v - p o)) (y := -f (p u - p o))
      (by rw [neg_smul, ← sub_eq_add_neg]; exact h0)).1
    exact hf0 v o hv h1
  have hfy : ∀ o u v, f (y o u v) = 0 := fun o u v => by
    simp only [y, map_sub, map_smul, smul_eq_mul]
    ring
  obtain ⟨g, hg⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun a : {a : ι × ι × ι // a.2.1 ≠ a.1 ∧ a.2.2 ≠ a.1 ∧ a.2.1 ≠ a.2.2} =>
      y a.1.1 a.1.2.1 a.1.2.2) fun a => hy _ _ _ a.2.1 a.2.2.1 a.2.2.2
  have hg0 : ∀ o u v, u ≠ o → v ≠ o → u ≠ v → g (y o u v) ≠ 0 := fun o u v h1 h2 h4 =>
    hg ⟨(o, u, v), h1, h2, h4⟩
  -- the vertical direction
  obtain ⟨k, hk0, hk⟩ : ∃ k : ℝ³, k ≠ 0 ∧ ∀ z, f z = 0 → g z = 0 → ∃ t : ℝ, t • k = z := by
    obtain ⟨o, u, v, h1, h2, h4⟩ := Fintype.two_lt_card_iff.1 (Nat.lt_of_succ_le h3)
    have h5 : Function.Surjective (f.prod g) := by
      rintro ⟨r, s⟩
      have h6 := hf0 u o h1.symm
      have h7 := hg0 o u v h1.symm h2.symm h4
      refine ⟨(r / f (p u - p o)) • (p u - p o) +
        ((s - r / f (p u - p o) * g (p u - p o)) / g (y o u v)) • y o u v, Prod.ext ?_ ?_⟩
      · change f _ = r
        rw [map_add, map_smul, map_smul, hfy, smul_zero, add_zero,
          smul_eq_mul, div_mul_cancel₀ _ h6]
      · change g _ = s
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          div_mul_cancel₀ _ h7]
        ring
    have h6 := (f.prod g).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 h5, finrank_top, finrank_euclideanSpace_fin, finrank_prod,
      finrank_self] at h6
    obtain ⟨k, hk0, hk⟩ := finrank_eq_one_iff'.1 (by omega : finrank ℝ (f.prod g).ker = 1)
    refine ⟨k, fun h => hk0 (Subtype.ext h), fun z h1 h2 => ?_⟩
    obtain ⟨t, ht⟩ := hk ⟨z, LinearMap.mem_ker.2 (Prod.ext h1 h2)⟩
    exact ⟨t, congrArg Subtype.val ht⟩
  -- the differences of the slopes
  have hyS : ∀ o u v, y o u v ∈ Submodule.span ℝ {p u - p o, p v - p o} := fun o u v =>
    Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  let x : ι → ι → ι → ℝ³ := fun o u v => (g (y o u v))⁻¹ • y o u v
  have hx : ∀ a : J₁, x a.1.1 a.1.2.1.1 a.1.2.1.2 - x a.1.1 a.1.2.2.1 a.1.2.2.2 ≠ 0 :=
      fun a h1 => by
    have h2 := sub_eq_zero.1 h1
    have h4 : x a.1.1 a.1.2.1.1 a.1.2.1.2 ∈ Submodule.span ℝ {z a} :=
      hz a ⟨Submodule.smul_mem _ _ (hyS _ _ _), h2 ▸ Submodule.smul_mem _ _ (hyS _ _ _)⟩
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 h4
    have h5 : f (x a.1.1 a.1.2.1.1 a.1.2.1.2) = 0 := by
      simp only [x]
      rw [map_smul, hfy, smul_zero]
    rw [← ht, map_smul, smul_eq_mul, mul_eq_zero] at h5
    have h6 := h5.resolve_right (hf (.inr a))
    have h7 : g (x a.1.1 a.1.2.1.1 a.1.2.1.2) = 1 := by
      simp only [x]
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (hg0 _ _ _ a.2.1 a.2.2.1 a.2.2.2.2.2.1)]
    rw [← ht, h6, zero_smul, map_zero] at h7
    exact zero_ne_one h7
  obtain ⟨h, hh⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (Sum.elim (fun _ : Unit => k) fun a : J₁ =>
      x a.1.1 a.1.2.1.1 a.1.2.1.2 - x a.1.1 a.1.2.2.1 a.1.2.2.2) fun a => by
        rcases a with a | a
        · exact hk0
        · exact hx a
  have hinj : ∀ z, f z = 0 → g z = 0 → h z = 0 → z = 0 := fun z h1 h2 h4 => by
    obtain ⟨t, rfl⟩ := hk z h1 h2
    rw [map_smul, smul_eq_mul, mul_eq_zero] at h4
    rw [h4.resolve_right (hh (.inl ())), zero_smul]
  refine ⟨f, g, h, hinj, fun o => ⟨by simp, by simp, by simp, fun u hu => hf0 u o hu,
    fun u hu v hv huv => ?_, fun u hu v hv w hw h1 h2 h4 h5 => ?_,
    fun u hu v hv u' hu' v' hv' h1 h2 h4 => ?_, fun u v ⟨h1, h2, h4, h5⟩ => ⟨h2, h1, h4.symm, ?_⟩,
    fun u v h1 => ⟨h1.1, h1.2.1, h1.2.2.1⟩, fun w hw a b c h1 h2 => ?_⟩⟩
  · rw [minor_comp]
    exact hg0 o u v hu hv huv
  · -- three vectors are not in a plane
    let D : ι → ι → ℝ := minor (fun u => g (p u - p o)) fun u => f (p u - p o)
    have h6 : D v w • (p u - p o) + D w u • (p v - p o) + D u v • (p w - p o) = 0 := by
      refine hinj _ ?_ ?_ ?_
      · simp only [map_add, map_smul, smul_eq_mul, D, minor]
        ring
      · simp only [map_add, map_smul, smul_eq_mul, D, minor]
        ring
      · simp only [map_add, map_smul, smul_eq_mul, D]
        simp only [minor] at h5 ⊢
        linear_combination h5
    have h7 := (eq_zero_of_smul_add_smul_add_smul hp hu hv hw h1 h2.symm h4.symm h6).2.2
    refine hg0 o u v hu hv h1 ?_
    rw [← minor_comp]
    exact h7
  · -- different slopes
    by_contra h5
    refine hh (.inr ⟨(o, (u, v), (u', v')), hu, hv, hu', hv', h1, h2, h5⟩) ?_
    simp only [planeSlope, minor_comp] at h4
    simp only [Sum.elim_inr, x, map_sub, map_smul, smul_eq_mul]
    rw [inv_mul_eq_div, inv_mul_eq_div]
    exact sub_eq_zero.2 h4
  · rwa [pair_comm]
  · -- the interleaving lemma
    let e : ℝ³ →ₗ[ℝ] ℝ := a • f + b • g + c • h
    let e' : ℝ³ →ᵃ[ℝ] ℝ := {
      toFun x := e (x - p o)
      linear := e
      map_vadd' x v := by rw [vadd_eq_add, add_sub_assoc, map_add, vadd_eq_add] }
    have he : ∀ v, e' (p v) = a * f (p v - p o) + b * g (p v - p o) + c * h (p v - p o) :=
      fun v => by
        change e (p v - p o) = _
        simp only [e, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    have h4 : ∀ v ∉ ({o, w} : Finset ι), e' (p v) ≠ 0 := fun v hv => by
      rw [mem_insert, mem_singleton, not_or] at hv
      rw [he]
      exact h2 v hv.1 hv.2
    have h5 : ∀ v ∈ ({o, w} : Finset ι), e' (p v) = 0 := fun v hv => by
      rw [mem_insert, mem_singleton] at hv
      rw [he]
      rcases hv with rfl | rfl
      · simp
      · exact h1
    have h6 := ncard_pos_sub_ncard_neg_halvingFacets hp (T := {o, w})
      (by rw [card_pair hw.symm]) (by rwa [Nat.card_eq_fintype_card]) h5 h4
    have h7 : ∀ P : ℝ → Prop, ¬ P 0 → {v | HalvingPair p o w v ∧ P (e' (p v))} =
        {v | insert v {o, w} ∈ halvingFacets p ∧ P (e' (p v))} := fun P hP => by
      ext v
      have h8 : (insert v {o, w} : Finset ι) = {o, w, v} := by
        ext i
        simp only [mem_insert, mem_singleton]
        tauto
      simp only [Set.mem_ofPred_eq, h8]
      refine ⟨fun h9 => ⟨h9.1.2.2.2, h9.2⟩, fun h9 => ⟨⟨hw, fun h10 => ?_, fun h10 => ?_, h9.1⟩,
        h9.2⟩⟩
      · rw [h5 v (by simp [h10])] at h9
        exact hP h9.2
      · rw [h5 v (by simp [h10])] at h9
        exact hP h9.2
    simp only [← he]
    rw [h7 (0 < ·) (lt_irrefl _), h7 (· < 0) (lt_irrefl _)]
    split_ifs at h6 <;> omega

end Frame

end TopComb.KSets
