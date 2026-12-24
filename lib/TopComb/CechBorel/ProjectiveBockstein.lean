/-
Copyright (c) 2026 TopComb contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TopComb.Algebra.BorelProjectiveBockstein
public import TopComb.CechBorel.SquaresTuple

/-!
# The square `Sq¹` and the coefficients `ℤ₄`

Let `a` be a cocycle of degree `n ≥ 1` with values in `ℤ₂` on the tuples of vertices of a simplicial
complex, and let `s : ℤ₂ → ℤ₄` be the section with the values `0`, `1`. The coboundary of the
cochain `s ∘ a` with values in `ℤ₄` is `ι(a ∪ₙ₋₁ a)`, where `ι : ℤ₂ → ℤ₄` is the injection
(`CechBorel.alternating_sum_twoSection`). So `Sq¹`, the class of `a ∪ₙ₋₁ a`, is the Bockstein map
of the sequence `0 → ℤ₂ → ℤ₄ → ℤ₂ → 0`. This equation holds for the cochains, for the normalized
higher diagonals `Steenrod.ndiag`.

The proof writes both sides, on a simplex with faces `∂ᵢ`, as the sum of `∑_{i<j} a(∂ᵢ) a(∂ⱼ)` and
a linear expression `∑ᵢ lᵢ a(∂ᵢ)` with coefficients that depend on `n` only. The coefficients of
the difference are constant, because it takes cocycles to cocycles, so it is a multiple of
`∑ᵢ a(∂ᵢ) = 0`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Finset Simplicial SimplexCategory Opposite TensorProduct TopComb.Steenrod

universe u

namespace TopComb.CechBorel

local notation "𝔽" => ZMod 2

section Coefficients

/-- Every face `δᵢ` has the coefficient one in the boundary of the simplex. -/
theorem cf_δ_bd (m : ℕ) (i : Fin (m + 2)) : cf (δ i) (bd (m + 1) (ch (𝟙 ⦋m + 1⦌))) = 1 := by
  rw [bd_ch_succ, map_sum, Finset.sum_eq_single i]
  · rw [Category.comp_id, cf_self]
  · intro k _ hk
    rw [Category.comp_id]
    exact cf_ne fun e => hk (δ_injective e)
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The coefficient of `δᵢ ⊗ δⱼ` in the boundary of an element of dimension `2m + 1` of
`C(Δ[m+1]) ⊗ C(Δ[m+1])`. -/
theorem cf2_δ_δ_D {m : ℕ} (i j : Fin (m + 2)) {z : PC (m + 1)} (hz : z ∈ Nd (m + 1) (m + 1 + m)) :
    cf2 (δ i) (δ j) (D (m + 1) z) =
      cf2 (δ i) (𝟙 ⦋m + 1⦌) z + cf2 (𝟙 ⦋m + 1⦌) (δ j) z := by
  refine eq_on_Nd (cf2 (δ i) (δ j) ∘ₗ D (m + 1))
    (cf2 (δ i) (𝟙 ⦋m + 1⦌) + cf2 (𝟙 ⦋m + 1⦌) (δ j)) (fun p q f g _ _ h => ?_) hz
  have hp := Steenrod.le_of_mono f
  have hq := Steenrod.le_of_mono g
  rw [LinearMap.comp_apply, D_tmul, map_add, LinearMap.add_apply]
  simp only [cf2_tmul]
  rcases (show p = m ∧ q = m + 1 ∨ p = m + 1 ∧ q = m by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [eq_id_of_mono g, cf_dim (g := 𝟙 ⦋p + 1⦌) (by omega), cf_δ_bd, cf_self, mul_zero,
      cf_dim (f := 𝟙 ⦋p + 1⦌) (g := f) (by omega), zero_mul, zero_add, add_zero]
  · rw [eq_id_of_mono f, cf_dim (g := 𝟙 ⦋q + 1⦌) (by omega), cf_δ_bd, cf_self, zero_mul,
      zero_mul, add_zero, zero_add]

/-- The coefficients of `δᵢ ⊗ δⱼ` and `δⱼ ⊗ δᵢ` in `ndiag m (m + 2)`, `i ≠ j`, have the sum
`1 + pᵢ + pⱼ`, where `pᵢ` is the coefficient of `1 ⊗ δᵢ` in `ndiag (m + 1) (m + 2)`. -/
theorem cf2_ndiag_add (m : ℕ) {i j : Fin (m + 3)} (hij : i ≠ j) :
    cf2 (δ i) (δ j) (ndiag m (m + 2)) + cf2 (δ j) (δ i) (ndiag m (m + 2)) =
      1 + cf2 (𝟙 ⦋m + 2⦌) (δ i) (ndiag (m + 1) (m + 2)) +
        cf2 (𝟙 ⦋m + 2⦌) (δ j) (ndiag (m + 1) (m + 2)) := by
  have key : ∀ i j : Fin (m + 3), cf2 (δ i) (𝟙 ⦋m + 2⦌) (ndiag (m + 1) (m + 2)) +
      cf2 (𝟙 ⦋m + 2⦌) (δ j) (ndiag (m + 1) (m + 2)) =
        cf2 (δ i) (δ j) (ndiag m (m + 2)) + cf2 (δ j) (δ i) (ndiag m (m + 2)) +
          if i = j then 1 else 0 := by
    intro i j
    have h1 := cf2_δ_δ_D i j (show ndiag (m + 1) (m + 2) ∈ Nd (m + 1 + 1) (m + 1 + 1 + (m + 1)) from
      ndiag_mem (m + 1) (m + 2))
    rw [D_ndiag, map_add, prevFace, ndiag_self, prevSym, sym, map_add, cf2_T] at h1
    rw [← h1]
    refine congrArg (cf2 (δ i) (δ j) (ndiag m (m + 2)) +
      cf2 (δ j) (δ i) (ndiag m (m + 2)) + ·) ?_
    rw [fs_apply, map_sum]
    have h2 : ∀ k : Fin (m + 3), cf2 (δ i) (δ j) (P (δ k) (ch (𝟙 ⦋m + 1⦌) ⊗ₜ ch (𝟙 ⦋m + 1⦌))) =
        if k = i then (if i = j then 1 else 0) else 0 := by
      intro k
      rw [P_tmul, push_ch, Category.id_comp, cf2_tmul]
      by_cases hk : k = i
      · subst hk
        rw [cf_self, one_mul, ite_eq_left rfl]
        by_cases hkj : k = j
        · rw [hkj, cf_self, ite_eq_left rfl]
        · rw [cf_ne fun e => hkj (δ_injective e), ite_eq_right hkj]
      · rw [cf_ne fun e => hk (δ_injective e), zero_mul, ite_eq_right hk]
    rw [Finset.sum_congr rfl fun k _ => h2 k, Finset.sum_ite_eq' univ i,
      ite_eq_left (Finset.mem_univ i)]
  have h1 := key i j
  have h2 := key i i
  rw [ite_eq_right hij, add_zero] at h1
  rw [ite_eq_left rfl, CharTwo.add_self_eq_zero, zero_add] at h2
  rw [← h1]
  have h3 : ∀ x y z : 𝔽, x + y = 1 → x + z = 1 + y + z := by decide
  exact h3 _ _ _ h2

end Coefficients

section Product

variable {K : SSet.{u}} {a : Cochains K} {n : ℕ} (ha : ∀ m ≠ n, a m = 0)

include ha in
/-- The value of `a ⊗ a` on an element of dimension `2n` of `C(Δ[n+1]) ⊗ C(Δ[n+1])`, for a cochain
`a` of degree `n`. -/
theorem pr_eq_sum_faces (σ : K _⦋n + 1⦌) {z : PC (n + 1)} (hz : z ∈ Nd (n + 1) (n + n)) :
    pr σ a a z = ∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
      cf2 (δ i) (δ j) z * (a n (K.δ i σ) * a n (K.δ j σ)) := by
  have e : ∀ z, ∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
      cf2 (δ i) (δ j) z * (a n (K.δ i σ) * a n (K.δ j σ)) = (∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
        (cf2 (δ i) (δ j)).smulRight (a n (K.δ i σ) * a n (K.δ j σ))) z := fun z => by
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, smul_eq_mul]
  rw [e]
  refine eq_on_Nd _ _ (fun p q f g _ _ h => ?_) hz
  rw [← e, pr_tmul, ev_ch, ev_ch]
  simp only [cf2_tmul]
  by_cases hp : p = n
  · obtain rfl : q = n := by omega
    subst hp
    obtain ⟨i, rfl⟩ := eq_δ_of_mono f
    obtain ⟨j, rfl⟩ := eq_δ_of_mono g
    rw [Finset.sum_eq_single i (fun k _ hk => Finset.sum_eq_zero fun l _ => ?_)
      fun h => absurd (Finset.mem_univ _) h, Finset.sum_eq_single j (fun k _ hk => ?_)
        fun h => absurd (Finset.mem_univ _) h, cf_self, cf_self, one_mul, one_mul]
    · rfl
    · rw [cf_ne (fun e => hk (δ_injective e).symm), mul_zero, zero_mul]
    · rw [cf_ne (fun e => hk (δ_injective e).symm), zero_mul, zero_mul]
  · rw [ha p hp, Pi.zero_apply, zero_mul]
    refine (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_).symm
    rw [cf_dim hp, zero_mul, zero_mul]

end Product

/-- The extension by zero of a function on `Fin N` to `ℕ`. -/
def extendFin {N : ℕ} (b : Fin N → 𝔽) (i : ℕ) : 𝔽 := if h : i < N then b ⟨i, h⟩ else 0

/-- The extension by zero on `Fin N`. -/
theorem extendFin_val {N : ℕ} (b : Fin N → 𝔽) (i : Fin N) : extendFin b i = b i :=
  dite_eq_left i.2

/-- Sums over the extension by zero. -/
theorem sum_range_extendFin {M : Type*} [AddCommMonoid M] {N : ℕ} (b : Fin N → 𝔽)
    (f : ℕ → 𝔽 → M) : ∑ i ∈ range N, f i (extendFin b i) = ∑ i : Fin N, f i (b i) := by
  rw [Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => by rw [extendFin_val]

/-- **The product `a ∪ₙ₋₁ a` of a cocycle of degree `n = m + 1`** on a simplex is the sum of
`∑_{i<j} a(∂ᵢ) a(∂ⱼ)` and a linear expression in the values `a(∂ᵢ)` whose coefficients depend on
`n` only. -/
theorem exists_cupWith_eq (m : ℕ) : ∃ l : ℕ → 𝔽, ∀ {K : SSet.{u}} {a : Cochains K},
    (∀ k ≠ m + 1, a k = 0) → cobd a = 0 → ∀ σ : K _⦋m + 2⦌,
      cupWith ndiag m a a (m + 2) σ =
        ∑ j ∈ range (m + 3), extendFin (fun i => a (m + 1) (K.δ i σ)) j *
          ∑ i ∈ range j, extendFin (fun i => a (m + 1) (K.δ i σ)) i +
            ∑ i ∈ range (m + 3), l i * extendFin (fun i => a (m + 1) (K.δ i σ)) i := by
  let c : ℕ → ℕ → 𝔽 := fun i j => extendFin (N := m + 3) (fun i' => extendFin (N := m + 3)
    (fun j' => cf2 (δ i') (δ j') (ndiag m (m + 2))) j) i
  let p : ℕ → 𝔽 := extendFin (N := m + 3) fun i => cf2 (𝟙 ⦋m + 2⦌) (δ i) (ndiag (m + 1) (m + 2))
  have hcv : ∀ i j : Fin (m + 3), c i j = cf2 (δ i) (δ j) (ndiag m (m + 2)) := fun i j =>
    (extendFin_val _ i).trans (extendFin_val _ j)
  refine ⟨fun i => c i i + p i, fun {K a} ha hda σ => ?_⟩
  set b := extendFin (fun i : Fin (m + 3) => a (m + 1) (K.δ i σ)) with hb
  have hbv : ∀ i : Fin (m + 3), b i = a (m + 1) (K.δ i σ) := fun i => extendFin_val _ i
  have hb0 : ∑ i ∈ range (m + 3), b i = 0 := by
    rw [Finset.sum_range, Finset.sum_congr rfl fun i _ => hbv i]
    exact congrFun (congrFun hda (m + 2)) σ
  rw [← quadratic_sum b p c (m + 3) (fun i hi j hj hij => ?_) hb0]
  · refine (pr_eq_sum_faces (n := m + 1) ha σ (by
      rw [show m + 1 + (m + 1) = m + 1 + 1 + m by omega]
      exact ndiag_mem m (m + 2))).trans ?_
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun j _ => by rw [hcv, hbv, hbv]
  · have h := cf2_ndiag_add m (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) fun h => hij (congrArg Fin.val h)
    rw [← hcv, ← hcv, ← extendFin_val (N := m + 3)
      (fun i => cf2 (𝟙 ⦋m + 2⦌) (δ i) (ndiag (m + 1) (m + 2))) ⟨i, hi⟩,
      ← extendFin_val (N := m + 3)
      (fun i => cf2 (𝟙 ⦋m + 2⦌) (δ i) (ndiag (m + 1) (m + 2))) ⟨j, hj⟩] at h
    exact h

/-- The coboundary of the section `s ∘ a` for a cocycle `a` of degree `n = m + 1`, up to a linear
expression in the values of `a` whose coefficients depend on `n` only. -/
theorem exists_alternating_sum_eq (m : ℕ) : ∃ l : ℕ → 𝔽, ∀ {K : SSet.{u}} {a : Cochains K},
    (∀ k ≠ m + 1, a k = 0) → cobd a = 0 → ∀ σ : K _⦋m + 2⦌,
      ∑ i : Fin (m + 3), (-1) ^ (i : ℕ) * twoSection (a (m + 1) (K.δ i σ)) =
        twoInclusion (cupWith ndiag m a a (m + 2) σ +
          ∑ i : Fin (m + 3), l i * a (m + 1) (K.δ i σ)) := by
  obtain ⟨l, hl⟩ := exists_cupWith_eq.{u} m
  refine ⟨fun i => i + l i, fun {K a} ha hda σ => ?_⟩
  have h1 := alternating_sum_four (extendFin fun i => a (m + 1) (K.δ i σ)) (m + 3)
  have hb0 : ∑ i ∈ range (m + 3), extendFin (fun i => a (m + 1) (K.δ i σ)) i = 0 := by
    rw [sum_range_extendFin (fun i => a (m + 1) (K.δ i σ)) fun _ x => x]
    exact congrFun (congrFun hda (m + 2)) σ
  rw [hb0, twoSection_zero, zero_add,
    sum_range_extendFin (fun i => a (m + 1) (K.δ i σ)) fun i x => (-1) ^ i * twoSection x] at h1
  rw [h1, hl ha hda σ, ← sum_range_extendFin (fun i => a (m + 1) (K.δ i σ))
    fun i x => ((i : 𝔽) + l i) * x]
  refine congrArg _ ?_
  simp only [add_mul, Finset.sum_add_distrib]
  have h : ∀ x y z : 𝔽, x + y = x + z + (y + z) := by decide
  exact h _ _ _

section Test

variable {W : Type u} {K : PreAbstractSimplicialComplex W}

/-- The coboundary of a coboundary vanishes, for functions on tuples with values in `ℤ₄`. -/
theorem alternating_sum_alternating_sum {n : ℕ} (f : Tuple K n → ZMod 4) (w : Tuple K (n + 2)) :
    ∑ k : Fin (n + 3), (-1) ^ (k : ℕ) * ∑ i : Fin (n + 2),
      (-1) ^ (i : ℕ) * f ((w.comp k.succAbove).comp i.succAbove) = 0 := by
  let c : cochains (G := PUnit.{1}) K ⊥ (trivialCoeff PUnit.{1}
      (ModuleCat.of (ZMod 4) (ULift.{u} (ZMod 4)))) n :=
    ⟨fun x => ULift.up (f x), fun _ x y h => congrArg (fun z => ULift.up (f z)) (Subtype.ext h),
      fun _ ⟨_, hs, _⟩ => hs.elim⟩
  have h := congrArg ULift.down (congrFun (congrArg Subtype.val (coboundary_coboundary c)) w)
  refine Eq.trans ?_ h
  rw [coboundary_apply]
  refine Eq.trans ?_ (map_sum (ULift.moduleEquiv (R := ZMod 4) (M := ZMod 4)).toLinearMap _ _).symm
  refine Finset.sum_congr rfl fun k _ => congrArg ((-1) ^ (k : ℕ) * ·) ?_
  exact (map_sum (ULift.moduleEquiv (R := ZMod 4) (M := ZMod 4)).toLinearMap _ _).symm

/-- The map `Fin.succAbove k` is the face map `omitAt k`. -/
theorem val_succAbove {n : ℕ} (k : Fin (n + 1)) (t : Fin n) :
    (k.succAbove t : ℕ) = omitAt k t := by
  unfold Fin.succAbove omitAt
  simp only [Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> rfl

/-- Signs do not change the elements of the image of `ℤ₂` in `ℤ₄`. -/
theorem neg_one_pow_twoInclusion (k : ℕ) (x : 𝔽) : (-1) ^ k * twoInclusion x = twoInclusion x := by
  rcases Nat.even_or_odd k with h | h
  · rw [h.neg_one_pow, one_mul]
  · rw [h.neg_one_pow, neg_one_mul, neg_twoInclusion]

end Test

/-- **The square `Sq¹` is the Bockstein map**, on cochains: for a cocycle `a` of degree
`n = m + 1` with values in `ℤ₂` on the tuples of a complex, the coboundary of the cochain `s ∘ a`
with values in `ℤ₄` is the image of `a ∪ₙ₋₁ a`. -/
theorem alternating_sum_twoSection (m : ℕ) {W : Type u} {K : PreAbstractSimplicialComplex W}
    {a : Cochains (tupleSet K)} (ha : ∀ k ≠ m + 1, a k = 0) (hda : cobd a = 0)
    (σ : Tuple K (m + 2)) :
    ∑ i : Fin (m + 3), (-1) ^ (i : ℕ) * twoSection (a (m + 1) (σ.comp i.succAbove)) =
      twoInclusion (cupWith ndiag m a a (m + 2) σ) := by
  obtain ⟨l, hl⟩ := exists_alternating_sum_eq.{u} m
  -- the coefficients are constant
  have hconst : ∀ v < m + 2, l v + l (v + 1) = 0 := by
    intro v hv
    let K₀ : PreAbstractSimplicialComplex (ULift.{u} ℕ) := ⊤
    have hspan : ∀ {n : ℕ} (w : Fin n → ULift.{u} ℕ) (_ : 0 < n), Spans K₀ w := fun {n} w hn =>
      ⟨Finset.univ.image w, ⟨w ⟨0, hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
        fun i => Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    let σ₀ : Tuple K₀ (m + 3) := ⟨fun t => ULift.up t, hspan _ (Nat.succ_pos _)⟩
    let x : Cochains (tupleSet K₀) := Pi.single m fun w : Tuple K₀ m =>
      if ∀ t : Fin (m + 1), (w.1 t).down = omitThree v t then 1 else 0
    have hx : ∀ k ≠ m + 1, cobd x k = 0 := fun k hk => by
      cases k with
      | zero => rfl
      | succ k =>
        funext τ
        refine (cobd_succ_apply x k τ).trans (Finset.sum_eq_zero fun j _ => ?_)
        rw [show x k = 0 from Pi.single_eq_of_ne (by omega) _]
        rfl
    have h1 : ∀ k : Fin (m + 4), (-1) ^ (k : ℕ) * ∑ i : Fin (m + 3), (-1) ^ (i : ℕ) *
        twoSection (cobd x (m + 1) ((σ₀.comp k.succAbove).comp i.succAbove)) =
          twoInclusion (cupWith ndiag m (cobd x) (cobd x) (m + 2) (σ₀.comp k.succAbove) +
            ∑ i : Fin (m + 3), l i * cobd x (m + 1) ((σ₀.comp k.succAbove).comp i.succAbove)) :=
      fun k => (congrArg _ (hl hx (cobd_cobd x) (σ₀.comp k.succAbove))).trans
        (neg_one_pow_twoInclusion _ _)
    have h2 := alternating_sum_alternating_sum (fun w => twoSection (cobd x (m + 1) w)) σ₀
    rw [Finset.sum_congr rfl fun k _ => h1 k, ← map_sum, Finset.sum_add_distrib] at h2
    have h3 : ∑ k : Fin (m + 4), cupWith ndiag m (cobd x) (cobd x) (m + 2) (σ₀.comp k.succAbove) =
        0 := congrFun (congrFun (cobd_cupWith_self _ ndiag_rel m (cobd x) (cobd_cobd x)) (m + 3)) σ₀
    rw [h3, zero_add] at h2
    have h4 := twoInclusion_injective (h2.trans (map_zero _).symm)
    refine (sum_triple_faces l (n := m + 1) hv).symm.trans (Eq.trans ?_ h4)
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => congrArg (l i * ·) ?_
    rw [Finset.sum_range]
    refine ((cobd_succ_apply x m ((σ₀.comp k.succAbove).comp i.succAbove)).trans ?_).symm
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show x m = _ from Pi.single_eq_same _ _]
    refine if_congr ⟨fun h t ht => ?_, fun h t => ?_⟩ rfl rfl
    · have := h ⟨t, ht⟩
      change ((k.succAbove (i.succAbove (j.succAbove ⟨t, ht⟩)) : Fin _) : ℕ) = _ at this
      rwa [val_succAbove, val_succAbove, val_succAbove] at this
    · change ((k.succAbove (i.succAbove (j.succAbove t)) : Fin _) : ℕ) = _
      rw [val_succAbove, val_succAbove, val_succAbove]
      exact h t t.2
  have hl0 : ∀ v < m + 3, l v = l 0 := by
    intro v
    induction v with
    | zero => exact fun _ => rfl
    | succ v ih =>
      intro hv
      have h := hconst v (by omega)
      rw [ih (by omega)] at h
      exact (CharTwo.add_eq_zero.1 h).symm
  refine (hl ha hda σ).trans (congrArg _ ?_)
  rw [Finset.sum_congr rfl fun i _ => by rw [hl0 i i.2], ← Finset.mul_sum]
  have h0 : ∑ i : Fin (m + 3), a (m + 1) ((tupleSet K).δ i σ) = 0 :=
    congrFun (congrFun hda (m + 2)) σ
  rw [h0, mul_zero, add_zero]

end TopComb.CechBorel
