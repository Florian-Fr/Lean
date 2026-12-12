module

public import TopComb.Tverberg.MultiRadon
public import TopComb.Index.Dihedral.ExistsZero

@[expose] public section

/-!
# Two Radon pairs avoiding a family, by the dihedral index

Theorems 5.1 and 6.1 of arXiv:2210.15423 (F. Frick, S. Murray, S. Simon, L. Stemmler, *Transversal
generalizations of hyperplane equipartitions*) in the form of
`TopComb.exists_radonPairs_of_admissibleOdd`, for `k = 2`: let `F` be a family of subsets of the
vertex set `[n + 1]` of `Δ_n` with `χ(KG^4(F)) ≤ m`, and `f : Δ_n → ℝ^d` continuous. If shielded
`D₄`-maps `(S^{c+d+1})² → U₂^{⊕m} ⊕ (ℝ^{d+1})²` have zeros (for `Dihedral.Admissible m c` by
`TopComb.Dihedral.exists_zero`, the two-hyperplane results of P. V. M. Blagojević,
F. Frick, A. Haase and G. M. Ziegler, arXiv:1509.02959, arXiv:1502.02975) and `n ≥ d + c + 1`,
then there are two Radon pairs `(σ_t, τ_t)` for `f` such that no member of `F` lies in an
intersection `σ_1^± ∩ σ_2^±`.

The test map is that of `exists_radonPairs_of_admissibleOdd` on `(S^{c+d+1})²`, with the points
of the sphere read in the first `c + d + 2` coordinates of `ℝ^{n+1}` (`padCoord`): the family part
`familyMap` and the Radon part `radonCoord` on each factor. It is equivariant for the swap of the
factors (`familyMap_comp_perm`), and on the diagonal its `walsh11`-coordinates are nonnegative
(`walsh11_familyMap_nonneg`): the intersections `σ_1^+ ∩ σ_2^-` and `σ_1^- ∩ σ_2^+` are empty
there, so only the side weights of the patterns `(0, 0)` and `(1, 1)` survive.
-/

noncomputable section

open Finset

namespace TopComb

open Products Dihedral

section Swap

variable {k n m : ℕ} {F : Set (Finset (Fin (n + 1)))} {col : Finset (Fin (n + 1)) → ℕ}

/-- A permutation of the factors permutes the sign patterns. -/
theorem sideWeight_comp_perm (z : Fin k → Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin k))
    (β : Fin k → ZMod 2) (v : Fin (n + 1)) :
    sideWeight (z ∘ σ) β v = sideWeight z (β ∘ σ.symm) v := by
  unfold sideWeight
  exact Fintype.prod_equiv σ _ _ fun t => by simp

theorem familyValue_comp_perm (z : Fin k → Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin k))
    (l : Fin m) (β : Fin k → ZMod 2) :
    familyValue F col (z ∘ σ) l β = familyValue F col z l (β ∘ σ.symm) := by
  simp only [familyValue, sideWeight_comp_perm]

/-- A permutation of the factors permutes the coordinates of the family part. -/
theorem familyMap_comp_perm (z : Fin k → Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin k))
    (l : Fin m) (β : Fin k → ZMod 2) :
    familyMap F col (z ∘ σ) l β = familyMap F col z l (β ∘ σ.symm) := by
  simp only [familyMap, familyValue_comp_perm]
  congr 2
  exact Fintype.sum_equiv (σ.arrowCongr (Equiv.refl (ZMod 2))) _ _ fun _ => rfl

end Swap

section Shield

variable {n m : ℕ} {F : Set (Finset (Fin (n + 1)))} {col : Finset (Fin (n + 1)) → ℕ}

/-- On the diagonal, the side weights of the patterns `(0, 1)` and `(1, 0)` vanish. -/
theorem sideWeight_eq_zero_of_diag {z : Fin 2 → Fin (n + 1) → ℝ} (hz : z 1 = z 0)
    {β : Fin 2 → ZMod 2} (hβ : β 0 ≠ β 1) (v : Fin (n + 1)) : sideWeight z β v = 0 := by
  by_contra h
  have hpos := (sideWeight_pos_iff z β v).1 (lt_of_le_of_ne (sideWeight_nonneg _ _ _) (Ne.symm h))
  have h0 := hpos 0
  have h1 := hpos 1
  rw [hz, walshSign_ne _ _ hβ.symm] at h1
  linarith

theorem familyValue_eq_zero_of_diag (hF : ∅ ∉ F) {z : Fin 2 → Fin (n + 1) → ℝ} (hz : z 1 = z 0)
    {β : Fin 2 → ZMod 2} (hβ : β 0 ≠ β 1) (l : Fin m) : familyValue F col z l β = 0 := by
  classical
  refine Finset.sum_eq_zero fun A hA => ?_
  have hAF : A ∈ F := (Finset.mem_filter.1 hA).2.1
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.2 fun h => hF (h ▸ hAF)
  exact Finset.prod_eq_zero hv (sideWeight_eq_zero_of_diag hz hβ v)

/-- **The sign shield of the family part**: on the diagonal, the `walsh11`-coordinates are
nonnegative. -/
theorem walsh11_familyMap_nonneg (hF : ∅ ∉ F) {z : Fin 2 → Fin (n + 1) → ℝ} (hz : z 1 = z 0)
    (l : Fin m) : 0 ≤ walsh11 (familyMap F col z l) := by
  have hs : ∑ β : Fin 2 → ZMod 2, walshSign (∑ i ∈ univ, β i) = 0 := by
    simpa [Fin.sum_univ_two] using sum_walshSign_add
  have hself : ∀ a : ZMod 2, a + a = 0 := by decide
  simp only [walsh11, walsh, familyMap, mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, hs, zero_mul, sub_zero]
  refine Finset.sum_nonneg fun β _ => ?_
  rw [Fin.sum_univ_two]
  by_cases hβ : β 0 = β 1
  · rw [hβ, hself, walshSign_zero, one_mul]
    exact familyValue_nonneg _ _ _
  · rw [familyValue_eq_zero_of_diag hF hz hβ, mul_zero]

/-- A coloring of `KG^4(F)` excludes the empty set from `F`. -/
theorem empty_notMem_of_familyColorable (hF : FamilyColorable 4 m F) : ∅ ∉ F := by
  obtain ⟨col, -, hprop⟩ := hF
  intro h
  obtain ⟨i, j, hij⟩ := hprop (fun _ => ∅) (fun _ => h) fun _ _ _ => Finset.disjoint_empty_left _
  exact hij rfl

end Shield

section Pad

variable {N n : ℕ}

/-- The coordinates of the points `x_t ∈ S^N` in `ℝ^{n+1}`, padded by zeros. -/
def padCoord (n : ℕ) (x : Fin 2 → Examples.Sphere N) (t : Fin 2) (v : Fin (n + 1)) : ℝ :=
  if hv : v.val < N + 1 then (x t : EuclideanSpace ℝ (Fin (N + 1))) ⟨v.val, hv⟩ else 0

theorem continuous_padCoord (t : Fin 2) (v : Fin (n + 1)) :
    Continuous fun x : Fin 2 → Examples.Sphere N => padCoord n x t v := by
  by_cases hv : v.val < N + 1
  · simp only [padCoord, hv, ↓reduceDIte]
    exact (EuclideanSpace.proj _).continuous.comp (continuous_subtype_val.comp (continuous_apply t))
  · simp only [padCoord, hv, ↓reduceDIte]
    exact continuous_const

theorem padCoord_update_neg (x : Fin 2 → Examples.Sphere N) (i : Fin 2) :
    padCoord n (Function.update x i (-x i)) =
      Function.update (padCoord n x) i (-padCoord n x i) := by
  funext t v
  by_cases hti : t = i
  · subst hti
    simp only [Function.update_self, Pi.neg_apply]
    unfold padCoord
    split_ifs <;> simp
  · simp [padCoord, Function.update_of_ne hti]

theorem padCoord_comp (x : Fin 2 → Examples.Sphere N) (σ : Equiv.Perm (Fin 2)) :
    padCoord n (x ∘ σ) = padCoord n x ∘ σ := rfl

theorem padCoord_ne_zero (hN : N ≤ n) (x : Fin 2 → Examples.Sphere N) (t : Fin 2) :
    padCoord n x t ≠ 0 := by
  intro h0
  have hx : (x t : EuclideanSpace ℝ (Fin (N + 1))) = 0 := by
    ext w
    have h := congrFun h0 ⟨w.val, by omega⟩
    simpa [padCoord, w.isLt] using h
  have := (x t).2
  simp [hx] at this

end Pad

/-- **Two Radon pairs avoiding a family from the dihedral index.** If every shielded `D₄`-map
`(S^{c+d+1})² → U₂^{⊕m} ⊕ (ℝ^{d+1})²` has a zero, `n ≥ d + c + 1`, `χ(KG^4(F)) ≤ m` and
`f : Δ_n → ℝ^d` is continuous, then there are two pairs of disjoint faces `(σ_t, τ_t)` with
`f(σ_t) ∩ f(τ_t) ≠ ∅` such that no member of `F` lies in an intersection `σ_1^± ∩ σ_2^±`. -/
theorem exists_two_radonPairs_of_exists_zero {m c d n : ℕ}
    (hZ : ∀ (F : Pt (c + (d + 1)) → Fin m → (Fin 2 → ZMod 2) → ℝ)
      (G : Pt (c + (d + 1)) → Fin 2 → Fin (d + 1) → ℝ), IsD4Map F G → IsShielded F →
        ∃ x, x ∈ zeroSet F G)
    (hn : d + c + 1 ≤ n) (F : Set (Finset (Fin (n + 1)))) (hF : FamilyColorable 4 m F)
    (f : (Fin (n + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex n)) :
    ∃ σ τ : Fin 2 → Finset (Fin (n + 1)),
      (∀ t, Disjoint (σ t) (τ t) ∧ (f '' face (σ t) ∩ f '' face (τ t)).Nonempty) ∧
        ∀ s : Fin 2 → Bool, ∀ A ∈ F, ¬ ∀ t, A ⊆ if s t then σ t else τ t := by
  have hempty := empty_notMem_of_familyColorable hF
  obtain ⟨col, hcol, hprop⟩ := hF
  let Fm (x : Pt (c + (d + 1))) : Fin m → (Fin 2 → ZMod 2) → ℝ := familyMap F col (padCoord n x)
  let Gm (x : Pt (c + (d + 1))) : Fin 2 → Fin (d + 1) → ℝ := fun i => radonCoord f (padCoord n x i)
  have hD4 : IsD4Map Fm Gm :=
    { continuous_F := continuous_familyMap continuous_padCoord
      continuous_G := continuous_pi fun i => (continuous_radonCoord hf).comp
        (continuous_pi fun v => continuous_padCoord i v)
      sum_eq_zero := fun x l => sum_familyMap _ l
      F_negAt := fun x i l β => by
        simp only [Fm, padCoord_update_neg, familyMap_update_neg]
      G_negAt := fun x i i' k => by
        simp only [Gm, padCoord_update_neg]
        by_cases hi : i' = i
        · subst hi
          simp [radonCoord_neg]
        · simp [hi]
      F_swap := fun x l β => by
        simp only [Fm, padCoord_comp, familyMap_comp_perm, Equiv.symm_swap]
      G_swap := fun x i k => rfl }
  have hsh : IsShielded Fm := fun x hx l =>
    walsh11_familyMap_nonneg hempty (by funext v; simp only [padCoord, hx]) l
  obtain ⟨x, hFx, hGx⟩ := hZ Fm Gm hD4 hsh
  exact radonPairs_of_zero hcol hprop (padCoord_ne_zero (by omega) x) hFx
    fun t => congrFun hGx t

/-- **Two Radon pairs avoiding a family** for `m = 2^s` (Theorems 5.1 and 6.1 of
arXiv:2210.15423 at `m = 2^s`, `c = 3·2^{s−1}`): if `χ(KG^4(F)) ≤ 2^s`, `n ≥ d + 3·2^{s−1} + 1`
and `f : Δ_n → ℝ^d` is continuous, then there are two Radon pairs for `f` such that no member of
`F` lies in an intersection `σ_1^± ∩ σ_2^±`. -/
theorem exists_two_radonPairs_two_pow {s m c d n : ℕ} (hs : 1 ≤ s) (hm : m = 2 ^ s)
    (hc : c = 3 * 2 ^ (s - 1)) (hn : d + c + 1 ≤ n) (F : Set (Finset (Fin (n + 1))))
    (hF : FamilyColorable 4 m F) (f : (Fin (n + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Simplex n)) :
    ∃ σ τ : Fin 2 → Finset (Fin (n + 1)),
      (∀ t, Disjoint (σ t) (τ t) ∧ (f '' face (σ t) ∩ f '' face (τ t)).Nonempty) ∧
        ∀ s : Fin 2 → Bool, ∀ A ∈ F, ¬ ∀ t, A ⊆ if s t then σ t else τ t :=
  exists_two_radonPairs_of_exists_zero (fun F G hFG hsh =>
    exists_zero_two_pow hs hm hc F G hFG.continuous_F hFG.continuous_G hFG.sum_eq_zero
      hFG.F_negAt hFG.G_negAt hFG.F_swap hFG.G_swap hsh) hn F hF f hf

/-- **Two Radon pairs avoiding a family** (Theorems 5.1 and 6.1 of arXiv:2210.15423, in the form of
`exists_radonPairs_of_admissibleOdd`): for `m = 2^s`, `c = 3·2^{s−1}` or `m = 2^s + 1`,
`c = 3·2^{s−1} + 2`, if `χ(KG^4(F)) ≤ m`, `n ≥ d + c + 1` and `f : Δ_n → ℝ^d` is continuous, then
there are two Radon pairs for `f` such that no member of `F` lies in an intersection
`σ_1^± ∩ σ_2^±`. -/
theorem exists_two_radonPairs_dihedral {m c d n : ℕ} (h : Dihedral.Admissible m c)
    (hn : d + c + 1 ≤ n) (F : Set (Finset (Fin (n + 1)))) (hF : FamilyColorable 4 m F)
    (f : (Fin (n + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex n)) :
    ∃ σ τ : Fin 2 → Finset (Fin (n + 1)),
      (∀ t, Disjoint (σ t) (τ t) ∧ (f '' face (σ t) ∩ f '' face (τ t)).Nonempty) ∧
        ∀ s : Fin 2 → Bool, ∀ A ∈ F, ¬ ∀ t, A ⊆ if s t then σ t else τ t :=
  exists_two_radonPairs_of_exists_zero (fun F G hFG hsh =>
    exists_zero h F G hFG.continuous_F hFG.continuous_G hFG.sum_eq_zero
      hFG.F_negAt hFG.G_negAt hFG.F_swap hFG.G_swap hsh) hn F hF f hf

end TopComb
