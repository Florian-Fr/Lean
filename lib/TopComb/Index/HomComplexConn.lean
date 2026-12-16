module

public import TopComb.Index.HomComplex
public import TopComb.Index.Relations
public import TopComb.Connectivity.DeletedProduct

@[expose] public section

/-!
# Connectivity of Hom complexes between complete graphs

A point of `Hom(K_r, K_n)` is an `r`-tuple of probability vectors on the `n` colours with pairwise
disjoint supports, so `Hom(K_r, K_n)` is the deleted product `(Δ_{n-1})^{×r}_Δ`
(`HomComplex.homSet_top_completeGraph`, `HomComplex.homeomorphDP`; Remark 4.4 of
arXiv:math/0310056); the exchange of the vertices `0` and `1` of `K_r` is the transposition
`(0 1) ∈ 𝔖_r` (`HomComplex.homeomorphDP_neg_one_smul`).

* `HomK.connGE_complete`, `HomK.not_connGE_complete`, `HomK.conn_complete`:
  `conn Hom(K_{m+2}, K_{m+d+2}) = d - 1` (the connectivity in Proposition 4.5 of
  arXiv:math/0310056). The lower bound is the connectivity of the deleted product
  (`DeletedProduct.connGE_DP`, Bárány–Shlosman–Szűcs; Theorem 3.4 of arXiv:1605.07321); the upper
  bound comes from the index: a `d`-connected free ℤ/2-space has coindex at least `d + 1`, while
  `ind Hom(K_{m+2}, K_{m+d+2}) = d` (`HomK.indexLE_complete`).
* `DeletedProduct.conn_eq`, `DeletedProduct.conn_X_eq`: `conn (Δ_N)^{×r}_Δ = N - r` for
  `2 ≤ r ≤ N + 1`.
* `DeletedProduct.DP` carries the action of `𝔖_C = Equiv.Perm C` by permuting the factors,
  `(σ • x) i = x (σ⁻¹ i)` (`DeletedProduct.permSMul`); it is free
  (`DeletedProduct.isFreeAction`).
* `HomK.sphereHomeomorph`: `Hom(K₂, K_{d+2}) ≅ S^d`, by `x ↦ (x₀ - x₁)/‖x₀ - x₁‖` on the first
  `d + 1` coordinates, taking the exchange of the two vertices to the antipodal map
  (`HomK.sphereHomeomorph_neg_one_smul`); `DeletedProduct.sphereHomeomorph`:
  `(Δ_{d+1})^{×2}_Δ ≅ S^d`, taking the exchange of the factors to the antipodal map.

## References

* E. Babson, D. N. Kozlov, *Complexes of graph homomorphisms*, Israel J. Math. 152 (2006),
  285–312, arXiv:math/0310056: Proposition 4.3 (`Hom(K₂, K_{n+1})` is the boundary of a polytope,
  the flip being the central symmetry), Remark 4.4 (the deleted product), Proposition 4.5 (the
  homotopy type and the connectivity of `Hom(K_m, K_n)`).
* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Proposition 19.8, p. 329
  (`Hom(K₂, K_{n+1})` is the boundary of `Δ^n + (-Δ^n)`, equivariantly), Definition 19.9 and the
  remark after it, p. 331 (the deleted product), Theorem 19.10, p. 331.
* J. Matoušek, *Using the Borsuk–Ulam Theorem*, Springer, 2003: Exercise 5.4.3(c), p. 112
  (`(σ^d)^{×2}_Δ ≅ S^{d-1}`), Section 6.3, p. 158 (the free action).
* P. V. M. Blagojević, G. M. Ziegler, *Beyond the Borsuk–Ulam theorem: the topological Tverberg
  story*, arXiv:1605.07321: Section 3.2.1 (the free action), Theorem 3.4 (the connectivity).
-/

noncomputable section

open Finset

namespace TopComb.DeletedProduct

/-! ### The action of the symmetric group on the deleted product -/

variable {V C : Type} [Fintype V]

/-- `σ ∈ 𝔖_C` permutes the factors of the deleted product: `(σ • x) i = x (σ⁻¹ i)`
(Section 3.2.1 of arXiv:1605.07321). -/
def permSMul (σ : Equiv.Perm C) (x : DP V C) : DP V C :=
  ⟨fun i => x.val (σ⁻¹ i), fun i => x.2.1 (σ⁻¹ i), fun i j hij w =>
    x.2.2 (σ⁻¹ i) (σ⁻¹ j) (fun h => hij (σ⁻¹.injective h)) w⟩

instance : MulAction (Equiv.Perm C) (DP V C) where
  smul := permSMul
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem perm_smul_val (σ : Equiv.Perm C) (x : DP V C) (i : C) :
    (σ • x).val i = x.val (σ⁻¹ i) := rfl

instance : ContinuousConstSMul (Equiv.Perm C) (DP V C) := by
  refine ⟨fun σ => ?_⟩
  change Continuous (permSMul σ)
  have hc : Continuous fun x : DP V C => fun i => x.val (σ⁻¹ i) :=
    continuous_pi fun i => (continuous_apply (σ⁻¹ i)).comp continuous_subtype_val
  exact hc.subtype_mk _

/-- **The action of `𝔖_C` on the deleted product is free** (Section 3.2.1 of arXiv:1605.07321;
Matoušek, *Using the Borsuk–Ulam Theorem*, Section 6.3, p. 158): the factors have nonempty
pairwise disjoint supports, so no two of them are equal. -/
theorem isFreeAction : IsFreeAction (Equiv.Perm C) (DP V C) := by
  intro σ x h
  ext i
  by_contra hne
  have hx : x.val i = x.val (σ i) := by
    have := congrFun (congrArg Subtype.val h) (σ i)
    simpa [perm_smul_val] using this
  obtain ⟨w, hw⟩ : ∃ w, x.val i w ≠ 0 := by
    by_contra! h0
    have := (x.2.1 i).2
    simp [h0] at this
  rcases x.2.2 i (σ i) (Ne.symm hne) w with h' | h'
  · exact hw h'
  · exact hw (hx ▸ h')

end TopComb.DeletedProduct

namespace TopComb.HomComplex

open Examples

/-! ### `Hom(K_r, K_n)` is the deleted product of the simplex -/

/-- **`Hom(K_C, K_V)` is the deleted product of the simplex on `V`**: the tuples of probability
vectors on `V` indexed by `C` with pairwise disjoint supports (Remark 4.4 of arXiv:math/0310056;
Kozlov, *Combinatorial Algebraic Topology*, Definition 19.9 and the remark after it, p. 331). -/
theorem homSet_top_completeGraph {V C : Type} [Fintype V] :
    homSet (⊤ : SimpleGraph C) (SimpleGraph.completeGraph V) = DeletedProduct.DP V C := by
  ext x
  simp only [homSet, DeletedProduct.DP, Set.mem_ofPred_eq, SimpleGraph.top_adj,
    SimpleGraph.completeGraph_eq_top]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun i => ⟨h0 i, h1 i⟩, fun i j hij w => ?_⟩
    by_contra h
    simp only [not_or] at h
    exact h2 i j hij w w h.1 h.2 rfl
  · rintro ⟨h0, h2⟩
    refine ⟨fun i w => (h0 i).1 w, fun i => (h0 i).2, fun a b hab u w hu hw huw => ?_⟩
    subst huw
    rcases h2 a b hab u with h | h
    exacts [hu h, hw h]

/-- `Hom(K_{m+2}, K_n) ≅ (Δ_{n-1})^{×(m+2)}_Δ`. -/
def homeomorphDP (m n : ℕ) :
    HomK m (SimpleGraph.completeGraph (Fin n)) ≃ₜ DeletedProduct.DP (Fin n) (Fin (m + 2)) :=
  Homeomorph.setCongr homSet_top_completeGraph

@[simp] theorem homeomorphDP_apply_val {m n : ℕ} (x : HomK m (SimpleGraph.completeGraph (Fin n))) :
    (homeomorphDP m n x).val = x.pt := rfl

/-- The exchange of the vertices `0` and `1` of `K_{m+2}` is the transposition `(0 1)` of the
factors of the deleted product. -/
theorem homeomorphDP_neg_one_smul {m n : ℕ} (x : HomK m (SimpleGraph.completeGraph (Fin n))) :
    homeomorphDP m n ((-1 : ℤˣ) • x) = Equiv.swap (0 : Fin (m + 2)) 1 • homeomorphDP m n x := by
  apply Subtype.ext
  funext i
  rw [DeletedProduct.perm_smul_val, Equiv.swap_inv]
  simp

namespace HomK

/-! ### The connectivity of `Hom(K_{m+2}, K_n)` -/

/-- **`Hom(K_{m+2}, K_{m+d+2})` is `(d - 1)`-connected** (the connectivity in Proposition 4.5 of
arXiv:math/0310056; Kozlov, *Combinatorial Algebraic Topology*, Theorem 19.10): it is the deleted
product `(Δ_{m+d+1})^{×(m+2)}_Δ` (Bárány–Shlosman–Szűcs; Theorem 3.4 of arXiv:1605.07321,
`DeletedProduct.connGE_DP`). -/
theorem connGE_complete (m d : ℕ) :
    ConnGE (HomK m (SimpleGraph.completeGraph (Fin (m + d + 2)))) ((d : ℤ) - 1) := by
  have := DeletedProduct.connGE_DP (V := Fin (m + d + 2)) (C := Fin (m + 2)) (by simp)
  simp only [Fintype.card_fin] at this
  refine ConnGE.of_homeomorph (homeomorphDP m (m + d + 2)) ?_
  convert this using 1
  push_cast
  ring

/-- **`Hom(K_{m+2}, K_{m+d+2})` is not `d`-connected**: otherwise its coindex would be at least
`d + 1`, above its index `d`. -/
theorem not_connGE_complete (m d : ℕ) :
    ¬ ConnGE (HomK m (SimpleGraph.completeGraph (Fin (m + d + 2)))) d := by
  intro h
  have hc : Z2.CoindexGE (HomK m (SimpleGraph.completeGraph (Fin (m + d + 2)))) (d + 1) :=
    ConnGE.coindexGE (by simpa using h)
  exact hc.heightGE.not_heightLE (indexLE_complete m d).heightLE

/-- **`conn Hom(K_{m+2}, K_{m+d+2}) = d - 1`**: the connectivity of Proposition 4.5 of
arXiv:math/0310056 is sharp. -/
theorem conn_complete (m d : ℕ) :
    conn (HomK m (SimpleGraph.completeGraph (Fin (m + d + 2)))) =
      (((d : ℤ) - 1 : ℤ) : WithTop ℤ) := by
  rw [conn_eq_iff]
  exact ⟨connGE_complete m d, by simpa using not_connGE_complete m d⟩

end HomK

end TopComb.HomComplex

namespace TopComb.DeletedProduct

open HomComplex

/-- **`conn (Δ_N)^{×r}_Δ = N - r`** for `2 ≤ r ≤ N + 1`: the lower bound is
Bárány–Shlosman–Szűcs (Theorem 3.4 of arXiv:1605.07321), the upper bound the index of
`Hom(K_r, K_{N+1})`. -/
theorem conn_eq {N r : ℕ} (hr : 2 ≤ r) (hN : r ≤ N + 1) :
    conn (DP (Fin (N + 1)) (Fin r)) = (((N : ℤ) - r : ℤ) : WithTop ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, N + 1 = m + d + 2 := ⟨N + 1 - (m + 2), by omega⟩
  rw [hd, ← conn_congr (homeomorphDP m (m + d + 2)).toHomotopyEquiv, HomK.conn_complete]
  congr 1
  push_cast
  omega

/-- **`conn (Δ_N)^{×r}_Δ = N - r`** for `TopComb.X r N N`, `2 ≤ r ≤ N + 1`. -/
theorem conn_X_eq {N r : ℕ} (hr : 2 ≤ r) (hN : r ≤ N + 1) :
    conn (TopComb.X r N N) = (((N : ℤ) - r : ℤ) : WithTop ℤ) := by
  rw [X_eq_DP]
  exact conn_eq hr hN

end TopComb.DeletedProduct

namespace TopComb.HomComplex

open Examples

/-! ### `Hom(K₂, K_{d+2}) ≅ S^d` -/

namespace HomK

variable {d : ℕ}

/-- The first `d + 1` coordinates of `x₀ - x₁`. -/
private def headDiff (x : HomK 0 (SimpleGraph.completeGraph (Fin (d + 2)))) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 fun i => diff x (Fin.castSucc i)

private theorem headDiff_ne_zero (x : HomK 0 (SimpleGraph.completeGraph (Fin (d + 2)))) :
    headDiff x ≠ 0 := by
  intro h
  have hc (i : Fin (d + 1)) : diff x (Fin.castSucc i) = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) => v i) h
    simpa [headDiff] using this
  have hl : diff x (Fin.last (d + 1)) = 0 := by
    have := sum_diff x
    rw [Fin.sum_univ_castSucc] at this
    simpa [hc] using this
  refine diff_ne_zero x (funext fun w => ?_)
  refine Fin.lastCases ?_ (fun i => ?_) w
  · exact hl
  · exact hc i

private theorem continuous_headDiff :
    Continuous (headDiff (d := d)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  exact ((continuous_apply _).comp ((continuous_apply 0).comp continuous_pt)).sub
    ((continuous_apply _).comp ((continuous_apply 1).comp continuous_pt))

/-- The map `Hom(K₂, K_{d+2}) → S^d`, `x ↦ (x₀ - x₁)/‖x₀ - x₁‖` on the first `d + 1` coordinates. -/
private def toSphere (x : HomK 0 (SimpleGraph.completeGraph (Fin (d + 2)))) : Sphere d :=
  ⟨‖headDiff x‖⁻¹ • headDiff x, by
    simp [norm_smul, norm_ne_zero_iff.mpr (headDiff_ne_zero x)]⟩

private theorem continuous_toSphere : Continuous (toSphere (d := d)) := by
  refine Continuous.subtype_mk ?_ _
  exact (continuous_headDiff.norm.inv₀ fun x => norm_ne_zero_iff.mpr (headDiff_ne_zero x)).smul
    continuous_headDiff

/-- The normalized positive part of a vector with a positive coordinate. -/
private def posPart (v : Fin (d + 2) → ℝ) (w : Fin (d + 2)) : ℝ := max (v w) 0 / ∑ c, max (v c) 0

private theorem sum_max_pos (z : Sphere d) : 0 < ∑ c, max (lin z c) 0 := by
  obtain ⟨c, hc⟩ := exists_lin_pos z
  exact lt_of_lt_of_le (lt_max_of_lt_left hc)
    (single_le_sum (f := fun c => max (lin z c) 0) (fun _ _ => le_max_right _ _) (mem_univ c))

/-- The point of `Hom(K₂, K_{d+2})` over `z ∈ S^d`: the normalized positive and negative parts of
`(z₀, …, z_d, -∑ zᵢ)`. -/
private def ofSpherePt (z : Sphere d) (i : Fin (0 + 2)) : Fin (d + 2) → ℝ :=
  if i = 0 then posPart (lin z) else posPart (lin (-z))

private theorem fin_two_cases (i : Fin (0 + 2)) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | k, hk⟩
  · exact Or.inl (Fin.ext rfl)
  · exact Or.inr (Fin.ext rfl)
  · omega

private theorem ofSpherePt_zero (z : Sphere d) : ofSpherePt z 0 = posPart (lin z) := by
  simp [ofSpherePt]

private theorem ofSpherePt_one (z : Sphere d) : ofSpherePt z 1 = posPart (lin (-z)) := by
  simp [ofSpherePt, show (1 : Fin (0 + 2)) ≠ 0 by decide]

private theorem ofSpherePt_mem (z : Sphere d) :
    ofSpherePt z ∈ homSet ⊤ (SimpleGraph.completeGraph (Fin (d + 2))) := by
  have hpos (z : Sphere d) (w : Fin (d + 2)) : 0 ≤ posPart (lin z) w :=
    div_nonneg (le_max_right _ _) (sum_max_pos z).le
  have hsum (z : Sphere d) : ∑ w, posPart (lin z) w = 1 := by
    simp only [posPart]
    rw [← sum_div, div_self (sum_max_pos z).ne']
  refine ⟨fun i w => ?_, fun i => ?_, ?_⟩
  · rcases fin_two_cases i with rfl | rfl
    · rw [ofSpherePt_zero]
      exact hpos z w
    · rw [ofSpherePt_one]
      exact hpos (-z) w
  · rcases fin_two_cases i with rfl | rfl
    · rw [ofSpherePt_zero]
      exact hsum z
    · rw [ofSpherePt_one]
      exact hsum (-z)
  · intro i j hij u w hu hw
    simp only [SimpleGraph.completeGraph_eq_top, SimpleGraph.top_adj]
    rintro rfl
    have key (z : Sphere d) (h : posPart (lin z) u ≠ 0) : 0 < lin z u := by
      by_contra! h'
      exact h (by simp [posPart, max_eq_right h'])
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl
    · exact hij rfl
    · have h1 := key z (by simpa [ofSpherePt_zero] using hu)
      have h2 := key (-z) (by simpa [ofSpherePt_one] using hw)
      rw [lin_neg] at h2
      simp only [Pi.neg_apply, Left.neg_pos_iff] at h2
      exact lt_asymm h1 h2
    · have h1 := key (-z) (by simpa [ofSpherePt_one] using hu)
      have h2 := key z (by simpa [ofSpherePt_zero] using hw)
      rw [lin_neg] at h1
      simp only [Pi.neg_apply, Left.neg_pos_iff] at h1
      exact lt_asymm h1 h2
    · exact hij rfl

private theorem continuous_posPart_lin : Continuous fun z : Sphere d => posPart (lin z) := by
  refine continuous_pi fun w => ?_
  exact (((continuous_apply w).comp continuous_lin).max continuous_const).div
    (continuous_finsetSum _ fun c _ => ((continuous_apply c).comp continuous_lin).max
      continuous_const) fun z => (sum_max_pos z).ne'

/-- The inverse map `S^d → Hom(K₂, K_{d+2})`. -/
private def ofSphere (z : Sphere d) : HomK 0 (SimpleGraph.completeGraph (Fin (d + 2))) :=
  mk (ofSpherePt z) (ofSpherePt_mem z)

private theorem continuous_ofSphere : Continuous (ofSphere (d := d)) := by
  refine continuous_of_continuous_pt (continuous_pi fun i => ?_)
  simp only [ofSphere, pt_mk]
  rcases fin_two_cases i with rfl | rfl
  · simp only [ofSpherePt_zero]
    exact continuous_posPart_lin
  · simp only [ofSpherePt_one]
    exact continuous_posPart_lin.comp continuous_neg

/-- The positive part is unchanged by a positive factor. -/
private theorem posPart_smul {v : Fin (d + 2) → ℝ} {c : ℝ} (hc : 0 < c) :
    posPart (c • v) = posPart v := by
  funext w
  simp only [posPart, Pi.smul_apply, smul_eq_mul]
  have h (a : ℝ) : max (c * a) 0 = c * max a 0 := by
    rw [mul_max_of_nonneg _ _ hc.le, mul_zero]
  simp only [h, ← mul_sum]
  rw [mul_div_mul_left _ _ hc.ne']

/-- The positive part of `x₀ - x₁` is `x₀`. -/
private theorem posPart_diff (x : HomK 0 (SimpleGraph.completeGraph (Fin (d + 2)))) :
    posPart (diff x) = x.pt 0 := by
  have hmax (w : Fin (d + 2)) : max (diff x w) 0 = x.pt 0 w := by
    simp only [diff]
    by_cases h0 : x.pt 0 w = 0
    · rw [h0, zero_sub, max_eq_right (neg_nonpos.mpr (x.pt_nonneg 1 w))]
    · rw [x.pt_eq_zero_of_ne_zero (j := 1) (by decide) h0, sub_zero,
        max_eq_left (x.pt_nonneg 0 w)]
  funext w
  simp only [posPart, hmax, sum_pt, div_one]

/-- The positive part of `x₁ - x₀` is `x₁`. -/
private theorem posPart_neg_diff (x : HomK 0 (SimpleGraph.completeGraph (Fin (d + 2)))) :
    posPart (-diff x) = x.pt 1 := by
  have := posPart_diff ((-1 : ℤˣ) • x)
  rw [diff_neg_one_smul] at this
  rw [this, pt_neg_one_smul]
  simp

/-- `(z₀, …, z_d, -∑ zᵢ)` for `z = toSphere x` is a positive multiple of `x₀ - x₁`. -/
private theorem lin_toSphere (x : HomK 0 (SimpleGraph.completeGraph (Fin (d + 2)))) :
    lin (toSphere x) = ‖headDiff x‖⁻¹ • diff x := by
  funext c
  refine Fin.lastCases ?_ (fun i => ?_) c
  · have hs := sum_diff x
    rw [Fin.sum_univ_castSucc] at hs
    have hl : diff x (Fin.last (d + 1)) = -∑ i : Fin (d + 1), diff x (Fin.castSucc i) := by
      linarith
    simp only [lin, Fin.snoc_last, toSphere, headDiff, Pi.smul_apply, smul_eq_mul, hl]
    simp [PiLp.smul_apply, mul_sum]
  · simp [lin, Fin.snoc_castSucc, toSphere, headDiff]

private theorem ofSphere_toSphere (x : HomK 0 (SimpleGraph.completeGraph (Fin (d + 2)))) :
    ofSphere (toSphere x) = x := by
  have hc : 0 < ‖headDiff x‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (headDiff_ne_zero x))
  refine ext (funext fun i => ?_)
  simp only [ofSphere, pt_mk]
  rcases fin_two_cases i with rfl | rfl
  · rw [ofSpherePt_zero, lin_toSphere, posPart_smul hc, posPart_diff]
  · rw [ofSpherePt_one, lin_neg, lin_toSphere, ← smul_neg, posPart_smul hc,
      posPart_neg_diff]

/-- A real number is its positive part minus its negative part. -/
private theorem max_sub_max_neg (a : ℝ) : max a 0 - max (-a) 0 = a := by
  rcases le_total a 0 with ha | ha
  · rw [max_eq_right ha, max_eq_left (neg_nonneg.mpr ha)]
    ring
  · rw [max_eq_left ha, max_eq_right (neg_nonpos.mpr ha)]
    ring

/-- The positive and the negative parts of a vector with coordinate sum zero have the same sum. -/
private theorem sum_max_neg (z : Sphere d) :
    ∑ c, max (-lin z c) 0 = ∑ c, max (lin z c) 0 := by
  have := sum_lin z
  have hs : ∑ c, (max (lin z c) 0 - max (-lin z c) 0) = 0 := by simpa [max_sub_max_neg] using this
  rw [sum_sub_distrib, sub_eq_zero] at hs
  exact hs.symm

private theorem toSphere_ofSphere (z : Sphere d) : toSphere (ofSphere z) = z := by
  set s := ∑ c, max (lin z c) 0 with hs
  have hs0 : 0 < s := sum_max_pos z
  have hdiff : diff (ofSphere z) = s⁻¹ • lin z := by
    funext w
    have h0 : (ofSphere z).pt 0 w = max (lin z w) 0 / s := by
      simp only [ofSphere, pt_mk, ofSpherePt_zero, posPart, hs]
    have h1 : (ofSphere z).pt 1 w = max (-lin z w) 0 / s := by
      simp only [ofSphere, pt_mk, ofSpherePt_one, posPart, lin_neg, Pi.neg_apply, sum_max_neg, hs]
    change (ofSphere z).pt 0 w - (ofSphere z).pt 1 w = _
    rw [h0, h1, ← sub_div, max_sub_max_neg, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have hhead : headDiff (ofSphere z) = s⁻¹ • z.val := by
    ext i
    simp [headDiff, hdiff, lin, Fin.snoc_castSucc]
  apply Subtype.ext
  simp only [toSphere, hhead, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs0]
  have hz : ‖z.val‖ = 1 := by simp
  rw [hz, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]

/-- **`Hom(K₂, K_{d+2}) ≅ S^d`** (Proposition 4.3 of arXiv:math/0310056; Kozlov, *Combinatorial
Algebraic Topology*, Proposition 19.8, p. 329): the normalized first `d + 1` coordinates of
`x₀ - x₁`, with the normalized positive and negative parts of `(z₀, …, z_d, -∑ zᵢ)` as the
inverse. The body is not exposed: the maps are private. -/
@[no_expose] def sphereHomeomorph (d : ℕ) : HomK 0 (SimpleGraph.completeGraph (Fin (d + 2))) ≃ₜ Sphere d where
  toFun := toSphere
  invFun := ofSphere
  left_inv := ofSphere_toSphere
  right_inv := toSphere_ofSphere
  continuous_toFun := continuous_toSphere
  continuous_invFun := continuous_ofSphere

private theorem headDiff_neg_one_smul (x : HomK 0 (SimpleGraph.completeGraph (Fin (d + 2)))) :
    headDiff ((-1 : ℤˣ) • x) = -headDiff x := by
  ext i
  simp [headDiff, diff_neg_one_smul]

/-- **The exchange of the two vertices of `K₂` is the antipodal map of `S^d`** (Proposition 4.3
of arXiv:math/0310056; Kozlov, *Combinatorial Algebraic Topology*, Proposition 19.8(b)). -/
theorem sphereHomeomorph_neg_one_smul (x : HomK 0 (SimpleGraph.completeGraph (Fin (d + 2)))) :
    sphereHomeomorph d ((-1 : ℤˣ) • x) = -sphereHomeomorph d x := by
  apply Subtype.ext
  simp [sphereHomeomorph, toSphere, headDiff_neg_one_smul, smul_neg]

end HomK

end TopComb.HomComplex

namespace TopComb.DeletedProduct

open HomComplex Examples

/-- **`(Δ_{d+1})^{×2}_Δ ≅ S^d`** (Matoušek, *Using the Borsuk–Ulam Theorem*, Exercise 5.4.3(c),
p. 112; Kozlov, *Combinatorial Algebraic Topology*, Proposition 19.8 with Definition 19.9), taking
the exchange of the two factors to the antipodal map (`sphereHomeomorph_swap`). This is the
deleted-product analogue of `Z2.deletedJoinHomeomorph`. -/
def sphereHomeomorph (d : ℕ) : DP (Fin (d + 2)) (Fin 2) ≃ₜ Sphere d :=
  (homeomorphDP 0 (d + 2)).symm.trans (HomK.sphereHomeomorph d)

/-- **The exchange of the two factors of `(Δ_{d+1})^{×2}_Δ` is the antipodal map of `S^d`.** -/
theorem sphereHomeomorph_swap {d : ℕ} (x : DP (Fin (d + 2)) (Fin 2)) :
    sphereHomeomorph d (Equiv.swap (0 : Fin 2) 1 • x) = -sphereHomeomorph d x := by
  obtain ⟨y, rfl⟩ := (homeomorphDP 0 (d + 2)).surjective x
  have h := homeomorphDP_neg_one_smul y
  calc sphereHomeomorph d (Equiv.swap (0 : Fin 2) 1 • homeomorphDP 0 (d + 2) y)
      = sphereHomeomorph d (homeomorphDP 0 (d + 2) ((-1 : ℤˣ) • y)) := congrArg _ h.symm
    _ = -sphereHomeomorph d (homeomorphDP 0 (d + 2) y) := by
      simp only [sphereHomeomorph, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
      exact HomK.sphereHomeomorph_neg_one_smul y

end TopComb.DeletedProduct
