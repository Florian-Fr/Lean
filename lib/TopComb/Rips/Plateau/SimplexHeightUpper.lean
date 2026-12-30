module

public import TopComb.Cohomology.DoubleCover.CharacterTransfer
public import TopComb.Rips.Plateau.HalvesGroup
public import TopComb.Rips.Plateau.SimplexFrames

/-!
# The upper bound for the height of the space of inscribed regular simplices

Let `F_m` be the space of the regular `(m+1)`-simplices inscribed in `S^m` with the involution
`P ↦ -P`. This file contains the upper bound in Proposition 5.2 of S. Lim, F. Mémoli, Q. Wang, *The
First Plateau for the Vietoris–Rips Coindex of Spheres*, arXiv:2612.10355:

* `heightLE_simplexSpace_kappaBin`: **`swh(F_m) ≤ κ_bin(m + 2) - 1` for all `m ≥ 1`.**

If `m + 2` is not a power of two, this is `heightLE_simplexSpace_of_kappaBin_lt`. If `m + 2 = 2h`
is a power of two, the statement is `ω(F_m)^{m+2} = 0`, and it is proved as follows. Let `X` be the
space of the inscribed simplices with an unordered partition `{A, B}` of the vertices into halves.
It is a covering of `F_m` of the odd degree `C(2h - 1, h)`. Let `D → X / {±1}` be the double cover
of the orderings `(A, B)` of the halves.

* The sum of the vertices in `A` is not zero. So the pullback of the double cover
  `X → X / {±1}` to `D` has an odd map to `S^m`, and the pullback of `ω^{m+1}` to `D` is zero
  (`LabelledSimplex.indexLE_orderedHalves`).
* Since `m` is even, the orientations of the labelled simplices show that `ω` is also the class of
  the sign of the permutations of the vertices. For even `h` this sign is the transfer of the sign
  of the permutations of `A` (`sign_eq_of_mem_halvesGroup`). So `ω = tr(y)` for a class `y` of `D`.
* By the projection formula `ω^{m+2} = tr(y ⌣ p^* ω^{m+1}) = 0`.

In Appendix A.1 of the paper the transfer argument for this case uses the covering of even degree
whose sheets are the unordered pairs of vertices, and the pullback of `ω^{m+1}` to it is zero by the
Whitney product formula. The partitions into halves replace the pairs here.
-/

@[expose] public section

noncomputable section

open TopComb.Discontinuity TopComb.AlexandrovSpaces Topology MulAction Module
open scoped RealInnerProductSpace

namespace TopComb.Rips.Plateau

open CriticalSphere Height Height.DoubleCover

namespace LabelledSimplex

variable {m : ℕ} {ι : Type}

/-! ### Orientations -/

section Orientation

variable [Fintype ι] [DecidableEq ι] (κ : ι ≃ Fin (m + 1) ⊕ Unit)

/-- The square matrix with the rows `(bᵢ, 1)`. -/
def coordMatrix (b : LabelledSimplex m ι) : Matrix ι ι ℝ :=
  .of fun i j => Sum.elim (fun k => (b.vertex i : SphereAmbient m) k) (fun _ => 1) (κ j)

theorem continuous_det_coordMatrix :
    Continuous fun b : LabelledSimplex m ι => (coordMatrix κ b).det := by
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  change Continuous fun b : LabelledSimplex m ι =>
    Sum.elim (fun k => (b.vertex i : SphereAmbient m) k) (fun _ => (1 : ℝ)) (κ j)
  rcases κ j with k | u
  · exact (PiLp.continuous_apply 2 _ k).comp (AngSphere.continuous_coe.comp (continuous_vertex i))
  · exact continuous_const

theorem det_coordMatrix_ne_zero (b : LabelledSimplex m ι) : (coordMatrix κ b).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, hz⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  have hz' (k : Fin (m + 1) ⊕ Unit) :
      ∑ i, v i * Sum.elim (fun k => (b.vertex i : SphereAmbient m) k) (fun _ => (1 : ℝ)) k = 0 := by
    have h1 := congrFun hz (κ.symm k)
    simpa [Matrix.vecMul, dotProduct, coordMatrix] using h1
  let c : sumZero ι := ⟨WithLp.toLp 2 v, mem_sumZero.2 (by simpa using hz' (.inr ()))⟩
  have hc : b.frame c = 0 := by
    ext k
    rw [frame_apply, WithLp.ofLp_sum, Finset.sum_apply]
    exact hz' (.inl k)
  have h0 : c = 0 := b.frame_injective (hc.trans (map_zero _).symm)
  exact hv (funext fun i => congrArg (fun c : sumZero ι => c.1 i) h0)

/-- For even `m` the permutation `σ` of the labels multiplies the determinant by its sign, and the
antipodal map changes the sign of the determinant. -/
theorem det_coordMatrix_smul (hm : Even m) (g : Equiv.Perm ι × ℤˣ) (b : LabelledSimplex m ι) :
    (coordMatrix κ (g • b)).det =
      ((g.2 : ℤ) : ℝ) * ((Equiv.Perm.sign g.1 : ℤ) : ℝ) * (coordMatrix κ b).det := by
  let v : Fin (m + 1) ⊕ Unit → ℝ := Sum.elim (fun _ => ((g.2 : ℤ) : ℝ)) (fun _ => 1)
  have h1 : coordMatrix κ (g • b) =
      .of fun i j => v (κ j) * ((coordMatrix κ b).submatrix (g.1⁻¹ : Equiv.Perm ι) id) i j := by
    ext i j
    change Sum.elim (fun k => ((g • b).vertex i : SphereAmbient m) k) (fun _ => (1 : ℝ)) (κ j) =
      v (κ j) * Sum.elim (fun k => (b.vertex (g.1⁻¹ i) : SphereAmbient m) k) (fun _ => (1 : ℝ))
        (κ j)
    rcases κ j with k | u
    · change ((g • b).vertex i : SphereAmbient m) k =
        ((g.2 : ℤ) : ℝ) * (b.vertex (g.1⁻¹ i) : SphereAmbient m) k
      rw [vertex_smul, coe_units_smul]
      rfl
    · exact (one_mul 1).symm
  have h2 : ∏ j, v (κ j) = ((g.2 : ℤ) : ℝ) := by
    rw [Equiv.prod_comp κ v, Fintype.prod_sum_type]
    simp only [v, Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      one_pow, mul_one]
    rcases Int.units_eq_one_or g.2 with h | h
    · rw [h]; simp
    · rw [h]
      push_cast
      exact (hm.add_one).neg_one_pow
  rw [h1, Matrix.det_mul_row, h2, Matrix.det_permute, Equiv.Perm.sign_inv, mul_assoc]

open Classical in
/-- The orientation of a labelled simplex. -/
def orientation : C(LabelledSimplex m ι, ℤˣ) where
  toFun b := if 0 < (coordMatrix κ b).det then 1 else -1
  continuous_toFun := by
    have h1 : IsClopen {b : LabelledSimplex m ι | 0 < (coordMatrix κ b).det} := by
      refine ⟨?_, isOpen_lt continuous_const (continuous_det_coordMatrix κ)⟩
      have h : {b : LabelledSimplex m ι | 0 < (coordMatrix κ b).det} =
          {b | 0 ≤ (coordMatrix κ b).det} := by
        ext b
        exact ⟨fun h => (show 0 < (coordMatrix κ b).det from h).le,
          fun h => lt_of_le_of_ne h (det_coordMatrix_ne_zero κ b).symm⟩
      rw [h]
      exact isClosed_le continuous_const (continuous_det_coordMatrix κ)
    refine continuous_if (fun b hb => ?_) continuousOn_const continuousOn_const
    rw [h1.frontier_eq] at hb
    exact hb.elim

theorem orientation_smul (hm : Even m) (g : Equiv.Perm ι × ℤˣ) (b : LabelledSimplex m ι) :
    orientation κ (g • b) = g.2 * Equiv.Perm.sign g.1 * orientation κ b := by
  classical
  have h0 := det_coordMatrix_ne_zero κ b
  change (if 0 < (coordMatrix κ (g • b)).det then (1 : ℤˣ) else -1) =
    g.2 * Equiv.Perm.sign g.1 * if 0 < (coordMatrix κ b).det then (1 : ℤˣ) else -1
  rw [det_coordMatrix_smul κ hm]
  rcases lt_or_gt_of_ne h0 with h | h <;>
    rcases Int.units_eq_one_or g.2 with h1 | h1 <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign g.1) with h2 | h2 <;>
    simp [h1, h2, h, h.not_gt]

end Orientation

/-! ### The two halves -/

section Halves

variable {β : Type} [Fintype β]

/-- The sum of the vertices with labels in the half `{e} × β`. -/
def halfSum (b : LabelledSimplex m (ℤˣ × β)) (e : ℤˣ) : SphereAmbient m :=
  ∑ i, (b.vertex (e, i) : SphereAmbient m)

theorem continuous_halfSum :
    Continuous fun z : LabelledSimplex m (ℤˣ × β) × ℤˣ => halfSum z.1 z.2 :=
  continuous_prod_of_discrete_right.2 fun e => continuous_finsetSum _ fun i _ =>
    AngSphere.continuous_coe.comp (continuous_vertex (e, i))

/-- The sum of at most `m + 1` vertices is not zero. -/
theorem halfSum_ne_zero [Nonempty β] (hβ : Fintype.card β ≤ m + 1)
    (b : LabelledSimplex m (ℤˣ × β)) (e : ℤˣ) : halfSum b e ≠ 0 := by
  classical
  intro h
  let i : β := Classical.arbitrary β
  have h1 : ⟪(b.vertex (e, i) : SphereAmbient m), halfSum b e⟫ = 0 := by rw [h, inner_zero_right]
  rw [halfSum, inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    Finset.sum_congr rfl fun j hj => b.inner_vertex (i := (e, i)) (j := (e, j)) fun h =>
      Finset.ne_of_mem_erase hj (congrArg Prod.snd h).symm,
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    real_inner_self_eq_norm_sq, AngSphere.coe_norm, nsmul_eq_mul,
    Nat.cast_sub Fintype.card_pos] at h1
  have h2 : (Fintype.card β : ℝ) ≤ m + 1 := by exact_mod_cast hβ
  field_simp at h1
  push_cast at h1
  linarith

/-- The projection to the group of the permutations that preserve the halves. -/
def toHalvesGroup (β : Type) :
    ↥((halvesGroup β).prod (⊤ : Subgroup ℤˣ)) →* halvesGroup β where
  toFun g := ⟨g.1.1, g.2.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem halfSum_smul [Nonempty β] (g : ↥((halvesGroup β).prod (⊤ : Subgroup ℤˣ)))
    (b : LabelledSimplex m (ℤˣ × β)) (e : ℤˣ) :
    halfSum (g • b) (halvesHom (toHalvesGroup β g) * e) = ((g.1.2 : ℤ) : ℝ) • halfSum b e := by
  rw [halfSum, halfSum, Finset.smul_sum, ← Equiv.sum_comp (halvesPerm (toHalvesGroup β g) e)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← apply_of_mem_halvesGroup (toHalvesGroup β g) e i]
  change ((g.1.2 • b.vertex (g.1.1⁻¹ (g.1.1 (e, i))) : AngSphere (SphereAmbient m)) :
    SphereAmbient m) = _
  rw [show g.1.1⁻¹ (g.1.1 (e, i)) = (e, i) from g.1.1.symm_apply_apply _, coe_units_smul]

/-- **Ordered halves.** Over the space of the simplices with an ordered partition of the vertices
into halves the double cover of `P ↦ -P` has height at most `m`: the sum of the vertices of the
first half gives an odd map to `S^m`. -/
theorem indexLE_orderedHalves [Nonempty β] (hβ : Fintype.card β ≤ m + 1) :
    Z2.IndexLE (AssociatedCover (SignedProduct (LabelledSimplex m (ℤˣ × β))
      (halvesHom.comp (toHalvesGroup β))) (signHom (halvesGroup β))) m := by
  let S : LabelledSimplex m (ℤˣ × β) × ℤˣ → SphereAmbient m := fun z =>
    ‖halfSum z.1 z.2‖⁻¹ • halfSum z.1 z.2
  have hS : Continuous S := (continuous_halfSum.norm.inv₀ fun z =>
    norm_ne_zero_iff.2 (halfSum_ne_zero hβ z.1 z.2)).smul continuous_halfSum
  have hn (e : ℤˣ) (x : SphereAmbient m) : ‖((e : ℤ) : ℝ) • x‖ = ‖x‖ := by
    rcases Int.units_eq_one_or e with rfl | rfl <;> simp
  have hsq (e : ℤˣ) : ((e : ℤ) : ℝ) * ((e : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or e with rfl | rfl <;> simp
  let R : (LabelledSimplex m (ℤˣ × β) × ℤˣ) × ℤˣ → SphereAmbient m := fun z =>
    ((z.2 : ℤ) : ℝ) • S z.1
  have hR : Continuous R := continuous_prod_of_discrete_right.2 fun f => hS.const_smul ((f : ℤ) : ℝ)
  have hinv (g : ↥((halvesGroup β).prod (⊤ : Subgroup ℤˣ))) (b : LabelledSimplex m (ℤˣ × β))
      (e f : ℤˣ) : R ((g • b, halvesHom (toHalvesGroup β g) * e), g.1.2 * f) = R ((b, e), f) := by
    change (((g.1.2 * f : ℤˣ) : ℤ) : ℝ) • ‖halfSum (g • b) (halvesHom (toHalvesGroup β g) * e)‖⁻¹ •
      halfSum (g • b) (halvesHom (toHalvesGroup β g) * e) =
        ((f : ℤ) : ℝ) • ‖halfSum b e‖⁻¹ • halfSum b e
    rw [halfSum_smul, hn, smul_comm _ ((g.1.2 : ℤ) : ℝ) (halfSum b e), smul_smul]
    congr 1
    push_cast
    rw [mul_right_comm, hsq, one_mul]
  refine ⟨⟨Quotient.lift R fun _ z ⟨g, hg⟩ =>
      (congrArg R hg.symm).trans (hinv g z.1.1 z.1.2 z.2), continuous_quot_lift _ hR⟩,
    fun x => ?_, fun x => ?_⟩
  · obtain ⟨z, rfl⟩ := AssociatedCover.mk_surjective _ x
    change ‖((z.2 : ℤ) : ℝ) • S z.1‖ = 1
    rw [hn]
    exact norm_smul_inv_norm (𝕜 := ℝ) (halfSum_ne_zero hβ z.1.1 z.1.2)
  · obtain ⟨z, rfl⟩ := AssociatedCover.mk_surjective _ x
    change (((-1 * z.2 : ℤˣ) : ℤ) : ℝ) • S z.1 = -(((z.2 : ℤ) : ℝ) • S z.1)
    push_cast
    rw [neg_one_mul, neg_smul]

/-- **The height for the unordered halves.** If the halves have an even number of elements, the
space of the simplices with an unordered partition of the vertices into halves has height at most
`m + 1`. -/
theorem heightLE_cover_halvesGroup [Nonempty β] (hm : 1 ≤ m)
    (hι : Fintype.card (ℤˣ × β) = m + 2) (hβ : Even (Fintype.card β)) :
    Z2.HeightLE (CoverOfSubgroup m (halvesGroup β)) (m + 1) := by
  classical
  have hc : 2 * Fintype.card β = m + 2 := by
    rw [← hι, Fintype.card_prod, Fintype.card_units_int]
  have hm' : Even m := by
    rw [Nat.even_iff]
    omega
  let Γ := (halvesGroup β).prod (⊤ : Subgroup ℤˣ)
  have := isCancelSMul_subgroup hι hm Γ
  have hq := isQuotientCoveringMap_quotientMap hι hm Γ
  let μ : Γ →* ℤˣ := halvesHom.comp (toHalvesGroup β)
  let s : Γ → ℤˣ → F := fun g e => unitBit (Equiv.Perm.sign (halvesPerm (toHalvesGroup β g) e))
  have hs (g h : Γ) (e : ℤˣ) : s (g * h) e = s g (μ h * e) + s h e := by
    change unitBit (Equiv.Perm.sign (halvesPerm (toHalvesGroup β (g * h)) e)) = _
    rw [map_mul, halvesPerm_mul, Equiv.Perm.sign_mul, unitBit_mul]
    rfl
  let κ : ℤˣ × β ≃ Fin (m + 1) ⊕ Unit := Fintype.equivOfCardEq (by simp [hι])
  have hδ (g : Γ) (b : LabelledSimplex m (ℤˣ × β)) : unitBit (orientation κ (g • b)) =
      unitBit (orientation κ b) + s g 1 + s g (-1) + unitBit (signHom (halvesGroup β) g) := by
    change unitBit (orientation κ (g.1 • b)) = unitBit (orientation κ b) +
      unitBit (Equiv.Perm.sign (halvesPerm (toHalvesGroup β g) 1)) +
      unitBit (Equiv.Perm.sign (halvesPerm (toHalvesGroup β g) (-1))) + unitBit g.1.2
    have h := sign_eq_of_mem_halvesGroup hβ (toHalvesGroup β g)
    rw [orientation_smul κ hm', show Equiv.Perm.sign g.1.1 = _ from h, unitBit_mul, unitBit_mul,
      unitBit_mul]
    ring
  refine (Z2.heightLE_iff_of_cover
    (AssociatedCover.isQuotientCoveringMap_toBase (signHom (halvesGroup β)) hq)).2 ?_
  exact AssociatedCover.power_w₁_eq_zero_of_monomial hq (μ := μ) (s := s) hs (orientation κ) hδ
    ((Z2.heightLE_iff_of_cover _).1 (indexLE_orderedHalves (by omega)).heightLE)

end Halves

end LabelledSimplex

/-- **The height of `F_m` if `m + 2` is a power of two**: `ω(F_m)^{m+2} = 0`. -/
theorem heightLE_simplexSpace_of_two_pow {m a : ℕ} (hm : 1 ≤ m) (h : m + 2 = 2 ^ a) :
    Z2.HeightLE (SimplexSpace m) (m + 1) := by
  classical
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 2 := by
    refine ⟨a - 2, ?_⟩
    have h2 : 2 ≤ a := by
      by_contra! hc
      interval_cases a <;> omega
    omega
  have h1 : Fintype.card (Fin (2 ^ (c + 1))) = 2 ^ (c + 1) := Fintype.card_fin _
  have : Nonempty (Fin (2 ^ (c + 1))) := ⟨⟨0, by positivity⟩⟩
  have hι : Fintype.card (ℤˣ × Fin (2 ^ (c + 1))) = m + 2 := by
    rw [Fintype.card_prod, Fintype.card_units_int, h1, h]
    ring
  exact LabelledSimplex.heightLE_of_odd_index hι hm
    (odd_index_halvesGroup (a := c + 2) (by rw [h1]; ring))
    (LabelledSimplex.heightLE_cover_halvesGroup hm hι
      (by rw [h1]; exact (Nat.even_pow.2 ⟨even_two, by omega⟩)))

/-- **Proposition 5.2 of arXiv:2612.10355, upper bound.** The Stiefel–Whitney height of the space
`F_m` of the regular simplices inscribed in `S^m` is at most `κ_bin(m + 2) - 1` for `m ≥ 1`. -/
theorem heightLE_simplexSpace_kappaBin {m : ℕ} (hm : 1 ≤ m) :
    Z2.HeightLE (SimplexSpace m) (kappaBin (m + 2) - 1) := by
  rcases (kappaBin_le_self (m + 2)).lt_or_eq with h | h
  · exact heightLE_simplexSpace_of_kappaBin_lt hm h
  · obtain ⟨a, ha⟩ := (kappaBin_eq_self_iff (by omega)).1 h
    rw [h]
    exact heightLE_simplexSpace_of_two_pow hm ha

end TopComb.Rips.Plateau
