module

public import TopComb.Index.Dihedral.UnshieldedHomotopy

@[expose] public section

/-!
# `D₄`-maps on the non-free part of `(Sⁿ)²` and their joins

A `D₄`-map on the non-free part `{x₁ = x₀} ∪ {x₁ = −x₀}` of `(Sⁿ)²` (`IsD4MapOn`) extends to a
`D₄`-map on the whole product (`isD4Map_nonFreeExt`): with `u = (x₀ + x₁)/2` and
`w = (x₀ − x₁)/2`, the extension is `|u|² · F(û, û) + |w|² · F(ŵ, −ŵ)`, which agrees with `F` on
the non-free part (`nonFreeExt_of_mem`). The joined maps of `F` and of its extension agree on the
non-free part of the join (`joinMap_nonFreeExt`), so the homotopy of
`exists_joinHomotopy_unshielded` gives, for `n + 1 < 2m + e`, an equivariant homotopy between the
joins of two `D₄`-maps defined on the non-free part only, nonzero on the non-free part of the join
(`exists_joinHomotopy_nonFreePart`). This is Proposition 6.2(a) of arXiv:2210.15423 in that
dimension range.
-/

noncomputable section

open Set Metric Filter Topology

namespace TopComb.Dihedral

variable {n m e : ℕ}

/-- The non-free part `{x₁ = x₀} ∪ {x₁ = −x₀}` of the `D₄`-action on `(Sⁿ)²`. -/
def nonFreePart (n : ℕ) : Set (Pt n) := {x | x 1 = x 0 ∨ x 1 = -x 0}

/-- The non-free part of the `D₄`-action on the join `(Sⁿ)^{*2}`, realized as the unit sphere
`‖z₀‖² + ‖z₁‖² = 1` of `Amb n`: the two ends `z₀ = 0`, `z₁ = 0` and the points `z₁ = ±z₀` of the
middle level. -/
def joinNonFreePart (n : ℕ) : Set (Amb n) :=
  {z | ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 = 1 ∧ (z 0 = 0 ∨ z 1 = 0 ∨ z 1 = z 0 ∨ z 1 = -z 0)}

/-- **`D₄`-maps on the non-free part** `(Sⁿ)²_{>1} → U₂^{⊕m} ⊕ (ℝ^e)²`: the conditions of
`IsD4Map`, required only on `nonFreePart n`. Values off the non-free part play no role. -/
structure IsD4MapOn (F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ)
    (G : Pt n → Fin 2 → Fin e → ℝ) : Prop where
  continuousOn_F : ContinuousOn F (nonFreePart n)
  continuousOn_G : ContinuousOn G (nonFreePart n)
  sum_eq_zero : ∀ x ∈ nonFreePart n, ∀ l, ∑ β, F x l β = 0
  F_negAt : ∀ x ∈ nonFreePart n, ∀ i l β,
    F (Function.update x i (-x i)) l β = F x l (β + Pi.single i 1)
  G_negAt : ∀ x ∈ nonFreePart n, ∀ i i' k,
    G (Function.update x i (-x i)) i' k = (if i' = i then -1 else 1) * G x i' k
  F_swap : ∀ x ∈ nonFreePart n, ∀ l β, F (x ∘ Equiv.swap 0 1) l β = F x l (β ∘ Equiv.swap 0 1)
  G_swap : ∀ x ∈ nonFreePart n, ∀ i k, G (x ∘ Equiv.swap 0 1) i k = G x (Equiv.swap 0 1 i) k

/-- A `D₄`-map on the whole product is one on the non-free part. -/
theorem IsD4Map.isD4MapOn {F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {G : Pt n → Fin 2 → Fin e → ℝ} (h : IsD4Map F G) : IsD4MapOn F G where
  continuousOn_F := h.continuous_F.continuousOn
  continuousOn_G := h.continuous_G.continuousOn
  sum_eq_zero x _ := h.sum_eq_zero x
  F_negAt x _ := h.F_negAt x
  G_negAt x _ := h.G_negAt x
  F_swap x _ := h.F_swap x
  G_swap x _ := h.G_swap x

/-! ### The extension from the non-free part -/

/-- The diagonal point `(y, y)`. -/
def nonFreeDiag (y : Examples.Sphere n) : Pt n := fun _ => y

/-- The antidiagonal point `(y, −y)`. -/
def nonFreeAnti (y : Examples.Sphere n) : Pt n := ![y, -y]

/-- `u = (x₀ + x₁)/2`. -/
def nonFreeSum (x : Pt n) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (2 : ℝ)⁻¹ • ((x 0 : EuclideanSpace ℝ (Fin (n + 1))) + x 1)

/-- `w = (x₀ − x₁)/2`. -/
def nonFreeDif (x : Pt n) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (2 : ℝ)⁻¹ • ((x 0 : EuclideanSpace ℝ (Fin (n + 1))) - x 1)

/-- The **extension from the non-free part**: `|u|² · Φ(û, û) + |w|² · Φ(ŵ, −ŵ)`. -/
def nonFreeExt {V : Type*} [AddCommGroup V] [Module ℝ V] (Φ : Pt n → V) (x : Pt n) : V :=
  ‖nonFreeSum x‖ ^ 2 • Φ (nonFreeDiag (normalize (nonFreeSum x))) +
    ‖nonFreeDif x‖ ^ 2 • Φ (nonFreeAnti (normalize (nonFreeDif x)))

theorem nonFreeDiag_mem (y : Examples.Sphere n) : nonFreeDiag y ∈ nonFreePart n := Or.inl rfl

theorem nonFreeAnti_mem (y : Examples.Sphere n) : nonFreeAnti y ∈ nonFreePart n := Or.inr rfl

private theorem normalize_sphere (y : Examples.Sphere n) :
    normalize (y : EuclideanSpace ℝ (Fin (n + 1))) = y := by
  have hy : ‖(y : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by simp
  have h0 : (y : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hy
    exact zero_ne_one hy
  apply Subtype.ext
  rw [normalize_coe h0, hy, inv_one, one_smul]

private theorem sq_smul_congr {V : Type*} [AddCommGroup V] [Module ℝ V]
    {v : EuclideanSpace ℝ (Fin (n + 1))} {a b : V} (h : v ≠ 0 → a = b) :
    ‖v‖ ^ 2 • a = ‖v‖ ^ 2 • b := by
  by_cases hv : v = 0
  · simp [hv]
  · rw [h hv]

/-- The extension agrees with the given map on the non-free part. -/
theorem nonFreeExt_of_mem {V : Type*} [AddCommGroup V] [Module ℝ V] (Φ : Pt n → V)
    {x : Pt n} (hx : x ∈ nonFreePart n) : nonFreeExt Φ x = Φ x := by
  have hx0 : ‖(x 0 : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by simp
  rcases hx with h | h
  · have hs : nonFreeSum x = x 0 := by
      rw [nonFreeSum, h]
      module
    have hd : nonFreeDif x = 0 := by simp [nonFreeDif, h]
    have hxd : nonFreeDiag (x 0) = x := by
      funext i
      fin_cases i
      · rfl
      · exact h.symm
    rw [nonFreeExt, hs, hd, normalize_sphere, hxd, hx0]
    simp
  · have hs : nonFreeSum x = 0 := by simp [nonFreeSum, h]
    have hd : nonFreeDif x = x 0 := by
      rw [nonFreeDif, h, coe_neg_sphere]
      module
    have hxa : nonFreeAnti (x 0) = x := by
      funext i
      fin_cases i
      · rfl
      · exact h.symm
    rw [nonFreeExt, hs, hd, normalize_sphere, hxa, hx0]
    simp

/-- The extension under the antipodal map of a factor. -/
theorem nonFreeExt_negAt {V : Type*} [AddCommGroup V] [Module ℝ V] (Φ : Pt n → V)
    (x : Pt n) (i : Fin 2) :
    nonFreeExt Φ (Function.update x i (-x i)) =
      ‖nonFreeSum x‖ ^ 2 • Φ (Function.update (nonFreeDiag (normalize (nonFreeSum x))) i
        (-(nonFreeDiag (normalize (nonFreeSum x))) i)) +
      ‖nonFreeDif x‖ ^ 2 • Φ (Function.update (nonFreeAnti (normalize (nonFreeDif x))) i
        (-(nonFreeAnti (normalize (nonFreeDif x))) i)) := by
  fin_cases i
  · have hs : nonFreeSum (Function.update x 0 (-x 0)) = -nonFreeDif x := by
      simp only [nonFreeSum, nonFreeDif, Function.update_self, coe_neg_sphere]
      rw [Function.update_of_ne (by decide)]
      module
    have hd : nonFreeDif (Function.update x 0 (-x 0)) = -nonFreeSum x := by
      simp only [nonFreeSum, nonFreeDif, Function.update_self, coe_neg_sphere]
      rw [Function.update_of_ne (by decide)]
      module
    simp only [Fin.zero_eta, Fin.isValue]
    rw [nonFreeExt, hs, hd, norm_neg, norm_neg, add_comm]
    congr 1
    · refine sq_smul_congr fun hv => ?_
      rw [normalize_neg _ hv]
      congr 1
      funext j
      fin_cases j <;> simp [nonFreeDiag, nonFreeAnti]
    · refine sq_smul_congr fun hv => ?_
      rw [normalize_neg _ hv]
      congr 1
      funext j
      fin_cases j <;> simp [nonFreeDiag, nonFreeAnti]
  · have hs : nonFreeSum (Function.update x 1 (-x 1)) = nonFreeDif x := by
      simp only [nonFreeSum, nonFreeDif, Function.update_self, coe_neg_sphere]
      rw [Function.update_of_ne (by decide)]
      module
    have hd : nonFreeDif (Function.update x 1 (-x 1)) = nonFreeSum x := by
      simp only [nonFreeSum, nonFreeDif, Function.update_self, coe_neg_sphere]
      rw [Function.update_of_ne (by decide)]
      module
    simp only [Fin.mk_one, Fin.isValue]
    rw [nonFreeExt, hs, hd, add_comm]
    congr 3 <;>
    · funext j
      fin_cases j <;> simp [nonFreeDiag, nonFreeAnti]

/-- The extension under the swap of the factors. -/
theorem nonFreeExt_swap {V : Type*} [AddCommGroup V] [Module ℝ V] (Φ : Pt n → V)
    (x : Pt n) :
    nonFreeExt Φ (x ∘ Equiv.swap 0 1) =
      ‖nonFreeSum x‖ ^ 2 • Φ (nonFreeDiag (normalize (nonFreeSum x)) ∘ Equiv.swap 0 1) +
      ‖nonFreeDif x‖ ^ 2 • Φ (nonFreeAnti (normalize (nonFreeDif x)) ∘ Equiv.swap 0 1) := by
  have hs : nonFreeSum (x ∘ Equiv.swap 0 1) = nonFreeSum x := by
    simp only [nonFreeSum, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    congr 1
    exact add_comm _ _
  have hd : nonFreeDif (x ∘ Equiv.swap 0 1) = -nonFreeDif x := by
    simp only [nonFreeDif, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    module
  rw [nonFreeExt, hs, hd, norm_neg]
  congr 1
  refine sq_smul_congr fun hv => ?_
  rw [normalize_neg _ hv]
  congr 1
  funext j
  fin_cases j <;> simp [nonFreeAnti]

private theorem continuous_sumVec : Continuous (nonFreeSum (n := n)) := by
  unfold nonFreeSum
  fun_prop

private theorem continuous_difVec : Continuous (nonFreeDif (n := n)) := by
  unfold nonFreeDif
  fun_prop

private theorem continuous_antiPt : Continuous (nonFreeAnti (n := n)) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_id
  · exact continuous_neg

private theorem continuous_sq_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ψ : Examples.Sphere n → V} (hΨ : Continuous Ψ) {s : Pt n → EuclideanSpace ℝ (Fin (n + 1))}
    (hs : Continuous s) : Continuous fun x => ‖s x‖ ^ 2 • Ψ (normalize (s x)) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hΨ.continuousOn
  refine continuous_smul_of_bounded (by fun_prop) (fun x => hC _ (mem_univ _)) fun x hx => ?_
  have hs0 : s x ≠ 0 := fun h => hx (by simp [h])
  exact hΨ.continuousAt.comp ((continuousAt_normalize hs0).comp hs.continuousAt)

/-- The extension of a map continuous on the non-free part is continuous. -/
theorem continuous_nonFreeExt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Φ : Pt n → V} (hΦ : ContinuousOn Φ (nonFreePart n)) : Continuous (nonFreeExt Φ) := by
  have hd : Continuous (Φ ∘ nonFreeDiag) :=
    hΦ.comp_continuous (continuous_pi fun _ => continuous_id) nonFreeDiag_mem
  have ha : Continuous (Φ ∘ nonFreeAnti) := hΦ.comp_continuous continuous_antiPt nonFreeAnti_mem
  exact (continuous_sq_smul hd continuous_sumVec).add (continuous_sq_smul ha continuous_difVec)

/-- The extension of a `D₄`-map on the non-free part is a `D₄`-map. -/
theorem isD4Map_nonFreeExt {F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {G : Pt n → Fin 2 → Fin e → ℝ} (h : IsD4MapOn F G) :
    IsD4Map (nonFreeExt F) (nonFreeExt G) where
  continuous_F := continuous_nonFreeExt h.continuousOn_F
  continuous_G := continuous_nonFreeExt h.continuousOn_G
  sum_eq_zero x l := by
    simp only [nonFreeExt, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, h.sum_eq_zero _ (nonFreeDiag_mem _),
      h.sum_eq_zero _ (nonFreeAnti_mem _), mul_zero, add_zero]
  F_negAt x i l β := by
    rw [nonFreeExt_negAt]
    simp only [nonFreeExt, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      h.F_negAt _ (nonFreeDiag_mem _), h.F_negAt _ (nonFreeAnti_mem _)]
  G_negAt x i i' k := by
    rw [nonFreeExt_negAt]
    simp only [nonFreeExt, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      h.G_negAt _ (nonFreeDiag_mem _), h.G_negAt _ (nonFreeAnti_mem _)]
    ring
  F_swap x l β := by
    rw [nonFreeExt_swap]
    simp only [nonFreeExt, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      h.F_swap _ (nonFreeDiag_mem _), h.F_swap _ (nonFreeAnti_mem _)]
  G_swap x i k := by
    rw [nonFreeExt_swap]
    simp only [nonFreeExt, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      h.G_swap _ (nonFreeDiag_mem _), h.G_swap _ (nonFreeAnti_mem _)]

/-- On the non-free part, the extension has the same Walsh coordinates as the given maps. -/
theorem coordMap_nonFreeExt (F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ)
    (G : Pt n → Fin 2 → Fin e → ℝ) {x : Pt n} (hx : x ∈ nonFreePart n) :
    coordMap (nonFreeExt F) (nonFreeExt G) x = coordMap F G x := by
  simp only [coordMap, nonFreeExt_of_mem _ hx]

/-- On the non-free part, the zeros of the extension are those of the given maps. -/
theorem mem_zeroSet_nonFreeExt_iff {F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {G : Pt n → Fin 2 → Fin e → ℝ} {x : Pt n} (hx : x ∈ nonFreePart n) :
    x ∈ zeroSet (nonFreeExt F) (nonFreeExt G) ↔ x ∈ zeroSet F G := by
  simp only [zeroSet, Set.mem_ofPred_eq, nonFreeExt_of_mem _ hx]

/-- On the non-free part of the join, the joined map depends only on the values on the non-free
part of `(Sⁿ)²`. -/
theorem joinMap_nonFreeExt (F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ)
    (G : Pt n → Fin 2 → Fin e → ℝ) {z : Amb n} (hz : z ∈ joinNonFreePart n) :
    joinMap (nonFreeExt F) (nonFreeExt G) z = joinMap F G z := by
  by_cases h0 : z 0 = 0
  · simp [joinMap, h0]
  by_cases h1 : z 1 = 0
  · simp [joinMap, h1]
  have hp : ptOf z ∈ nonFreePart n := by
    rcases hz.2 with h | h | h | h
    · exact absurd h h0
    · exact absurd h h1
    · left
      simp only [ptOf, h]
    · right
      simp only [ptOf, h, normalize_neg _ h0]
  simp only [joinMap, coordMap, nonFreeExt_of_mem _ hp]

/-- **Equivariant homotopy of joins on the non-free part**, for `D₄`-maps defined on the
non-free part only (Proposition 6.2(a) of arXiv:2210.15423 for `n + 1 < 2m + e`): if the two maps
are nonzero on the diagonal, there is a continuous `D₄`-equivariant homotopy between their joins
on the non-free part of the join, with no zero there. The homotopy is defined, continuous and
equivariant on the whole of `ℝ × Amb n`. -/
theorem exists_joinHomotopy_nonFreePart
    {φ F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ} {ψ G : Pt n → Fin 2 → Fin e → ℝ}
    (hφ : IsD4MapOn φ ψ) (hFG : IsD4MapOn F G) (hdim : n + 1 < 2 * m + e)
    (hφd : ∀ x : Pt n, x 1 = x 0 → x ∉ zeroSet φ ψ)
    (hFd : ∀ x : Pt n, x 1 = x 0 → x ∉ zeroSet F G) :
    ∃ H : ℝ × Amb n → Tgt m e, Continuous H ∧ (dihedralAct n m e).Equivariant H ∧
      (∀ z ∈ joinNonFreePart n, H (0, z) = joinMap φ ψ z) ∧
      (∀ z ∈ joinNonFreePart n, H (1, z) = joinMap F G z) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ joinNonFreePart n, H (t, z) ≠ 0 := by
  obtain ⟨H, hH⟩ := exists_joinHomotopy_unshielded (isD4Map_nonFreeExt hφ)
    (isD4Map_nonFreeExt hFG) hdim
    (fun x hx => (mem_zeroSet_nonFreeExt_iff (Or.inl hx)).not.2 (hφd x hx))
    (fun x hx => (mem_zeroSet_nonFreeExt_iff (Or.inl hx)).not.2 (hFd x hx))
  refine ⟨H, hH.continuous, hH.equivariant, fun z hz => ?_, fun z hz => ?_,
    fun t ht z hz => hH.nonfree ht hz.1 hz.2⟩
  · rw [hH.at_zero, joinMap_nonFreeExt _ _ hz]
  · rw [hH.at_one, joinMap_nonFreeExt _ _ hz]

end TopComb.Dihedral
