module

public import ZeroSumRamsey.Defs
public import ZeroSumRamsey.Stochastic

/-!
# Theorem 3.1 (linear box-complex criterion) and Theorem 1.2 (Olson)

* `boxMap c`: for a coloring `c : V → G`, the linear map of the proof of Theorem 3.1, which sends
  the vertex `(v, g)` of `B(H)` to `(e_g − 𝟙/n) + i (e_{g c(v)} − 𝟙/n) ∈ ℂ^⊥[G]`
  (the composite `B(H) → Y → ℂ^⊥[G]` of the proof). It is equivariant (`boxMap_partShift`).
* `exists_zeroSum_of_boxMap_eq_zero`: a zero of `boxMap c` on `B(H)` gives a zero-sum hyperedge.
  The real parts make every part of the zero carry mass `1/n`, the imaginary parts make the
  weights `n λ_{g,ℓ}` a doubly stochastic matrix; Lemma 3.2 gives a permutation `π` with a
  transversal `a` satisfying `g c(a_g) = π(g)`, and the telescoping argument of Proposition 3.3
  orders the hyperedge `{a_g}` with product `1`.
* `theorem_3_1`: Theorem 3.1. `zeroSum_of_linear` is the same statement without `n ≥ 2`.
* `theorem_2_3`: Theorem 2.3 (Sarkaria), the paper's form of
  `TopComb.exists_zero_of_affine_groupDeletedJoin`.
* `theorem_1_2`: Olson's theorem, from Theorem 3.1 and Theorem 2.3 (`TopComb`), since the deleted
  join `(Δ_{2n−2})^{*n}_Δ` lies in the box complex of the complete `n`-uniform hypergraph.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace ZeroSumRamsey

section BoxMap

variable {G V : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype V] [DecidableEq V]

/-- The image of the vertex `(v, g)` of the box complex in the proof of Theorem 3.1:
`(e_g − 𝟙/n) + i (e_{g c(v)} − 𝟙/n)`. -/
def boxVertexImage (c : V → G) (g : G) (v : V) : G → ℂ := fun k =>
  ⟨(if g = k then 1 else 0) - (Fintype.card G : ℝ)⁻¹,
    (if g * c v = k then 1 else 0) - (Fintype.card G : ℝ)⁻¹⟩

/-- The linear map `B(H) → ℂ^⊥[G]` of the proof of Theorem 3.1, extended linearly from the
vertices. -/
def boxMap (c : V → G) : (G → V → ℝ) →ₗ[ℝ] (G → ℂ) where
  toFun x := ∑ g, ∑ v, x g v • boxVertexImage c g v
  map_add' x y := by simp only [Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' a x := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_sum, RingHom.id_apply]

omit [DecidableEq V] in
theorem boxMap_re (c : V → G) (x : G → V → ℝ) (k : G) :
    (boxMap c x k).re =
      ∑ g, ∑ v, x g v * ((if g = k then 1 else 0) - (Fintype.card G : ℝ)⁻¹) := by
  simp [boxMap, boxVertexImage, Complex.re_sum, Finset.sum_apply]

omit [DecidableEq V] in
theorem boxMap_im (c : V → G) (x : G → V → ℝ) (k : G) :
    (boxMap c x k).im =
      ∑ g, ∑ v, x g v * ((if g * c v = k then 1 else 0) - (Fintype.card G : ℝ)⁻¹) := by
  simp [boxMap, boxVertexImage, Complex.im_sum, Finset.sum_apply]

omit [DecidableEq V] in
/-- `boxMap c` takes values in `ℂ^⊥[G]`. -/
theorem sum_boxMap (c : V → G) (x : G → V → ℝ) : ∑ k, boxMap c x k = 0 := by
  have hn : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have key : ∀ (P : G → Prop) [DecidablePred P], (∃! k, P k) →
      ∑ k, ((if P k then (1 : ℝ) else 0) - (Fintype.card G : ℝ)⁻¹) = 0 := by
    intro P _ ⟨k₀, hk₀, huniq⟩
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn, sub_eq_zero,
      Finset.sum_boole]
    have : univ.filter P = {k₀} := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => huniq k h, fun h => h ▸ hk₀⟩
    simp [this]
  apply Complex.ext
  · rw [Complex.re_sum]
    simp only [boxMap_re, Complex.zero_re]
    rw [Finset.sum_comm]
    refine sum_eq_zero fun g _ => ?_
    rw [Finset.sum_comm]
    refine sum_eq_zero fun v _ => ?_
    rw [← mul_sum, key (fun k => g = k) ⟨g, rfl, fun _ h => h.symm⟩, mul_zero]
  · rw [Complex.im_sum]
    simp only [boxMap_im, Complex.zero_im]
    rw [Finset.sum_comm]
    refine sum_eq_zero fun g _ => ?_
    rw [Finset.sum_comm]
    refine sum_eq_zero fun v _ => ?_
    rw [← mul_sum, key (fun k => g * c v = k) ⟨g * c v, rfl, fun _ h => h.symm⟩, mul_zero]

omit [DecidableEq V] in
/-- `boxMap c` is `G`-equivariant. -/
theorem boxMap_partShift (c : V → G) (a : G) (x : G → V → ℝ) :
    boxMap c (partShift a x) = partShift a (boxMap c x) := by
  funext k
  apply Complex.ext
  · rw [partShift_apply, boxMap_re, boxMap_re, ← Equiv.sum_comp (Equiv.mulLeft a)]
    refine sum_congr rfl fun g _ => sum_congr rfl fun v _ => ?_
    simp only [Equiv.coe_mulLeft, partShift_apply, inv_mul_cancel_left]
    by_cases h : a * g = k
    · have h' : g = a⁻¹ * k := eq_inv_mul_iff_mul_eq.mpr h
      simp [h']
    · have h' : ¬ g = a⁻¹ * k := fun h' => h (eq_inv_mul_iff_mul_eq.mp h')
      simp [h, h']
  · rw [partShift_apply, boxMap_im, boxMap_im, ← Equiv.sum_comp (Equiv.mulLeft a)]
    refine sum_congr rfl fun g _ => sum_congr rfl fun v _ => ?_
    simp only [Equiv.coe_mulLeft, partShift_apply, inv_mul_cancel_left]
    by_cases h : a * g * c v = k
    · have h' : g * c v = a⁻¹ * k := eq_inv_mul_iff_mul_eq.mpr (by rw [← mul_assoc, h])
      simp [h, h']
    · have h' : ¬ g * c v = a⁻¹ * k := fun h' =>
        h (by rw [mul_assoc]; exact eq_inv_mul_iff_mul_eq.mp h')
      simp [h, h']

/-- A zero of `boxMap c` on the box complex gives a zero-sum hyperedge. -/
theorem exists_zeroSum_of_boxMap_eq_zero (c : V → G) {H : Set (Finset V)}
    (hH : ∀ e ∈ H, e.card = Fintype.card G) {x : G → V → ℝ} (hx : x ∈ boxCx G H)
    (h0 : boxMap c x = 0) : ∃ e ∈ H, IsZeroSum c e := by
  set n : ℝ := (Fintype.card G : ℝ) with hn_def
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hpos : 0 < n := by positivity
  -- Every part carries mass `1/n`.
  have hrow : ∀ k, ∑ v, x k v = n⁻¹ := by
    intro k
    have h := boxMap_re c x k
    rw [h0, Pi.zero_apply, Complex.zero_re] at h
    simp only [mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, ← sum_mul] at h
    rw [Finset.sum_comm (f := fun g v => if g = k then x g v else 0)] at h
    simp only [Finset.sum_ite_eq', mem_univ, ite_true] at h
    rw [hx.2.1, one_mul] at h
    linarith
  have hcol : ∀ k, ∑ g, ∑ v, (if g * c v = k then x g v else 0) = n⁻¹ := by
    intro k
    have h := boxMap_im c x k
    rw [h0, Pi.zero_apply, Complex.zero_im] at h
    simp only [mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, ← sum_mul] at h
    rw [hx.2.1, one_mul] at h
    linarith
  -- The matrix `n λ_{g,ℓ}` is doubly stochastic.
  let M : Matrix G G ℝ := fun g l => n * ∑ v, (if g * c v = l then x g v else 0)
  have hM : M ∈ doublyStochastic ℝ G := by
    refine mem_doublyStochastic_iff_sum.mpr ⟨fun g l => ?_, fun g => ?_, fun l => ?_⟩
    · exact mul_nonneg hpos.le (sum_nonneg fun v _ => by split_ifs; exacts [hx.1 g v, le_rfl])
    · simp only [M, ← mul_sum]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, mem_univ, ite_true]
      rw [hrow g, mul_inv_cancel₀ hn]
    · simp only [M, ← mul_sum]
      rw [hcol l, mul_inv_cancel₀ hn]
  obtain ⟨π, hπ⟩ := exists_perm_pos_of_mem_doublyStochastic hM
  have htrans : ∀ g, ∃ v, g * c v = π g ∧ 0 < x g v := by
    intro g
    by_contra h
    push Not at h
    have hle : ∑ v, (if g * c v = π g then x g v else 0) ≤ 0 :=
      sum_nonpos fun v _ => by split_ifs with hv; exacts [h v hv, le_rfl]
    have := hπ g
    simp only [M] at this
    nlinarith
  choose a hac hapos using htrans
  have hsupp : ∀ g, a g ∈ supp (x g) := fun g => mem_supp.mpr (hapos g).ne'
  have he : univ.image a ∈ H := hx.2.2 (fun g => ⟨a g, hsupp g⟩) a hsupp
  have hinj : Function.Injective a := by
    have hcard := hH _ he
    rw [← card_univ] at hcard
    intro g g' hgg'
    exact card_image_iff.mp hcard (mem_univ g) (mem_univ g') hgg'
  refine ⟨univ.image a, he, ?_⟩
  -- The colors are the quotients `g⁻¹ π(g)`; order them along the cycles of `π`.
  obtain ⟨l, hnd, hall, hprod⟩ := exists_list_prod_inv_mul_eq_one (id : G → G) π
  let ae : G → univ.image a := fun g => ⟨a g, mem_image_of_mem a (mem_univ g)⟩
  have haeinj : Function.Injective ae := fun g g' h => hinj (congrArg Subtype.val h)
  obtain ⟨σ, hσ⟩ := exists_equiv_ofFn_eq_map (Fintype.card_coe (univ.image a)) (l.map ae)
    (hnd.map haeinj) (fun ⟨v, hv⟩ => by
      obtain ⟨g, -, rfl⟩ := mem_image.mp hv
      exact List.mem_map.mpr ⟨g, hall g, rfl⟩) (fun y => c y)
  refine ⟨σ, ?_⟩
  rw [hσ, List.map_map, ← hprod]
  congr 1
  refine List.map_congr_left fun g _ => ?_
  simp only [Function.comp_apply, ae, id]
  rw [← hac g, inv_mul_cancel_left]

end BoxMap

/-- Theorem 3.1 without the hypothesis `n ≥ 2`. -/
theorem zeroSum_of_linear {G V : Type*} [Group G] [Fintype G] [Fintype V] [DecidableEq V]
    (H : Set (Finset V)) (hH : ∀ e ∈ H, e.card = Fintype.card G)
    (hlin : ∀ f : (G → V → ℝ) →ₗ[ℝ] (G → ℂ), (∀ x, ∑ g, f x g = 0) →
      (∀ g x, f (partShift g x) = partShift g (f x)) → ∃ x ∈ boxCx G H, f x = 0)
    (c : V → G) : ∃ e ∈ H, IsZeroSum c e := by
  classical
  obtain ⟨x, hx, h0⟩ := hlin (boxMap c) (sum_boxMap c) (boxMap_partShift c)
  exact exists_zeroSum_of_boxMap_eq_zero c hH hx h0

/-- **Theorem 3.1.** Let `n ≥ 2`, let `H` be an `n`-uniform hypergraph, and let `G` be a group of
order `n`. If every equivariant linear map `B(H) → ℂ^⊥[G]` has a zero, then every `G`-coloring of
`H` has a zero-sum hyperedge. -/
theorem theorem_3_1 {G V : Type*} [Group G] [Fintype G] [Fintype V] [DecidableEq V]
    (_hn : 2 ≤ Fintype.card G) (H : Set (Finset V)) (hH : ∀ e ∈ H, e.card = Fintype.card G)
    (hlin : ∀ f : (G → V → ℝ) →ₗ[ℝ] (G → ℂ), (∀ x, ∑ g, f x g = 0) →
      (∀ g x, f (partShift g x) = partShift g (f x)) → ∃ x ∈ boxCx G H, f x = 0)
    (c : V → G) : ∃ e ∈ H, IsZeroSum c e :=
  zeroSum_of_linear H hH hlin c

/-- **Theorem 2.3** (Sarkaria). Let `m, n ≥ 2` and let `U` be a real `(m − 1)`-dimensional
representation of a group `G` of order `n` whose only fixed vector is the origin. Then every
linear `G`-equivariant map `(Δ_{m−1})^{*n}_Δ → U` has a zero. A linear map on the deleted join is
the restriction of a linear map on `G → Fin m → ℝ`; equivariance is required on the deleted
join. The proof is `TopComb.exists_zero_of_affine_groupDeletedJoin`. -/
theorem theorem_2_3 {G U : Type*} [Group G] [Fintype G] [AddCommGroup U] [Module ℝ U]
    [FiniteDimensional ℝ U] {m : ℕ} (hm : 2 ≤ m) (_hn : 2 ≤ Fintype.card G)
    (ρ : Representation ℝ G U) (hfix : ∀ u, (∀ g, ρ g u = u) → u = 0)
    (hdim : Module.finrank ℝ U = m - 1) (f : (G → Fin m → ℝ) →ₗ[ℝ] U)
    (heq : ∀ g, ∀ x ∈ groupDeletedJoin G (Fin m), f (partShift g x) = ρ g (f x)) :
    ∃ x ∈ groupDeletedJoin G (Fin m), f x = 0 :=
  exists_zero_of_affine_groupDeletedJoin ρ hfix (by rw [hdim, Fintype.card_fin]; omega)
    f.toAffineMap heq

/-- **Theorem 1.2** (Olson). Let `a_1, …, a_{2n−1}` be elements of a group `G` of order `n`. Then
there are `n` distinct indices `i_1, …, i_n` with `a_{i_1} ⋯ a_{i_n} = 1`. -/
theorem theorem_1_2 {G : Type*} [Group G] [Fintype G] (a : Fin (2 * Fintype.card G - 1) → G) :
    ∃ σ : Fin (Fintype.card G) ↪ Fin (2 * Fintype.card G - 1), (List.ofFn (a ∘ σ)).prod = 1 := by
  classical
  have hn : 1 ≤ Fintype.card G := Fintype.card_pos
  let H : Set (Finset (Fin (2 * Fintype.card G - 1))) := {e | e.card = Fintype.card G}
  obtain ⟨e, he, hz⟩ := zeroSum_of_linear H (fun e he => he) (fun f hsum hequiv => by
    let f' : (G → Fin (2 * Fintype.card G - 1) → ℝ) →ₗ[ℝ] cPerp G :=
      f.codRestrict (cPerp G) fun x => mem_cPerp.mpr (hsum x)
    obtain ⟨x, hx, hx0⟩ := exists_zero_of_affine_groupDeletedJoin (cPerpRep G)
      eq_zero_of_cPerpRep_fixed (by rw [finrank_cPerp, Fintype.card_fin]; omega)
      f'.toAffineMap (fun g x _ => Subtype.ext (hequiv g x))
    exact ⟨x, groupDeletedJoin_subset_boxCx (fun e he => he) hx,
      congrArg Subtype.val hx0⟩) a
  obtain ⟨σ, hσ⟩ := hz
  have hcard : e.card = Fintype.card G := he
  refine ⟨⟨fun k => (σ (Fin.cast hcard.symm k) : Fin (2 * Fintype.card G - 1)),
    fun k k' h => ?_⟩, ?_⟩
  · simpa using σ.injective (Subtype.ext h)
  · rw [← hσ, List.ofFn_congr hcard]
    rfl

end ZeroSumRamsey
