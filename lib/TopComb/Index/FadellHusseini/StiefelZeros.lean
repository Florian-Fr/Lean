module

public import TopComb.Index.FadellHusseini.BourginYang
public import TopComb.Index.Products.Stiefel

@[expose] public section

/-!
# Bourgin–Yang theorems for Stiefel manifolds

Let generator `i` of `(ℤ/2)^k` act on the Stiefel manifold `V_k(ℝ^n)` by negating the `i`-th vector
of a frame.

* `card_add_coveringDim_zeros_stiefel`: if `(∏ⱼ ∑_{i ∈ S j} Xᵢ) * ∏_{i<j} (Xᵢ + Xⱼ)` is not in
  `⟨X₀ⁿ, …, X_{k-1}ⁿ⟩ ⊆ 𝔽₂[X₀, …, X_{k-1}]`, then the zero set of every equivariant map
  `V_k(ℝ^n) → ⨁_{j ∈ ι} ℝ_{χ_{S j}}` has covering dimension at least `dim V_k(ℝ^n) - |ι|`, where
  `dim V_k(ℝ^n) = k (n - 1) - k (k - 1) / 2`.
* `sum_add_coveringDim_zeros_stiefel`: the case of the targets `ℝ^{c 0} ⊕ ⋯ ⊕ ℝ^{c (k-1)}` with
  `c j + j + 1 ≤ n`, generator `i` acting by `-1` on `ℝ^{c i}` only.
* `choose_two_le_coveringDim_zeros_stiefel`: the zero set of an equivariant map
  `V_k(ℝ^n) → (ℝ_{ε₀} ⊕ ⋯ ⊕ ℝ_{ε_{k-1}})^{⊕(n-k)}` has covering dimension at least
  `k (k - 1) / 2`. This is the dimension of `O(k)`, the zero set for the map that sends a frame to
  the coordinates of its vectors in the last `n - k` directions.

The existence of a zero in the last case is the theorem of E. Fadell and S. Husseini, *An
ideal-valued cohomological index theory with applications to Borsuk–Ulam and Bourgin–Yang
theorems*, Ergodic Theory Dynam. Systems 8* (1988), 73–85
(`TopComb.Products.exists_zero_stiefel_fadellHusseini`). As in the proof of that theorem in
`TopComb.Index.Products.Stiefel`, `V_k(ℝ^n)` is the subset of `(S^{n-1})^k` cut out by the
equations `⟨vᵢ, vⱼ⟩ = 0`, `i < j`; the map is extended equivariantly to `(S^{n-1})^k`, and the
theorem for products of spheres applies to the extended map together with these equations.
-/

noncomputable section

open Finset

namespace TopComb.FadellHusseini

open MvPolynomial Examples

variable {k m : ℕ}

/-- The Stiefel manifold as an invariant subset of `(S^m)^k`. -/
private def frames (k m : ℕ) : SubMulAction (E2 k) (Fin k → Sphere m) where
  carrier := {x | ∀ p : Σ i : Fin k, ↥(Ioi i),
    inner ℝ (x p.1 : EuclideanSpace ℝ (Fin (m + 1))) (x p.2.1) = 0}
  smul_mem' g x hx p := by
    change inner ℝ ((toUnits (g p.1) • x p.1 : Sphere m) : EuclideanSpace ℝ (Fin (m + 1)))
      (toUnits (g p.2.1) • x p.2.1 : Sphere m) = 0
    rw [TauCeti.Sphere.coe_intUnits_smul, TauCeti.Sphere.coe_intUnits_smul, inner_smul_left,
      inner_smul_right, hx p, mul_zero, mul_zero]

/-- The frame of a point of `frames k m`. -/
private def toFrame (x : frames k m) : Z2.Stiefel k (m + 1) :=
  (⟨fun i => (x.1 i : EuclideanSpace ℝ (Fin (m + 1))).ofLp, by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [WithLp.toLp_ofLp]
    by_cases hij : i = j
    · subst hij
      simp [norm_eq_of_mem_sphere]
    · simp only [hij, ↓reduceIte]
      rcases lt_or_gt_of_ne hij with h | h
      · exact x.2 ⟨i, j, mem_Ioi.mpr h⟩
      · rw [real_inner_comm]
        exact x.2 ⟨j, i, mem_Ioi.mpr h⟩⟩ : TauCeti.finiteOrthonormalFrame ℝ k (m + 1))

private theorem toSpheres_toFrame (x : frames k m) : (toFrame x).toSpheres = x.1 :=
  funext fun i => Subtype.ext (by simp [Z2.Stiefel.toSpheres, toFrame, Z2.Stiefel.vec])

private theorem continuous_toFrame : Continuous (toFrame (k := k) (m := m)) := by
  rw [(Z2.Stiefel.isClosedEmbedding_toSpheres k m).isInducing.continuous_iff]
  exact continuous_subtype_val.congr fun x => (toSpheres_toFrame x).symm

private theorem toSpheres_mem (f : Z2.Stiefel k (m + 1)) : f.toSpheres ∈ frames k m := fun p => by
  have h := orthonormal_iff_ite.mp f.orthonormal p.1 p.2.1
  rwa [ite_eq_right (ne_of_lt (mem_Ioi.mp p.2.2))] at h

private theorem card_pairs (k : ℕ) : Fintype.card (Σ i : Fin k, ↥(Ioi i)) = k.choose 2 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe, Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => k - 1 - i), sum_range_reflect (fun i => i),
    sum_range_id, Nat.choose_two_right]

/-- **A Bourgin–Yang theorem for Stiefel manifolds, ideal form.** Let generator `i` of `(ℤ/2)^k`
act on `V_k(ℝ^{m+1})` by negating the `i`-th vector, and let coordinate `j` of the continuous map
`φ : V_k(ℝ^{m+1}) → ℝ^ι` change sign under generator `i` exactly when `i ∈ S j`. If
`(∏ⱼ ∑_{i ∈ S j} Xᵢ) * ∏_{i<j} (Xᵢ + Xⱼ) ∉ ⟨Xᵢ^{m+1}⟩` in `𝔽₂[X₀, …, X_{k-1}]`, then the zero set of
`φ` has covering dimension at least `k m - k (k - 1) / 2 - |ι|`. -/
theorem card_add_coveringDim_zeros_stiefel {ι : Type*} [Fintype ι] (S : ι → Finset (Fin k))
    (hFH : (∏ j, ∑ i ∈ S j, (MvPolynomial.X i : MvPolynomial (Fin k) (ZMod 2))) *
      Products.pairProd k ∉ Ideal.span (Set.range fun i => MvPolynomial.X i ^ (m + 1)))
    (φ : Z2.Stiefel k (m + 1) → ι → ℝ) (hφ : Continuous φ)
    (heq : ∀ f i j, φ (f.negAt i) j = (if i ∈ S j then -1 else 1) * φ f j) :
    ((k * m : ℕ) : WithBot ℕ∞) ≤
      ((Fintype.card ι + k.choose 2 : ℕ) : WithBot ℕ∞) + coveringDim {f | φ f = 0} := by
  classical
  let P (x : Fin k → Sphere m) (p : Σ i : Fin k, ↥(Ioi i)) : ℝ :=
    inner ℝ (x p.1 : EuclideanSpace ℝ (Fin (m + 1))) (x p.2.1)
  have hP : Continuous P := continuous_pi fun p =>
    (continuous_subtype_val.comp (continuous_apply _)).inner
      (continuous_subtype_val.comp (continuous_apply _))
  have hclosed : IsClosed (frames k m : Set (Fin k → Sphere m)) := by
    have h : (frames k m : Set (Fin k → Sphere m)) = {x | P x = 0} := by
      ext x
      exact ⟨fun h => funext h, fun h p => congrFun h p⟩
    rw [h]
    exact isClosed_eq hP continuous_const
  -- the generators on frames
  have hgen (i : Fin k) (x : frames k m) :
      toFrame ((Pi.mulSingle i (Multiplicative.ofAdd 1) : E2 k) • x) = (toFrame x).negAt i := by
    apply (Z2.Stiefel.isClosedEmbedding_toSpheres k m).injective
    rw [toSpheres_toFrame, Z2.Stiefel.negAt, ← Products.flipSpheres_toSpheres, toSpheres_toFrame]
    refine (mulSingle_smul_spheres i x.1).trans (funext fun l => ?_)
    by_cases hl : l = i
    · subst hl
      simp [Products.flipSpheres]
    · simp [Products.flipSpheres, hl]
  obtain ⟨G, hG, hGeq, hGZ⟩ := exists_extension_realChar S hclosed (fun j x => φ (toFrame x) j)
    (fun j => (continuous_apply j).comp (hφ.comp continuous_toFrame))
    (fun j g x => apply_smul_of_generators (f := fun x => φ (toFrame x) j)
      (fun i x => by rw [hgen, heq]) g x)
  let S' : ι ⊕ (Σ i : Fin k, ↥(Ioi i)) → Finset (Fin k) :=
    Sum.elim S fun p => {p.1, p.2.1}
  have hpoly : (∏ j, ∑ i ∈ S' j, (MvPolynomial.X i : MvPolynomial (Fin k) (ZMod 2))) =
      (∏ j, ∑ i ∈ S j, (MvPolynomial.X i : MvPolynomial (Fin k) (ZMod 2))) *
        Products.pairProd k := by
    rw [Fintype.prod_sum_type]
    congr 1
    rw [Products.pairProd, Fintype.prod_sigma]
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_coe_sort (Ioi i)]
    exact prod_congr rfl fun j _ => sum_pair (ne_of_lt (mem_Ioi.mp j.2))
  have hcoe (x : Sphere m) : ((-x : Sphere m) : EuclideanSpace ℝ (Fin (m + 1))) = -x := rfl
  let Φ (x : Fin k → Sphere m) : ι ⊕ (Σ i : Fin k, ↥(Ioi i)) → ℝ :=
    Sum.elim (fun j => G j x) (P x)
  have h := sum_le_card_add_coveringDim_zeros (fun _ : Fin k => m) S' (by rwa [hpoly]) Φ
    (continuous_pi fun c => by
      rcases c with j | p
      · exact hG j
      · exact (continuous_apply p).comp hP)
    (fun x i c => by
      rcases c with j | p
      · rw [← mulSingle_smul_spheres]
        exact (hGeq j _ x).trans (by rw [realChar_mulSingle]; rfl)
      · obtain ⟨a, b, hb⟩ := p
        have hab : a ≠ b := ne_of_lt (mem_Ioi.mp hb)
        change P _ _ = (if i ∈ ({a, b} : Finset (Fin k)) then -1 else 1) * P x _
        simp only [P, mem_insert, mem_singleton]
        by_cases ha : i = a
        · subst ha
          simp [hab.symm, hcoe, inner_neg_left]
        · by_cases hb' : i = b
          · subst hb'
            simp [hab, hcoe, inner_neg_right]
          · simp [ha, hb', Ne.symm ha, Ne.symm hb'])
  have himage : {x | Φ x = 0} = Z2.Stiefel.toSpheres '' {f | φ f = 0} := by
    ext x
    constructor
    · intro hx
      let y : frames k m := ⟨x, fun p => congrFun hx (Sum.inr p)⟩
      exact ⟨toFrame y, funext fun j => (hGZ j y).symm.trans (congrFun hx (Sum.inl j)),
        toSpheres_toFrame y⟩
    · rintro ⟨f, hf, rfl⟩
      let y : frames k m := ⟨_, toSpheres_mem f⟩
      have hy : toFrame y = f :=
        (Z2.Stiefel.isClosedEmbedding_toSpheres k m).injective (toSpheres_toFrame y)
      refine funext fun c => ?_
      rcases c with j | p
      · exact (hGZ j y).trans (by rw [hy]; exact congrFun hf j)
      · exact toSpheres_mem f p
  let e := (Z2.Stiefel.isClosedEmbedding_toSpheres k m).isEmbedding.homeomorphImage {f | φ f = 0}
  rw [himage, ← e.coveringDim_congr, Fintype.card_sum, card_pairs, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul] at h
  exact h

/-- **The zero set of an equivariant map on a Stiefel manifold.** Let generator `i` of `(ℤ/2)^k`
act on `V_k(ℝ^n)` by negating the `i`-th vector, and let `c j + j + 1 ≤ n` for every `j < k`. The
zero set of a continuous map `φ : V_k(ℝ^n) → ℝ^{c 0} ⊕ ⋯ ⊕ ℝ^{c (k-1)}` on which generator `i` acts
by `-1` exactly on the summand `ℝ^{c i}` has covering dimension at least
`k (n - 1) - k (k - 1) / 2 - ∑ⱼ c j`. The existence of a zero is
`TopComb.Products.exists_zero_stiefel_le`. -/
theorem sum_add_coveringDim_zeros_stiefel {n : ℕ} (c : Fin k → ℕ)
    (hc : ∀ j : Fin k, c j + j + 1 ≤ n) (φ : Z2.Stiefel k n → (Σ j : Fin k, Fin (c j)) → ℝ)
    (hφ : Continuous φ)
    (heq : ∀ f i p, φ (f.negAt i) p = (if i = p.1 then -1 else 1) * φ f p) :
    ((k * (n - 1) : ℕ) : WithBot ℕ∞) ≤
      ((∑ j, c j + k.choose 2 : ℕ) : WithBot ℕ∞) + coveringDim {f | φ f = 0} := by
  classical
  cases n with
  | zero =>
    obtain ⟨f, hf⟩ := Products.exists_zero_stiefel_le c hc φ hφ heq
    have : Nonempty {f | φ f = 0} := ⟨f, hf⟩
    rw [Nat.zero_sub, mul_zero]
    exact add_nonneg (by exact_mod_cast Nat.zero_le _) (coveringDim_nonneg_of_nonempty _)
  | succ m =>
    have h := card_add_coveringDim_zeros_stiefel (m := m)
      (fun p : (Σ j : Fin k, Fin (c j)) => {p.1})
      (by
        have hprod : ∏ p : (Σ j : Fin k, Fin (c j)),
            ∑ i ∈ ({p.1} : Finset (Fin k)), (MvPolynomial.X i : MvPolynomial (Fin k) (ZMod 2)) =
              ∏ j, MvPolynomial.X j ^ c j := by
          rw [Fintype.prod_sigma]
          simp
        rw [hprod, mul_comm, Products.not_mem_span_mul_iff _ (fun _ => m) c fun j => by
          have := hc j
          simp only
          omega]
        exact Products.not_mem_span_X_pow_mono (a := fun i : Fin k => (i : ℕ)) (fun i => by
          have := hc i
          simp only
          omega) (Products.pairProd_not_mem_span k)) φ hφ
      fun f i p => by simpa only [mem_singleton] using heq f i p
    simpa using h

/-- **The Bourgin–Yang theorem of Fadell–Husseini type for Stiefel manifolds.** Let generator `i` of
`(ℤ/2)^k` act on `V_k(ℝ^n)`, `k ≤ n`, by negating the `i`-th vector. The zero set of a continuous
map `φ : V_k(ℝ^n) → (ℝ_{ε₀} ⊕ ⋯ ⊕ ℝ_{ε_{k-1}})^{⊕(n-k)}` (coordinates indexed by
`Fin k × Fin (n - k)`, generator `i` changing the sign of the coordinates `(i, t)` only) has
covering dimension at least `k (k - 1) / 2`. -/
theorem choose_two_le_coveringDim_zeros_stiefel {n : ℕ} (hk : k ≤ n)
    (φ : Z2.Stiefel k n → Fin k × Fin (n - k) → ℝ) (hφ : Continuous φ)
    (heq : ∀ f i p, φ (f.negAt i) p = (if i = p.1 then -1 else 1) * φ f p) :
    ((k.choose 2 : ℕ) : WithBot ℕ∞) ≤ coveringDim {f | φ f = 0} := by
  let e := Equiv.sigmaEquivProd (Fin k) (Fin (n - k))
  have h := sum_add_coveringDim_zeros_stiefel (fun _ => n - k)
    (fun j => by have := j.isLt; omega) (fun f p => φ f (e p))
    (continuous_pi fun p => (continuous_apply (e p)).comp hφ) fun f i p => heq f i (e p)
  have hset : {f | (fun p => φ f (e p)) = 0} = {f | φ f = 0} := by
    ext f
    exact ⟨fun hf => funext fun p => by simpa [e] using congrFun hf (e.symm p),
      fun hf => funext fun p => congrFun hf (e p)⟩
  rw [hset, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  have hnum : k * (n - 1) = k * (n - k) + k.choose 2 + k.choose 2 := by
    have h2 : k.choose 2 + k.choose 2 = k * (k - 1) := by
      rw [← two_mul, Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp
    · rw [add_assoc, h2, ← mul_add]
      congr 1
      omega
  rw [hnum] at h
  cases hc : coveringDim {f | φ f = 0} using WithBot.recBotCoe with
  | bot =>
    rw [hc, WithBot.add_bot] at h
    exact absurd (le_bot_iff.mp h) (by exact WithBot.coe_ne_bot)
  | coe d =>
    cases d using ENat.recTopCoe with
    | top => exact le_top
    | coe d =>
      have hd : ((d : ℕ∞) : WithBot ℕ∞) = ((d : ℕ) : WithBot ℕ∞) := rfl
      rw [hc, hd, ← Nat.cast_add, Nat.cast_le] at h
      rw [hd, Nat.cast_le]
      omega

end TopComb.FadellHusseini
