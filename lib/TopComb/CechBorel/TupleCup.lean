module

public import TopComb.CechBorel.TupleSequence

@[expose] public section

/-!
# Cup products of equivariant tuple cochains

For a pairing `μ : M₁ × M₂ → M₃` of representations of `G` with
`μ(ρ₁(g) a, ρ₂(g) b) = ρ₃(g) μ(a, b)` (`CechBorel.CoeffPairing`), the Alexander–Whitney product
`(c ∪ d)(w₀, …, w_{p+q}) = μ(c(w₀, …, w_p), d(w_p, …, w_{p+q}))` of equivariant tuple cochains is
again equivariant. If `c` vanishes on `L₁` and `d` on `L₂`, it vanishes on every `L₃` each of whose
tuples spans a face of `L₁` or of `L₂`; this gives the relative products.

* `CechBorel.cupCochain`, `CechBorel.coboundary_cupCochain`: the product and the Leibniz rule.
* `CechBorel.tupleCohomologyCup`, `CechBorel.tupleCohomologyCup_cocycleClass`: the product
  `Hᵖ(K, L₁; ρ₁) × H^q(K, L₂; ρ₂) → H^{p+q}(K, L₃; ρ₃)`.
* `CechBorel.tupleCohomologyCup_naturality`, `CechBorel.tupleCohomologyCup_assoc`,
  `CechBorel.one_tupleCohomologyCup`, `CechBorel.tupleCohomologyCup_one`: naturality,
  associativity and unit. The product of cochains is strictly natural, associative and unital.
-/

noncomputable section

open CategoryTheory Finset Finsupp TopComb.Smith

namespace TopComb.CechBorel

universe u v

section Lift

variable {R : Type*} [CommRing R] {Z₁ Z₂ H₁ H₂ N : Type*} [AddCommGroup Z₁] [AddCommGroup Z₂]
  [AddCommGroup H₁] [AddCommGroup H₂] [AddCommGroup N] [Module R Z₁] [Module R Z₂] [Module R H₁]
  [Module R H₂] [Module R N] {π₁ : Z₁ →ₗ[R] H₁} {π₂ : Z₂ →ₗ[R] H₂}

/-- The values of such a bilinear map depend only on the images in the quotients. -/
theorem pairing_eq_of_eq (β : Z₁ →ₗ[R] Z₂ →ₗ[R] N) (h₁ : ∀ a b, π₁ a = 0 → β a b = 0)
    (h₂ : ∀ a b, π₂ b = 0 → β a b = 0) (a a' : Z₁) (b b' : Z₂) (ha : π₁ a = π₁ a')
    (hb : π₂ b = π₂ b') : β a b = β a' b' := by
  have e₁ := h₁ (a - a') b (by rw [map_sub, ha, sub_self])
  have e₂ := h₂ a' (b - b') (by rw [map_sub, hb, sub_self])
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at e₁
  rw [map_sub, sub_eq_zero] at e₂
  exact e₁.trans e₂

/-- **Bilinear maps on quotients**: a bilinear map on `Z₁ × Z₂` that vanishes when one of the
arguments lies in the kernel of the surjection `Zᵢ → Hᵢ` induces a bilinear map on `H₁ × H₂`. -/
def liftPairing (hπ₁ : Function.Surjective π₁) (hπ₂ : Function.Surjective π₂)
    (β : Z₁ →ₗ[R] Z₂ →ₗ[R] N) (h₁ : ∀ a b, π₁ a = 0 → β a b = 0)
    (h₂ : ∀ a b, π₂ b = 0 → β a b = 0) : H₁ →ₗ[R] H₂ →ₗ[R] N :=
  have key := pairing_eq_of_eq β h₁ h₂
  have s₁ := Function.surjInv_eq hπ₁
  have s₂ := Function.surjInv_eq hπ₂
  LinearMap.mk₂ R (fun x y => β (Function.surjInv hπ₁ x) (Function.surjInv hπ₂ y))
    (fun x x' y => by
      rw [← LinearMap.add_apply, ← map_add]
      exact key _ _ _ _ (by rw [map_add, s₁, s₁, s₁]) rfl)
    (fun r x y => by
      rw [← LinearMap.smul_apply, ← map_smul]
      exact key _ _ _ _ (by rw [map_smul, s₁, s₁]) rfl)
    (fun x y y' => by
      rw [← map_add]
      exact key _ _ _ _ rfl (by rw [map_add, s₂, s₂, s₂]))
    fun r x y => by
      rw [← map_smul]
      exact key _ _ _ _ rfl (by rw [map_smul, s₂, s₂])

theorem liftPairing_apply (hπ₁ : Function.Surjective π₁) (hπ₂ : Function.Surjective π₂)
    (β : Z₁ →ₗ[R] Z₂ →ₗ[R] N) (h₁ : ∀ a b, π₁ a = 0 → β a b = 0)
    (h₂ : ∀ a b, π₂ b = 0 → β a b = 0) (a : Z₁) (b : Z₂) :
    liftPairing hπ₁ hπ₂ β h₁ h₂ (π₁ a) (π₂ b) = β a b :=
  pairing_eq_of_eq β h₁ h₂ _ _ _ _ (Function.surjInv_eq hπ₁ _) (Function.surjInv_eq hπ₂ _)

end Lift

section Formal

variable {W : Type u} {R : Type v} [CommRing R] {N₁ N₂ N₃ : Type*} [AddCommGroup N₁]
  [AddCommGroup N₂] [AddCommGroup N₃] [Module R N₁] [Module R N₂] [Module R N₃]

/-- **The Alexander–Whitney product on a vertex sequence** of functions of tuples. -/
def seqProd (μ : N₁ →ₗ[R] N₂ →ₗ[R] N₃) {p q : ℕ} (c : (Fin (p + 1) → W) → N₁)
    (d : (Fin (q + 1) → W) → N₂) (w : ℕ → W) : N₃ :=
  μ (c (seqSeg p w)) (d (seqSeg q fun i => w (p + i)))

/-- The coboundary of a function of tuples, on a vertex sequence. -/
def seqCob (R : Type v) [CommRing R] {N : Type*} [AddCommGroup N] [Module R N] {p : ℕ}
    (c : (Fin (p + 1) → W) → N) (w : ℕ → W) : N :=
  ∑ j ∈ range (p + 2), (-1 : R) ^ j • c (seqSeg p (seqDel j w))

/-- **The Leibniz rule for functions of tuples.** -/
theorem seqProd_leibniz (μ : N₁ →ₗ[R] N₂ →ₗ[R] N₃) {p q : ℕ} (c : (Fin (p + 1) → W) → N₁)
    (d : (Fin (q + 1) → W) → N₂) (w : ℕ → W) :
    ∑ j ∈ range (p + q + 2), (-1 : R) ^ j • seqProd μ c d (seqDel j w) =
      μ (seqCob R c w) (d (seqSeg q fun i => w (p + 1 + i))) +
        (-1 : R) ^ p • μ (c (seqSeg p w)) (seqCob R d fun i => w (p + i)) := by
  have hfront : ∀ j < p + 1, seqProd μ c d (seqDel j w) =
      μ (c (seqSeg p (seqDel j w))) (d (seqSeg q fun i => w (p + 1 + i))) := by
    intro j hj
    have e : (seqSeg q fun i => seqDel j w (p + i)) = seqSeg q fun i => w (p + 1 + i) :=
      seqSeg_congr fun i _ => by
        simp only [seqDel, show ¬ p + i < j by omega, ↓reduceIte]
        congr 1
        omega
    rw [seqProd, e]
  have hback : ∀ i < q + 1, seqProd μ c d (seqDel (p + 1 + i) w) =
      μ (c (seqSeg p w)) (d (seqSeg q (seqDel (i + 1) fun k => w (p + k)))) := by
    intro i hi
    have e₁ : seqSeg p (seqDel (p + 1 + i) w) = seqSeg p w :=
      seqSeg_congr fun k hk => by simp only [seqDel, show k < p + 1 + i by omega, ↓reduceIte]
    have e₂ : (seqSeg q fun k => seqDel (p + 1 + i) w (p + k)) =
        seqSeg q (seqDel (i + 1) fun k => w (p + k)) :=
      seqSeg_congr fun k _ => by
        simp only [seqDel]
        split_ifs <;> first | rfl | omega
    rw [seqProd, e₁, e₂]
  have e₁ : seqSeg p (seqDel (p + 1) w) = seqSeg p w :=
    seqSeg_congr fun i hi => by simp only [seqDel, show i < p + 1 by omega, ↓reduceIte]
  have e₂ : (seqSeg q (seqDel 0 fun k => w (p + k))) = seqSeg q fun i => w (p + 1 + i) :=
    seqSeg_congr fun i _ => by
      simp only [seqDel, Nat.not_lt_zero, ↓reduceIte]
      congr 1
      omega
  rw [show p + q + 2 = (p + 1) + (q + 1) by omega, Finset.sum_range_add]
  have S₁ : ∑ j ∈ range (p + 1), (-1 : R) ^ j • seqProd μ c d (seqDel j w) =
      ∑ j ∈ range (p + 1), (-1 : R) ^ j •
        μ (c (seqSeg p (seqDel j w))) (d (seqSeg q fun i => w (p + 1 + i))) :=
    Finset.sum_congr rfl fun j hj => by rw [hfront j (mem_range.mp hj)]
  have S₂ : ∑ i ∈ range (q + 1), (-1 : R) ^ (p + 1 + i) • seqProd μ c d (seqDel (p + 1 + i) w) =
      ∑ i ∈ range (q + 1), ((-1 : R) ^ p * (-1) ^ (i + 1)) •
        μ (c (seqSeg p w)) (d (seqSeg q (seqDel (i + 1) fun k => w (p + k)))) :=
    Finset.sum_congr rfl fun i hi => by
      rw [hback i (mem_range.mp hi), ← pow_add]
      congr 2
      omega
  have T₁ : μ (seqCob R c w) (d (seqSeg q fun i => w (p + 1 + i))) =
      ∑ j ∈ range (p + 1), (-1 : R) ^ j •
        μ (c (seqSeg p (seqDel j w))) (d (seqSeg q fun i => w (p + 1 + i))) +
      (-1 : R) ^ (p + 1) • μ (c (seqSeg p w)) (d (seqSeg q fun i => w (p + 1 + i))) := by
    rw [seqCob, map_sum, LinearMap.sum_apply, Finset.sum_range_succ, e₁]
    simp only [map_smul, LinearMap.smul_apply]
  have T₂ : μ (c (seqSeg p w)) (seqCob R d fun i => w (p + i)) =
      μ (c (seqSeg p w)) (d (seqSeg q fun i => w (p + 1 + i))) +
      ∑ i ∈ range (q + 1), (-1 : R) ^ (i + 1) •
        μ (c (seqSeg p w)) (d (seqSeg q (seqDel (i + 1) fun k => w (p + k)))) := by
    rw [seqCob, map_sum, Finset.sum_range_succ', e₂, pow_zero, one_smul, add_comm]
    simp only [map_smul]
  rw [S₁, S₂, T₁, T₂, smul_add, Finset.smul_sum]
  simp only [smul_smul]
  rw [pow_succ, mul_neg_one, neg_smul]
  abel

end Formal

section Pairing

variable {G : Type} [Group G] {R : Type v} [CommRing R] {M₁ M₂ M₃ : ModuleCat.{max u v} R}

/-- **Pairings of representations**: bilinear maps `μ : M₁ × M₂ → M₃` with
`μ(ρ₁(g) a, ρ₂(g) b) = ρ₃(g) μ(a, b)`. -/
structure CoeffPairing (ρ₁ : Representation R G M₁) (ρ₂ : Representation R G M₂)
    (ρ₃ : Representation R G M₃) where
  /-- The bilinear map. -/
  toLinearMap : M₁ →ₗ[R] M₂ →ₗ[R] M₃
  /-- Invariance. -/
  map_smul' : ∀ g a b, toLinearMap (ρ₁ g a) (ρ₂ g b) = ρ₃ g (toLinearMap a b)

/-- **The condition on the subcomplexes for relative products**: every tuple of `L₃` spans a face
of `L₁` or of `L₂`. -/
def CupSpans {W : Type u} (L₁ L₂ L₃ : PreAbstractSimplicialComplex W) : Prop :=
  ∀ {n : ℕ} {w : Fin (n + 1) → W}, Spans L₃ w → Spans L₁ w ∨ Spans L₂ w

end Pairing

section Cup

variable {W : Type u} {G : Type} [Group G] [MulAction G W] {R : Type v} [CommRing R]
  {M₁ M₂ M₃ : ModuleCat.{max u v} R} {ρ₁ : Representation R G M₁} {ρ₂ : Representation R G M₂}
  {ρ₃ : Representation R G M₃} {K L₁ L₂ L₃ : PreAbstractSimplicialComplex W}

/-- The first `p + 1` positions. -/
def frontPos {p q n : ℕ} (h : p + q = n) (i : Fin (p + 1)) : Fin (n + 1) :=
  ⟨i, by omega⟩

/-- The last `q + 1` positions. -/
def backPos {p q n : ℕ} (h : p + q = n) (i : Fin (q + 1)) : Fin (n + 1) :=
  ⟨p + i, by omega⟩

/-- **The cup product of equivariant tuple cochains**:
`(c ∪ d)(w₀, …, w_{p+q}) = μ(c(w₀, …, w_p), d(w_p, …, w_{p+q}))`. -/
def cupCochain (μ : CoeffPairing ρ₁ ρ₂ ρ₃) (hL : CupSpans L₁ L₂ L₃) {p q n : ℕ} (h : p + q = n) :
    cochains K L₁ ρ₁ p →ₗ[R] cochains K L₂ ρ₂ q →ₗ[R] cochains K L₃ ρ₃ n :=
  LinearMap.mk₂ R (fun c d => ⟨fun w => μ.toLinearMap (c.1 (w.comp (frontPos h)))
      (d.1 (w.comp (backPos h))), fun g x y hxy => by
        have e₁ := cochains_smul c g (x := x.comp (frontPos h)) (y := y.comp (frontPos h))
          (congrArg (· ∘ frontPos h) hxy)
        have e₂ := cochains_smul d g (x := x.comp (backPos h)) (y := y.comp (backPos h))
          (congrArg (· ∘ backPos h) hxy)
        beta_reduce
        rw [e₁, e₂, μ.map_smul'], fun x hx => by
        beta_reduce
        rcases hL hx with hx | hx
        · rw [cochains_eq_zero c (x := x.comp (frontPos h)) (hx.comp _), LinearMap.map_zero₂]
        · rw [cochains_eq_zero d (x := x.comp (backPos h)) (hx.comp _), map_zero]⟩)
    (fun _ _ _ => Subtype.ext (funext fun _ => LinearMap.map_add₂ _ _ _ _))
    (fun _ _ _ => Subtype.ext (funext fun _ => LinearMap.map_smul₂ _ _ _ _))
    (fun _ _ _ => Subtype.ext (funext fun _ => map_add _ _ _))
    fun _ _ _ => Subtype.ext (funext fun _ => map_smul _ _ _)

variable (μ : CoeffPairing ρ₁ ρ₂ ρ₃) (hL : CupSpans L₁ L₂ L₃)

theorem cupCochain_apply {p q n : ℕ} (h : p + q = n) (c : cochains K L₁ ρ₁ p)
    (d : cochains K L₂ ρ₂ q) (w : Tuple K n) :
    (cupCochain μ hL h c d).1 w =
      μ.toLinearMap (c.1 (w.comp (frontPos h))) (d.1 (w.comp (backPos h))) :=
  rfl

/-- The product in terms of the values on all tuples. -/
theorem cupCochain_eq_seqProd {p q : ℕ} (c : cochains K L₁ ρ₁ p) (d : cochains K L₂ ρ₂ q)
    (w : Tuple K (p + q)) {w' : ℕ → W} (hw : ∀ i ≤ p + q, seqExt w.1 i = w' i) :
    (cupCochain μ hL rfl c d).1 w = seqProd μ.toLinearMap (value c) (value d) w' := by
  have e₁ : seqSeg p w' = w.1 ∘ frontPos rfl := funext fun i => by
    rw [seqSeg, ← hw i (by omega), seqExt_apply_of_le _ (by omega)]
    rfl
  have e₂ : (seqSeg q fun i => w' (p + i)) = w.1 ∘ backPos rfl := funext fun i => by
    rw [seqSeg, ← hw (p + i) (by omega), seqExt_apply_of_le _ (by omega)]
    rfl
  rw [seqProd, e₁, e₂, value_of_spans c (w.2.comp _), value_of_spans d (w.2.comp _)]
  rfl

/-- The coboundary in terms of the values on all tuples. -/
theorem coboundary_eq_seqCob {L : PreAbstractSimplicialComplex W} {M : ModuleCat.{max u v} R}
    {ρ : Representation R G M} {p : ℕ} (c : cochains K L ρ p) (w : Tuple K (p + 1)) {w' : ℕ → W}
    (hw : seqSeg (p + 1) w' = w.1) : (coboundary K L ρ p c).1 w = seqCob R (value c) w' := by
  rw [coboundary_apply, seqCob, ← Fin.sum_univ_eq_sum_range
    (fun j => (-1 : R) ^ j • value c (seqSeg p (seqDel j w')))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← seqSeg_comp_succAbove, hw, value_of_spans c (w.2.comp _)]
  rfl

/-- **The Leibniz rule**: `δ(c ∪ d) = δc ∪ d + (−1)ᵖ c ∪ δd`. -/
theorem coboundary_cupCochain {p q n : ℕ} (h : p + q = n) (c : cochains K L₁ ρ₁ p)
    (d : cochains K L₂ ρ₂ q) :
    coboundary K L₃ ρ₃ n (cupCochain μ hL h c d) =
      cupCochain μ hL (by omega) (coboundary K L₁ ρ₁ p c) d +
        (-1 : R) ^ p • cupCochain μ hL (by omega) c (coboundary K L₂ ρ₂ q d) := by
  subst h
  refine Subtype.ext (funext fun w => ?_)
  have key := seqProd_leibniz μ.toLinearMap (value c) (value d) (seqExt w.1)
  rw [← Fin.sum_univ_eq_sum_range
    (fun j => (-1 : R) ^ j • seqProd μ.toLinearMap (value c) (value d) (seqDel j (seqExt w.1)))]
    at key
  have hl : (coboundary K L₃ ρ₃ (p + q) (cupCochain μ hL rfl c d)).1 w =
      ∑ j : Fin (p + q + 2), (-1 : R) ^ (j : ℕ) •
        seqProd μ.toLinearMap (value c) (value d) (seqDel j (seqExt w.1)) := by
    rw [coboundary_apply]
    exact Finset.sum_congr rfl fun j _ => congrArg _ (cupCochain_eq_seqProd μ hL c d _
      fun i hi => seqExt_comp_succAbove w.1 j hi)
  rw [hl, key, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply,
    cupCochain_apply, cupCochain_apply]
  have h₁ : (p + 1) + q = p + q + 1 := by omega
  have h₂ : p + (q + 1) = p + q + 1 := by omega
  have e₁ : seqSeg (p + 1) (seqExt w.1) = (w.comp (frontPos h₁)).1 := funext fun i => by
    rw [seqSeg, seqExt_apply_of_le _ (by omega)]
    rfl
  have e₂ : (seqSeg q fun i => seqExt w.1 (p + 1 + i)) = (w.comp (backPos h₁)).1 :=
    funext fun i => by
      rw [seqSeg, seqExt_apply_of_le _ (by omega)]
      rfl
  have e₃ : seqSeg p (seqExt w.1) = (w.comp (frontPos h₂)).1 := funext fun i => by
    rw [seqSeg, seqExt_apply_of_le _ (by omega)]
    rfl
  have e₄ : (seqSeg (q + 1) fun i => seqExt w.1 (p + i)) = (w.comp (backPos h₂)).1 :=
    funext fun i => by
      rw [seqSeg, seqExt_apply_of_le _ (by omega)]
      rfl
  rw [coboundary_eq_seqCob c _ e₁, coboundary_eq_seqCob d _ e₄, e₂, e₃,
    value_of_spans c (w.comp (frontPos h₂)).2, value_of_spans d (w.comp (backPos h₁)).2]

/-- **The product of cocycles.** -/
def cupCocycle {p q n : ℕ} (h : p + q = n) :
    cocycles K L₁ ρ₁ p →ₗ[R] cocycles K L₂ ρ₂ q →ₗ[R] cocycles K L₃ ρ₃ n :=
  LinearMap.mk₂ R (fun c d => ⟨cupCochain μ hL h c.1 d.1, mem_cocycles.2 (by
      rw [coboundary_cupCochain, mem_cocycles.1 c.2, mem_cocycles.1 d.2, map_zero,
        LinearMap.zero_apply, map_zero, smul_zero, add_zero])⟩)
    (fun c c' d => Subtype.ext (LinearMap.map_add₂ (cupCochain μ hL h) c.1 c'.1 d.1))
    (fun r c d => Subtype.ext (LinearMap.map_smul₂ (cupCochain μ hL h) r c.1 d.1))
    (fun c d d' => Subtype.ext (map_add (cupCochain μ hL h c.1) d.1 d'.1))
    fun r c d => Subtype.ext (map_smul (cupCochain μ hL h c.1) r d.1)

theorem coe_cupCocycle {p q n : ℕ} (h : p + q = n) (c : cocycles K L₁ ρ₁ p)
    (d : cocycles K L₂ ρ₂ q) : (cupCocycle μ hL h c d).1 = cupCochain μ hL h c.1 d.1 :=
  rfl

theorem cocycleClass_cupCocycle_left {p q n : ℕ} (h : p + q = n) (c : cocycles K L₁ ρ₁ p)
    (d : cocycles K L₂ ρ₂ q) (hc : cocycleClass K L₁ ρ₁ p c = 0) :
    cocycleClass K L₃ ρ₃ n (cupCocycle μ hL h c d) = 0 := by
  cases p with
  | zero =>
    obtain rfl := cocycleClass_zero_injective (hc.trans (map_zero _).symm)
    rw [map_zero, LinearMap.zero_apply, map_zero]
  | succ p =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨p + q, by omega⟩
    obtain ⟨b, hb⟩ := (cocycleClass_succ_eq_zero_iff c).1 hc
    refine (cocycleClass_succ_eq_zero_iff _).2 ⟨cupCochain μ hL (by omega) b d.1, ?_⟩
    rw [coboundary_cupCochain, mem_cocycles.1 d.2, map_zero, smul_zero, add_zero, hb]
    rfl

theorem cocycleClass_cupCocycle_right {p q n : ℕ} (h : p + q = n) (c : cocycles K L₁ ρ₁ p)
    (d : cocycles K L₂ ρ₂ q) (hd : cocycleClass K L₂ ρ₂ q d = 0) :
    cocycleClass K L₃ ρ₃ n (cupCocycle μ hL h c d) = 0 := by
  cases q with
  | zero =>
    obtain rfl := cocycleClass_zero_injective (hd.trans (map_zero _).symm)
    rw [map_zero, map_zero]
  | succ q =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨p + q, by omega⟩
    obtain ⟨b, hb⟩ := (cocycleClass_succ_eq_zero_iff d).1 hd
    refine (cocycleClass_succ_eq_zero_iff _).2
      ⟨(-1 : R) ^ p • cupCochain μ hL (by omega) c.1 b, ?_⟩
    rw [map_smul, coboundary_cupCochain, mem_cocycles.1 c.2, map_zero, LinearMap.zero_apply,
      zero_add, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul, hb]
    rfl

/-- The class of the product of two cocycles. -/
def cupClass {p q n : ℕ} (h : p + q = n) :
    cocycles K L₁ ρ₁ p →ₗ[R] cocycles K L₂ ρ₂ q →ₗ[R] tupleCohomology K L₃ ρ₃ n :=
  LinearMap.mk₂ R (fun c d => cocycleClass K L₃ ρ₃ n (cupCocycle μ hL h c d))
    (fun c c' d => by rw [map_add, LinearMap.add_apply, map_add])
    (fun r c d => by rw [map_smul, LinearMap.smul_apply, map_smul])
    (fun c d d' => by rw [map_add, map_add]) fun r c d => by rw [map_smul, map_smul]

theorem cupClass_apply {p q n : ℕ} (h : p + q = n) (c : cocycles K L₁ ρ₁ p)
    (d : cocycles K L₂ ρ₂ q) :
    cupClass μ hL h c d = cocycleClass K L₃ ρ₃ n (cupCocycle μ hL h c d) :=
  rfl

theorem cupClass_eq_zero_left {p q n : ℕ} (h : p + q = n) (c : cocycles K L₁ ρ₁ p)
    (d : cocycles K L₂ ρ₂ q) (hc : cocycleClass K L₁ ρ₁ p c = 0) : cupClass μ hL h c d = 0 := by
  rw [cupClass_apply, cocycleClass_cupCocycle_left μ hL h c d hc]

theorem cupClass_eq_zero_right {p q n : ℕ} (h : p + q = n) (c : cocycles K L₁ ρ₁ p)
    (d : cocycles K L₂ ρ₂ q) (hd : cocycleClass K L₂ ρ₂ q d = 0) : cupClass μ hL h c d = 0 := by
  rw [cupClass_apply, cocycleClass_cupCocycle_right μ hL h c d hd]

/-- **The cup product in equivariant tuple cohomology**
`Hᵖ(K, L₁; ρ₁) × H^q(K, L₂; ρ₂) → Hⁿ(K, L₃; ρ₃)`, `p + q = n`, for `L₃` contained tuplewise in
the union of `L₁` and `L₂`. -/
def tupleCohomologyCup {p q n : ℕ} (h : p + q = n) :
    tupleCohomology K L₁ ρ₁ p →ₗ[R] tupleCohomology K L₂ ρ₂ q →ₗ[R] tupleCohomology K L₃ ρ₃ n :=
  liftPairing (R := R) (Z₁ := cocycles K L₁ ρ₁ p) (Z₂ := cocycles K L₂ ρ₂ q)
    (H₁ := tupleCohomology K L₁ ρ₁ p) (H₂ := tupleCohomology K L₂ ρ₂ q)
    (N := tupleCohomology K L₃ ρ₃ n) (cocycleClass_surjective (K := K) (L := L₁) (ρ := ρ₁) (n := p))
    (cocycleClass_surjective (K := K) (L := L₂) (ρ := ρ₂) (n := q)) (cupClass μ hL h)
    (cupClass_eq_zero_left μ hL h) (cupClass_eq_zero_right μ hL h)

/-- **The product of the classes of cocycles** is the class of the product. -/
theorem tupleCohomologyCup_cocycleClass {p q n : ℕ} (h : p + q = n) (c : cocycles K L₁ ρ₁ p)
    (d : cocycles K L₂ ρ₂ q) :
    tupleCohomologyCup μ hL h (cocycleClass K L₁ ρ₁ p c) (cocycleClass K L₂ ρ₂ q d) =
      cocycleClass K L₃ ρ₃ n (cupCocycle μ hL h c d) :=
  liftPairing_apply (R := R) (Z₁ := cocycles K L₁ ρ₁ p) (Z₂ := cocycles K L₂ ρ₂ q)
    (H₁ := tupleCohomology K L₁ ρ₁ p) (H₂ := tupleCohomology K L₂ ρ₂ q)
    (N := tupleCohomology K L₃ ρ₃ n) (cocycleClass_surjective (K := K) (L := L₁) (ρ := ρ₁) (n := p))
    (cocycleClass_surjective (K := K) (L := L₂) (ρ := ρ₂) (n := q)) (cupClass μ hL h)
    (cupClass_eq_zero_left μ hL h) (cupClass_eq_zero_right μ hL h) c d

end Cup

section Naturality

variable {W W' : Type u} {G G' : Type} [Group G] [Group G'] [MulAction G W] [MulAction G' W']
  {R : Type v} [CommRing R] {M₁ M₂ M₃ M₁' M₂' M₃' : ModuleCat.{max u v} R}
  {ρ₁ : Representation R G M₁} {ρ₂ : Representation R G M₂} {ρ₃ : Representation R G M₃}
  {ρ₁' : Representation R G' M₁'} {ρ₂' : Representation R G' M₂'}
  {ρ₃' : Representation R G' M₃'} {K L₁ L₂ L₃ : PreAbstractSimplicialComplex W}
  {K' L₁' L₂' L₃' : PreAbstractSimplicialComplex W'}

/-- **Naturality of the product** in equivariant maps of vertices and maps of pairings of
coefficients. -/
theorem tupleCohomologyCup_naturality (μ : CoeffPairing ρ₁ ρ₂ ρ₃) (hL : CupSpans L₁ L₂ L₃)
    (μ' : CoeffPairing ρ₁' ρ₂' ρ₃') (hL' : CupSpans L₁' L₂' L₃') (α : G →* G') (f : W → W')
    (hf : ∀ g w, f (g • w) = α g • f w) (hK : Carries f K K') (h₁ : Carries f L₁ L₁')
    (h₂ : Carries f L₂ L₂') (h₃ : Carries f L₃ L₃') (φ₁ : M₁' →ₗ[R] M₁)
    (hφ₁ : ∀ g m, φ₁ (ρ₁' (α g) m) = ρ₁ g (φ₁ m)) (φ₂ : M₂' →ₗ[R] M₂)
    (hφ₂ : ∀ g m, φ₂ (ρ₂' (α g) m) = ρ₂ g (φ₂ m)) (φ₃ : M₃' →ₗ[R] M₃)
    (hφ₃ : ∀ g m, φ₃ (ρ₃' (α g) m) = ρ₃ g (φ₃ m))
    (hμ : ∀ a b, φ₃ (μ'.toLinearMap a b) = μ.toLinearMap (φ₁ a) (φ₂ b)) {p q n : ℕ}
    (h : p + q = n) (x : tupleCohomology K' L₁' ρ₁' p) (y : tupleCohomology K' L₂' ρ₂' q) :
    (tupleCohomologyMap α f hf hK h₃ φ₃ hφ₃ n).hom (tupleCohomologyCup μ' hL' h x y) =
      tupleCohomologyCup μ hL h ((tupleCohomologyMap α f hf hK h₁ φ₁ hφ₁ p).hom x)
        ((tupleCohomologyMap α f hf hK h₂ φ₂ hφ₂ q).hom y) := by
  obtain ⟨c, rfl⟩ := exists_cocycleClass x
  obtain ⟨d, rfl⟩ := exists_cocycleClass y
  rw [tupleCohomologyCup_cocycleClass, tupleCohomologyMap_cocycleClass,
    tupleCohomologyMap_cocycleClass, tupleCohomologyMap_cocycleClass,
    tupleCohomologyCup_cocycleClass]
  exact congrArg _ (Subtype.ext (Subtype.ext (funext fun w => hμ _ _)))

end Naturality

section Associativity

variable {W : Type u} {G : Type} [Group G] [MulAction G W] {R : Type v} [CommRing R]
  {M₁ M₂ M₃ M₁₂ M₂₃ M₁₂₃ : ModuleCat.{max u v} R} {ρ₁ : Representation R G M₁}
  {ρ₂ : Representation R G M₂} {ρ₃ : Representation R G M₃} {ρ₁₂ : Representation R G M₁₂}
  {ρ₂₃ : Representation R G M₂₃} {ρ₁₂₃ : Representation R G M₁₂₃}
  {K L₁ L₂ L₃ L₁₂ L₂₃ L₁₂₃ : PreAbstractSimplicialComplex W}

/-- **Associativity of the product**, for pairings with
`μ(μ₁₂(a, b), c) = μ'(a, μ₂₃(b, c))`. -/
theorem tupleCohomologyCup_assoc (μ₁₂ : CoeffPairing ρ₁ ρ₂ ρ₁₂) (μ : CoeffPairing ρ₁₂ ρ₃ ρ₁₂₃)
    (μ₂₃ : CoeffPairing ρ₂ ρ₃ ρ₂₃) (μ' : CoeffPairing ρ₁ ρ₂₃ ρ₁₂₃)
    (hμ : ∀ a b c, μ.toLinearMap (μ₁₂.toLinearMap a b) c =
      μ'.toLinearMap a (μ₂₃.toLinearMap b c))
    (h₁₂ : CupSpans L₁ L₂ L₁₂) (h₁₂₃ : CupSpans L₁₂ L₃ L₁₂₃) (h₂₃ : CupSpans L₂ L₃ L₂₃)
    (h₁₂₃' : CupSpans L₁ L₂₃ L₁₂₃) {p q r m s n : ℕ} (hm : p + q = m) (hn : m + r = n)
    (hs : q + r = s) (hn' : p + s = n) (x : tupleCohomology K L₁ ρ₁ p)
    (y : tupleCohomology K L₂ ρ₂ q) (z : tupleCohomology K L₃ ρ₃ r) :
    tupleCohomologyCup μ h₁₂₃ hn (tupleCohomologyCup μ₁₂ h₁₂ hm x y) z =
      tupleCohomologyCup μ' h₁₂₃' hn' x (tupleCohomologyCup μ₂₃ h₂₃ hs y z) := by
  obtain ⟨c, rfl⟩ := exists_cocycleClass x
  obtain ⟨d, rfl⟩ := exists_cocycleClass y
  obtain ⟨e, rfl⟩ := exists_cocycleClass z
  rw [tupleCohomologyCup_cocycleClass, tupleCohomologyCup_cocycleClass,
    tupleCohomologyCup_cocycleClass, tupleCohomologyCup_cocycleClass]
  refine congrArg _ (Subtype.ext (Subtype.ext (funext fun w => ?_)))
  refine (hμ _ _ _).trans ?_
  subst hm hs hn'
  have e₃ : w.comp (backPos hn) = (w.comp (backPos rfl)).comp (backPos rfl) :=
    Subtype.ext (funext fun i => congrArg w.1 (Fin.ext (Nat.add_assoc p q i)))
  exact congrArg (fun t => μ'.toLinearMap (c.1.1 (w.comp (frontPos rfl))) (μ₂₃.toLinearMap
    (d.1.1 ((w.comp (backPos rfl)).comp (frontPos rfl))) (e.1.1 t))) e₃

end Associativity

section Unit

variable {W : Type u} {G : Type} [Group G] [MulAction G W] {R : Type v} [CommRing R]
  {M M₁ : ModuleCat.{max u v} R} {ρ : Representation R G M} {ρ₁ : Representation R G M₁}
  {K L N : PreAbstractSimplicialComplex W}

/-- **The constant cocycle** of an invariant element of the coefficients, relative to a complex
without tuples. -/
def constCocycle (hN : ∀ {n : ℕ} {w : Fin (n + 1) → W}, ¬ Spans N w) (m : M)
    (hm : ∀ g, ρ g m = m) : cocycles K N ρ 0 :=
  ⟨⟨fun _ => m, fun g _ _ _ => (hm g).symm, fun _ hx => (hN hx).elim⟩, mem_cocycles.2 <|
    Subtype.ext <| funext fun w => by
      rw [coboundary_apply, Fin.sum_univ_two]
      simp⟩

/-- **The unit acts as the identity** from the left. -/
theorem one_tupleCohomologyCup (μ : CoeffPairing ρ₁ ρ ρ)
    (hN : ∀ {n : ℕ} {w : Fin (n + 1) → W}, ¬ Spans N w)
    (m : M₁) (hm : ∀ g, ρ₁ g m = m) (hμ : ∀ a, μ.toLinearMap m a = a) (hL : CupSpans N L L)
    {q : ℕ} (x : tupleCohomology K L ρ q) :
    tupleCohomologyCup μ hL (zero_add q) (cocycleClass K N ρ₁ 0 (constCocycle hN m hm)) x = x := by
  obtain ⟨c, rfl⟩ := exists_cocycleClass x
  rw [tupleCohomologyCup_cocycleClass]
  refine congrArg _ (Subtype.ext (Subtype.ext (funext fun w => ?_)))
  refine (hμ _).trans (congrArg c.1.1 ?_)
  exact Subtype.ext (funext fun i => congrArg w.1 (Fin.ext (Nat.zero_add i)))

/-- **The unit acts as the identity** from the right. -/
theorem tupleCohomologyCup_one (μ : CoeffPairing ρ ρ₁ ρ)
    (hN : ∀ {n : ℕ} {w : Fin (n + 1) → W}, ¬ Spans N w)
    (m : M₁) (hm : ∀ g, ρ₁ g m = m) (hμ : ∀ a, μ.toLinearMap a m = a) (hL : CupSpans L N L)
    {p : ℕ} (x : tupleCohomology K L ρ p) :
    tupleCohomologyCup μ hL (add_zero p) x (cocycleClass K N ρ₁ 0 (constCocycle hN m hm)) = x := by
  obtain ⟨c, rfl⟩ := exists_cocycleClass x
  rw [tupleCohomologyCup_cocycleClass]
  exact congrArg _ (Subtype.ext (Subtype.ext (funext fun w => hμ _)))

end Unit

end TopComb.CechBorel
