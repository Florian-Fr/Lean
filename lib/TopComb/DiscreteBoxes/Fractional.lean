module

public import TopComb.DiscreteBoxes.Directional
public import TopComb.AbstractConvexity.PQ
public import TopComb.MixedHelly.Fractional

/-!
# Fractional and piercing theorems for discrete traces

The strict cuts in a fixed set of directions have dual VC dimension at most the
ambient dimension. The Radon bound for traces and the fractional Helly theorem for
separating families give Theorems 1.3 and 5.5 of arXiv:2404.14308. The selection
lemma for convexity spaces supplies the other ingredient of the piercing theorem.
-/

@[expose] public section

open Finset TopComb.AbstractConvexity TopComb.Piercing

namespace TopComb.DiscreteBoxes

variable {D X : Type*} {d k p q : ℕ}

/-- The dual VC bound used in Section 4 of arXiv:2404.14308. Every strict directional
cut on a point set is the trace of a strict halfspace in the ambient space. -/
theorem dualVCDimLE_directionalCuts (L : D → (Fin d → ℝ) →ₗ[ℝ] ℝ)
    (f : X → Fin d → ℝ) : DualVCDimLE (directionalCuts (fun i => ⇑(L i) ∘ f)) d := by
  have hd : DualVCDimLE (MixedHelly.cuts f) d := by
    simpa using MixedHelly.dual_dimension f
  refine hd.anti ?_
  rintro _ ⟨i, b, rfl⟩
  refine ⟨-L i, -b, ?_⟩
  ext
  simp

variable (D) [Fintype D] [Nonempty D]

/-- Fractional Helly for traces of convex sets defined by a fixed number of directions.
The fraction in the conclusion is uniform over the directions and the point set. -/
theorem exists_hasFractionalHelly_directional (d : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ β : ℝ, 0 < β ∧ ∀ (L : D → (Fin d → ℝ) →ₗ[ℝ] ℝ) (S : Set (Fin d → ℝ)),
      HasFractionalHelly
        (directionalConvexity (fun i => ⇑(L i) ∘ (Subtype.val : S → _))).sets
        (d + 1) α β := by
  obtain ⟨β, hβ, h⟩ := exists_hasFractionalHelly_of_isSeparatingFamily
    (Fintype.card D + 1) d hα
  exact ⟨β, hβ, fun L S => h (radonNumber_directional_le _) (separates_directional _)
    (dualVCDimLE_directionalCuts L (Subtype.val : S → _))⟩

private theorem fractional_of_directional (d : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ β : ℝ, 0 < β ∧ ∀ (L : D → (Fin d → ℝ) →ₗ[ℝ] ℝ)
      {V : Type*} [Fintype V] (B : V → Set (Fin d → ℝ)) (S : Set (Fin d → ℝ)),
      (∀ v, IsDirectional (fun i => ⇑(L i)) (B v)) → d + 1 ≤ Fintype.card V →
      α * (Fintype.card V).choose (d + 1) ≤
        {s : Finset V | #s = d + 1 ∧ ∃ x ∈ S, ∀ v ∈ s, x ∈ B v}.ncard →
      ∃ x ∈ S, β * Fintype.card V ≤ {v | x ∈ B v}.ncard := by
  obtain ⟨β, hβ, h⟩ := exists_hasFractionalHelly_directional D d hα
  refine ⟨β, hβ, fun L {_} _ B S hB hn hf => ?_⟩
  obtain ⟨x, hx⟩ := (h L S).exists_mul_card_le_ncard
    (U := fun v => (Subtype.val : S → _) ⁻¹' B v)
    (fun v => (hB v).preimage _) hn (hf.trans (Nat.cast_le.2 (Set.ncard_le_ncard (by
      rintro s ⟨hs, x, hxs, hx⟩
      exact ⟨hs, ⟨x, hxs⟩, Set.mem_iInter₂.2 hx⟩))))
  exact ⟨x, x.2, hx⟩

/-- **Fractional Halman theorem for `d + 1` boxes**, Theorem 1.3 of arXiv:2404.14308.
The point set may be arbitrary. -/
theorem fractionalHalman (hd : 0 < d) {α : ℝ} (hα : 0 < α) :
    ∃ β : ℝ, 0 < β ∧ ∀ {V : Type*} [Fintype V] (B : V → Set (Fin d → ℝ))
      (S : Set (Fin d → ℝ)), (∀ v, IsIntervalProduct (B v)) → d + 1 ≤ Fintype.card V →
      α * (Fintype.card V).choose (d + 1) ≤
        {s : Finset V | #s = d + 1 ∧ ∃ x ∈ S, ∀ v ∈ s, x ∈ B v}.ncard →
      ∃ x ∈ S, β * Fintype.card V ≤ {v | x ∈ B v}.ncard := by
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨β, hβ, h⟩ := fractional_of_directional (Bool × Fin d) d hα
  exact ⟨β, hβ, fun {_} _ B S hB => h boxDirections B S
    fun v => isDirectional_of_isIntervalProduct (hB v)⟩

/-- **Fractional Helly for H-convex sets**, Theorem 5.5 of arXiv:2404.14308. Only
`d + 1` sets occur in each test, independently of the number `k` of normals. -/
theorem fractionalHalman_hConvex (d : ℕ) (hk : 0 < k) {α : ℝ} (hα : 0 < α) :
    ∃ β : ℝ, 0 < β ∧ ∀ (H : Fin k → Fin d → ℝ)
      {V : Type*} [Fintype V] (B : V → Set (Fin d → ℝ)) (S : Set (Fin d → ℝ)),
      (∀ v, IsHConvex H (B v)) → d + 1 ≤ Fintype.card V →
      α * (Fintype.card V).choose (d + 1) ≤
        {s : Finset V | #s = d + 1 ∧ ∃ x ∈ S, ∀ v ∈ s, x ∈ B v}.ncard →
      ∃ x ∈ S, β * Fintype.card V ≤ {v | x ∈ B v}.ncard := by
  let : NeZero k := ⟨hk.ne'⟩
  obtain ⟨β, hβ, h⟩ := fractional_of_directional (Fin k) d hα
  exact ⟨β, hβ, fun H {_} _ B S hB => h (normalForms H) B S fun v => (hB v).isDirectional⟩

/-- **Few-color Halman theorem**, Theorem 4.4 of arXiv:2404.14308. For `d + 1`
families, if each transversal meets `S`, some `r` boxes of one color meet `S` together. -/
theorem weakColorfulHalman (hd : 0 < d) {r : ℕ} (hr : 1 ≤ r) :
    ∃ t, ∀ (B : Fin (d + 1) → Fin t → Set (Fin d → ℝ)) (S : Set (Fin d → ℝ)),
      (∀ i j, IsIntervalProduct (B i j)) →
      (∀ f : Fin (d + 1) → Fin t, ∃ x ∈ S, ∀ i, x ∈ B i (f i)) →
      ∃ i, ∃ A : Finset (Fin t), #A = r ∧ ∃ x ∈ S, ∀ j ∈ A, x ∈ B i j := by
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨t, ht⟩ := exists_hasWeakColorfulHelly_of_isSeparatingFamily
    (Fintype.card (Bool × Fin d) + 1 - 1) d hr
  refine ⟨t, fun B S hB h => ?_⟩
  let f := (Subtype.val : S → (Fin d → ℝ))
  let L := fun i => ⇑(boxDirections i) ∘ f
  have hc := ht (hellyBound_of_radonNumber_le (radonNumber_directional_le L))
    (separates_directional L) (dualVCDimLE_directionalCuts boxDirections f)
  obtain ⟨i, A, hA, x, hx⟩ := hc (fun i j => f ⁻¹' B i j)
    (fun i j => (isDirectional_of_isIntervalProduct (hB i j)).preimage f) (fun g => by
      obtain ⟨y, hy, hyB⟩ := h g
      exact ⟨⟨y, hy⟩, Set.mem_iInter.2 hyB⟩)
  exact ⟨i, A, hA, x, x.2, fun j hj => Set.mem_iInter₂.1 hx j hj⟩

/-- **Piercing by points of `S`**, Theorem 1.4 of arXiv:2404.14308. Assume that
each box meets `S`. The bound on the number of piercing points depends only on `d, p, q`. -/
theorem piercingHalman (hd : 0 < d) (hdq : d + 1 ≤ q) (hqp : q ≤ p) :
    ∃ c : ℕ, 0 < c ∧ ∀ {V : Type*} [Finite V] (B : V → Set (Fin d → ℝ))
      (S : Set (Fin d → ℝ)), (∀ v, IsIntervalProduct (B v)) →
      (∀ v, ∃ x ∈ S, x ∈ B v) →
      (∀ s : Finset V, #s = p → ∃ t ⊆ s, #t = q ∧ ∃ x ∈ S, ∀ v ∈ t, x ∈ B v) →
      ∃ N : Finset (Fin d → ℝ), #N ≤ c ∧ ↑N ⊆ S ∧ ∀ v, ∃ x ∈ N, x ∈ B v := by
  let : NeZero d := ⟨hd.ne'⟩
  have hP : (0 : ℝ) < (((d + 1 - 1) * (p - 1) + 1).choose (d + 1) : ℝ) := by
    apply Nat.cast_pos.2
    apply Nat.choose_pos
    have : d * 1 ≤ d * (p - 1) := Nat.mul_le_mul_left d (by omega)
    simpa using Nat.add_le_add_right this 1
  obtain ⟨β, hβ, hF⟩ := exists_hasFractionalHelly_directional (Bool × Fin d) d
    (one_div_pos.2 hP)
  obtain ⟨a, ha, b, hb, hsel⟩ := exists_hasSelection_of_radonNumber_le
    (Fintype.card (Bool × Fin d) + 1)
  refine ⟨⌊((a : ℝ) / β) ^ a / b⌋₊ + 1, Nat.succ_pos _, fun {_} _ B S hB hne h => ?_⟩
  let f := (Subtype.val : S → (Fin d → ℝ))
  let L := fun i => ⇑(boxDirections i) ∘ f
  have hpq : HasPQProperty p q (fun v => f ⁻¹' B v) := by
    intro s hs
    obtain ⟨t, hts, ht, x, hx, hxB⟩ := h s hs
    exact ⟨t, hts, ht, ⟨x, hx⟩, Set.mem_iInter₂.2 hxB⟩
  obtain ⟨N, hN, hNB⟩ := (hF boxDirections S).exists_piercing_of_hasPQProperty hβ
    (hsel (radonNumber_directional_le L)) ha hb (Nat.succ_pos d) hdq hqp
    (fun v => (isDirectional_of_isIntervalProduct (hB v)).preimage f)
    (fun v => by obtain ⟨x, hx, hxB⟩ := hne v; exact ⟨⟨x, hx⟩, hxB⟩) hpq
  refine ⟨N.map (Function.Embedding.subtype _), ?_, ?_, fun v => ?_⟩
  · rw [card_map]
    exact (Nat.le_floor hN).trans (Nat.le_succ _)
  · intro x hx
    obtain ⟨y, _, rfl⟩ := mem_map.1 hx
    exact y.2
  obtain ⟨x, hx, hxB⟩ := hNB v
  exact ⟨x, mem_map_of_mem _ hx, hxB⟩

end TopComb.DiscreteBoxes
