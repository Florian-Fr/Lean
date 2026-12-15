module

public import TopComb.Prime.DeletedProductIndex

@[expose] public section

/-!
# The `p`-fold join of a space and the deleted join of `ℝ^d`

For a type `ι` of copies (finite in the applications), the `ι`-fold join `X^{*ι}` of a space
`X` (`PFoldJoin.Join ι X`) is the quotient of `X^ι × Δ^ι` (`Δ^ι` the weights `t ≥ 0` with
`∑ tᵢ = 1`) identifying `(x, t)` and `(x', t)` when `xᵢ = x'ᵢ` wherever `tᵢ ≠ 0`: its points are
the formal convex combinations
`t₁ x₁ ⊕ ⋯ ⊕ t_p x_p` of J. Matoušek, *Using the Borsuk–Ulam Theorem*, Section 4.2. A group acting
on `ι` acts on the join by permuting the copies, `g • (x, t) = (x ∘ g⁻¹, t ∘ g⁻¹)`. The deleted
join `X^{*ι}_Δ` (`PFoldJoin.DeletedJoin ι X`, Definition 6.3.1 of the book) is the join without
the points `(1/p) y ⊕ ⋯ ⊕ (1/p) y`; it is invariant.

For `ι = ℤ/p` acting on itself, `t₁ x₁ ⊕ ⋯ ⊕ t_p x_p ↦ (tᵢ, tᵢ xᵢ)ᵢ` is a `ℤ/p`-map
`(ℝ^d)^{*p}_Δ → (ℝ^{d+1})^p_Δ` (`PFoldJoin.toDeletedProduct`, the map `h` of the proof of
Proposition 6.3.2, with continuity on all of `ℝ^d`: the map is continuous on `X^ι × Δ^ι` and
constant on the classes), and the first inequality of Proposition 6.3.2 gives the second:
`ind_{ℤ/p} (ℝ^d)^{*p}_Δ ≤ (d + 1)(p - 1) - 1` (`PFoldJoin.gIndex_deletedJoin_le`).
-/

noncomputable section

open Finset

namespace TopComb.PFoldJoin

variable (ι X : Type*)

/-- The weights `t : ι → ℝ`, `t ≥ 0`, `∑ tᵢ = 1`, with the subspace topology. -/
abbrev Weights : Type _ := {t : ι → ℝ // (∀ i, 0 ≤ t i) ∧ ∑ᶠ i, t i = 1}

/-- `(x, t) ≈ (x', t')` when `t = t'` and `xᵢ = x'ᵢ` wherever `tᵢ ≠ 0`. -/
def setoid : Setoid ((ι → X) × Weights ι) where
  r a b := a.2 = b.2 ∧ ∀ i, a.2.1 i ≠ 0 → a.1 i = b.1 i
  iseqv := by
    refine ⟨fun a => ⟨rfl, fun _ _ => rfl⟩, fun {a b} h => ⟨h.1.symm, fun i hi => ?_⟩,
      fun {a b c} hab hbc => ⟨hab.1.trans hbc.1, fun i hi => (hab.2 i hi).trans (hbc.2 i ?_)⟩⟩
    · rw [← h.1] at hi
      exact (h.2 i hi).symm
    · rwa [← hab.1]

/-- The `ι`-fold join `X^{*ι}`: the points `t₁ x₁ ⊕ ⋯ ⊕ t_p x_p`. -/
def Join : Type _ := Quotient (setoid ι X)

instance [TopologicalSpace X] : TopologicalSpace (Join ι X) :=
  inferInstanceAs (TopologicalSpace (Quotient (setoid ι X)))

variable {ι X}

/-- The point `t₁ x₁ ⊕ ⋯ ⊕ t_p x_p` of the join. -/
def mk (x : ι → X) (t : Weights ι) : Join ι X := Quotient.mk _ (x, t)

theorem exists_mk (z : Join ι X) : ∃ x t, mk x t = z := by
  obtain ⟨⟨x, t⟩, rfl⟩ := Quotient.exists_rep z
  exact ⟨x, t, rfl⟩

/-! ### The action on the copies -/

section Action

variable {G : Type*} [Group G] [MulAction G ι]

/-- The weights `t ∘ g⁻¹`. -/
def permWeights (g : G) (t : Weights ι) : Weights ι :=
  ⟨fun i => t.1 (g⁻¹ • i), fun _ => t.2.1 _,
    (finsum_comp_equiv (MulAction.toPerm g⁻¹)).trans t.2.2⟩

/-- `g • (t₁ x₁ ⊕ ⋯) = t_{g⁻¹ 1} x_{g⁻¹ 1} ⊕ ⋯`: the copy `i` goes to `g i`. -/
instance : SMul G (Join ι X) where
  smul g := Quotient.map (fun a => (fun i => a.1 (g⁻¹ • i), permWeights g a.2)) fun _ _ h =>
    ⟨Subtype.ext (funext fun i => congrArg (fun t : Weights ι => t.1 (g⁻¹ • i)) h.1),
      fun _ hi => h.2 _ hi⟩

theorem smul_mk (g : G) (x : ι → X) (t : Weights ι) :
    g • mk x t = mk (fun i => x (g⁻¹ • i)) (permWeights g t) := rfl

instance : MulAction G (Join ι X) where
  one_smul z := by
    obtain ⟨x, t, rfl⟩ := exists_mk z
    rw [smul_mk]
    have h1 : (fun i => x ((1 : G)⁻¹ • i)) = x := funext fun i => by simp
    have h2 : permWeights (1 : G) t = t := Subtype.ext (funext fun i => by simp [permWeights])
    rw [h1, h2]
  mul_smul g h z := by
    obtain ⟨x, t, rfl⟩ := exists_mk z
    rw [smul_mk, smul_mk, smul_mk]
    have h1 : (fun i => x ((g * h)⁻¹ • i)) = fun i => (fun j => x (h⁻¹ • j)) (g⁻¹ • i) :=
      funext fun i => by simp [mul_inv_rev, mul_smul]
    have h2 : permWeights (g * h) t = permWeights g (permWeights h t) :=
      Subtype.ext (funext fun i => by simp [permWeights, mul_inv_rev, mul_smul])
    rw [h1, h2]

/-! ### The deleted join -/

variable (ι X) in
/-- The points `(1/p) y ⊕ ⋯ ⊕ (1/p) y`, with `p` the number of copies. -/
def diagonal : Set (Join ι X) :=
  {z | ∃ y : X, ∃ t : Weights ι, (∀ i, t.1 i = (Nat.card ι : ℝ)⁻¹) ∧ z = mk (fun _ => y) t}

theorem smul_mem_diagonal (g : G) {z : Join ι X} (hz : z ∈ diagonal ι X) :
    g • z ∈ diagonal ι X := by
  obtain ⟨y, t, ht, rfl⟩ := hz
  exact ⟨y, permWeights g t, fun i => ht _, rfl⟩

variable (ι X) in
/-- The deleted join `X^{*ι}_Δ = X^{*ι} ∖ {(1/p) y ⊕ ⋯ ⊕ (1/p) y}` (Definition 6.3.1 of
J. Matoušek, *Using the Borsuk–Ulam Theorem*, for `k = n`), with the subspace topology. -/
abbrev DeletedJoin : Type _ := {z : Join ι X // z ∉ diagonal ι X}

instance : MulAction G (DeletedJoin ι X) where
  smul g z := ⟨g • z.1, fun h => z.2 (by
    have := smul_mem_diagonal g⁻¹ h
    rwa [inv_smul_smul] at this)⟩
  one_smul z := Subtype.ext (one_smul G z.1)
  mul_smul g h z := Subtype.ext (mul_smul g h z.1)

theorem coe_smul (g : G) (z : DeletedJoin ι X) : ((g • z : DeletedJoin ι X) : Join ι X) = g • z.1 :=
  rfl

end Action

/-! ### The map to the deleted product -/

section DeletedProduct

open CyclicIndex

variable {p d : ℕ}

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- The entries `(tᵢ, tᵢ xᵢ)` of the map `h` of the proof of Proposition 6.3.2. -/
def entry (t : ℝ) (x : E d) : E (d + 1) := WithLp.toLp 2 (Fin.cons t (t • x.ofLp))

theorem continuous_entry : Continuous fun q : ℝ × E d => entry q.1 q.2 := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) => ℝ)).comp
    (f := fun q : ℝ × E d => (Fin.cons q.1 (q.1 • q.2.ofLp) : Fin (d + 1) → ℝ)) ?_
  refine continuous_pi fun k => Fin.cases ?_ (fun k => ?_) k
  · simpa using continuous_fst
  · simp only [Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
    exact continuous_fst.mul
      ((continuous_apply k).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd))

theorem entry_injective {t t' : ℝ} {x x' : E d} (h : entry t x = entry t' x') :
    t = t' ∧ (t ≠ 0 → x = x') := by
  have h' := congrArg WithLp.ofLp h
  simp only [entry] at h'
  have ht : t = t' := by simpa using congrFun h' 0
  refine ⟨ht, fun hne => ?_⟩
  subst ht
  apply (WithLp.ofLp_injective 2)
  funext k
  have := congrFun h' k.succ
  simp only [Fin.cons_succ, Pi.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ hne this

/-- `(x, t) ↦ (tᵢ, tᵢ xᵢ)ᵢ` on representatives. -/
def pairMap (a : (Multiplicative (ZMod p) → E d) × Weights (Multiplicative (ZMod p))) :
    ZMod p → E (d + 1) :=
  fun i => entry (a.2.1 (Multiplicative.ofAdd i)) (a.1 (Multiplicative.ofAdd i))

theorem pairMap_eq {a b : (Multiplicative (ZMod p) → E d) × Weights (Multiplicative (ZMod p))}
    (h : (setoid _ _).r a b) : pairMap a = pairMap b := by
  funext i
  simp only [pairMap]
  rw [← h.1]
  by_cases hi : a.2.1 (Multiplicative.ofAdd i) = 0
  · simp [entry, hi]
  · rw [h.2 _ hi]

theorem continuous_pairMap :
    Continuous (pairMap : (Multiplicative (ZMod p) → E d) × Weights (Multiplicative (ZMod p)) →
      ZMod p → E (d + 1)) :=
  continuous_pi fun i => by
    change Continuous ((fun q : ℝ × E d => entry q.1 q.2) ∘
      fun a : (Multiplicative (ZMod p) → E d) × Weights (Multiplicative (ZMod p)) =>
        (a.2.1 (Multiplicative.ofAdd i), a.1 (Multiplicative.ofAdd i)))
    exact continuous_entry.comp
      ((((continuous_apply _).comp continuous_subtype_val).comp continuous_snd).prodMk
        ((continuous_apply _).comp continuous_fst))

/-- The map `t₁ x₁ ⊕ ⋯ ⊕ t_p x_p ↦ (tᵢ, tᵢ xᵢ)ᵢ` on the join. -/
def joinMap : Join (Multiplicative (ZMod p)) (E d) → ZMod p → E (d + 1) :=
  Quotient.lift pairMap fun _ _ h => pairMap_eq h

theorem continuous_joinMap : Continuous (joinMap (p := p) (d := d)) :=
  continuous_quot_lift _ continuous_pairMap

theorem joinMap_mk (x : Multiplicative (ZMod p) → E d) (t : Weights (Multiplicative (ZMod p))) :
    joinMap (mk x t) = pairMap (x, t) := rfl

variable [Fact p.Prime]

/-- Off the diagonal of the join, the entries are not all equal. -/
theorem exists_joinMap_ne (z : DeletedJoin (Multiplicative (ZMod p)) (E d)) :
    ∃ i j, joinMap z.1 i ≠ joinMap z.1 j := by
  by_contra! hall
  obtain ⟨x, t, hz⟩ := exists_mk z.1
  apply z.2
  rw [← hz] at hall ⊢
  have he (i : Multiplicative (ZMod p)) :
      entry (t.1 i) (x i) = entry (t.1 1) (x 1) := by
    simpa [joinMap_mk, pairMap] using hall (Multiplicative.toAdd i) 0
  have ht (i) : t.1 i = t.1 1 := (entry_injective (he i)).1
  have hcard : (Nat.card (Multiplicative (ZMod p)) : ℝ) * t.1 1 = 1 := by
    have h1 : ∑ i, t.1 i = ∑ _i : Multiplicative (ZMod p), t.1 1 :=
      Finset.sum_congr rfl fun i _ => ht i
    rw [← finsum_eq_sum_of_fintype, t.2.2, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Nat.card_eq_fintype_card] at h1
    exact h1.symm
  have hpos : t.1 1 ≠ 0 := fun h => by simp [h] at hcard
  have hval : t.1 1 = (Nat.card (Multiplicative (ZMod p)) : ℝ)⁻¹ :=
    eq_inv_of_mul_eq_one_right hcard
  refine ⟨x 1, t, fun i => (ht i).trans hval, ?_⟩
  congr 1
  funext i
  exact (entry_injective (he i)).2 (by rw [ht i]; exact hpos)

theorem pairMap_smul (k : Multiplicative (ZMod p)) (x : Multiplicative (ZMod p) → E d)
    (t : Weights (Multiplicative (ZMod p))) (i : ZMod p) :
    joinMap (k • mk x t) i = joinMap (mk x t) (i - Multiplicative.toAdd k) := by
  rw [smul_mk, joinMap_mk, joinMap_mk]
  simp only [pairMap, permWeights, smul_eq_mul]
  have : k⁻¹ * Multiplicative.ofAdd i = Multiplicative.ofAdd (i - Multiplicative.toAdd k) := by
    rw [← ofAdd_toAdd k, ← ofAdd_neg, ← ofAdd_add, toAdd_ofAdd, neg_add_eq_sub]
  rw [this]

/-- **The map `h` of the proof of Proposition 6.3.2**: the `ℤ/p`-map
`(ℝ^d)^{*p}_Δ → (ℝ^{d+1})^p_Δ`, `t₁ x₁ ⊕ ⋯ ⊕ t_p x_p ↦ (tᵢ, tᵢ xᵢ)ᵢ`. -/
def toDeletedProduct :
    EquivariantMap (Multiplicative (ZMod p)) (DeletedJoin (Multiplicative (ZMod p)) (E d))
      (DeletedProduct p (d + 1)) where
  toFun z := ⟨joinMap z.1, exists_joinMap_ne z⟩
  continuous_toFun := Continuous.subtype_mk (continuous_joinMap.comp continuous_subtype_val) _
  map_smul' k z := by
    apply Subtype.ext
    funext i
    obtain ⟨x, t, hz⟩ := exists_mk z.1
    change joinMap (k • z.1) i = joinMap z.1 (i - Multiplicative.toAdd k)
    rw [← hz]
    exact pairMap_smul k x t i

/-- **The `ℤ/p`-index of the deleted join of `ℝ^d`.** The second inequality of Proposition 6.3.2
of J. Matoušek, *Using the Borsuk–Ulam Theorem*: for a prime `p`,
`ind_{ℤ/p} (ℝ^d)^{*p}_Δ ≤ (d + 1)(p - 1) - 1`. -/
theorem gIndex_deletedJoin_le :
    GIndex.gIndex (Multiplicative (ZMod p)) (DeletedJoin (Multiplicative (ZMod p)) (E d)) ≤
      (((d + 1) * (p - 1) - 1 : ℕ) : WithBot ℕ∞) :=
  (GIndex.gIndex_mono toDeletedProduct).trans gIndex_deletedProduct_le

end DeletedProduct

end TopComb.PFoldJoin
