module

public import TopComb.CliffordClasses.CharacterClasses

/-!
# The class of a graded tensor product

Let the real bundle `ν` over `B` be the orthogonal sum of `ν₁` and `ν₂`, of ranks `2m₁, 2m₂ > 0`,
and let `H` be a Clifford bundle for `ν` that is isomorphic to `H₁ ⊗̂ H₂`. On the fibre product
`D = S(ν₁ ⊕ ℝ) ×_B S(ν₂ ⊕ ℝ)`, with the projections `p₁`, `p₂`, there is the map
`q : D → S(ν ⊕ ℝ)`, `(v, s, w, t) ↦ (v + w, min(s, t))` divided by its length.

* `TensorIso.pull_join_symbol`: `q^*σ_H = p₁^*σ_{H₁} · p₂^*σ_{H₂}`;
* `TensorIso.isClass`: **the normalized class of `H₁ ⊗̂ H₂`** is the product of the normalized
  classes;
* `TensorIso.nondeg_left`: over a point, if `H₁ ⊗̂ H₂` has a normalized class, so has `H₁`, provided
  that some Clifford modules for `ν₁`, `ν₂` have normalized classes.
-/

@[expose] public section

noncomputable section

open Topology Module CategoryTheory PowerSeries

namespace TopComb

open KTheory ProjectionBundle

namespace CliffordBundle

variable {K : Type} [Field K] [CharZero K] {B V V₁ V₂ : Type} [TopologicalSpace B]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] {ν : ProjectionBundle B V}
  {ν₁ : ProjectionBundle B V₁} {ν₂ : ProjectionBundle B V₂} {s₁ : V₁ →L[ℝ] V} {s₂ : V₂ →L[ℝ] V}

/-! ### The fibre product -/

section Join

/-- The fibre product of the sphere bundles `S(ν₁ ⊕ ℝ)` and `S(ν₂ ⊕ ℝ)`. -/
abbrev Double (ν₁ : ProjectionBundle B V₁) (ν₂ : ProjectionBundle B V₂) : Type :=
  (ν₂.pullback (Cap.toBase ν₁)).Cap

/-- The first projection of the fibre product. -/
def fstCap (ν₁ : ProjectionBundle B V₁) (ν₂ : ProjectionBundle B V₂) :
    C(Double ν₁ ν₂, ν₁.Cap) := Cap.toBase _

/-- The second projection of the fibre product. -/
def sndCap (ν₁ : ProjectionBundle B V₁) (ν₂ : ProjectionBundle B V₂) :
    C(Double ν₁ ν₂, ν₂.Cap) := Cap.pullMap (Cap.toBase ν₁)

/-- The projection of the fibre product onto the base. -/
def doubleBase (ν₁ : ProjectionBundle B V₁) (ν₂ : ProjectionBundle B V₂) : C(Double ν₁ ν₂, B) :=
  (Cap.toBase ν₁).comp (fstCap ν₁ ν₂)

/-- The vector `v + w` on the fibre product. -/
def joinVec (ν₁ : ProjectionBundle B V₁) (ν₂ : ProjectionBundle B V₂) (s₁ : V₁ →L[ℝ] V)
    (s₂ : V₂ →L[ℝ] V) : C(Double ν₁ ν₂, V) :=
  ⟨fun z ↦ s₁ (fstCap ν₁ ν₂ z).fst + s₂ (sndCap ν₁ ν₂ z).fst, by fun_prop⟩

/-- The function `min(s, t)` on the fibre product. -/
def joinHt (ν₁ : ProjectionBundle B V₁) (ν₂ : ProjectionBundle B V₂) : C(Double ν₁ ν₂, ℝ) :=
  ⟨fun z ↦ min (fstCap ν₁ ν₂ z).ht (sndCap ν₁ ν₂ z).ht, by fun_prop⟩

theorem IsSum.pr_joinVec (h : IsSum ν₁ ν₂ ν s₁ s₂) (z : Double ν₁ ν₂) :
    ν.pr (doubleBase ν₁ ν₂ z) (joinVec ν₁ ν₂ s₁ s₂ z) = joinVec ν₁ ν₂ s₁ s₂ z :=
  h.mem _ _ _ (fstCap ν₁ ν₂ z).pr_fst (sndCap ν₁ ν₂ z).pr_fst

theorem IsSum.join_pos (h : IsSum ν₁ ν₂ ν s₁ s₂) (z : Double ν₁ ν₂) :
    0 < joinHt ν₁ ν₂ z ^ 2 + ‖joinVec ν₁ ν₂ s₁ s₂ z‖ ^ 2 := by
  have h₀ : ‖joinVec ν₁ ν₂ s₁ s₂ z‖ ^ 2 =
      ‖(fstCap ν₁ ν₂ z).fst‖ ^ 2 + ‖(sndCap ν₁ ν₂ z).fst‖ ^ 2 :=
    h.norm_sq _ _ _ (fstCap ν₁ ν₂ z).pr_fst (sndCap ν₁ ν₂ z).pr_fst
  have h₁ := (fstCap ν₁ ν₂ z).norm_sq
  have h₂ := (sndCap ν₁ ν₂ z).norm_sq
  have h₃ : 0 ≤ ‖(fstCap ν₁ ν₂ z).fst‖ ^ 2 := by positivity
  have h₄ : 0 ≤ ‖(sndCap ν₁ ν₂ z).fst‖ ^ 2 := by positivity
  rw [h₀]
  change 0 < min (fstCap ν₁ ν₂ z).ht (sndCap ν₁ ν₂ z).ht ^ 2 + _
  rcases min_choice (fstCap ν₁ ν₂ z).ht (sndCap ν₁ ν₂ z).ht with h' | h' <;> rw [h'] <;> linarith

/-- **The map** `(v, s, w, t) ↦ (v + w, min(s, t))`, divided by its length. -/
def IsSum.join (h : IsSum ν₁ ν₂ ν s₁ s₂) : C(Double ν₁ ν₂, ν.Cap) :=
  Cap.lift (doubleBase ν₁ ν₂) (joinVec ν₁ ν₂ s₁ s₂) (joinHt ν₁ ν₂) h.pr_joinVec h.join_pos

theorem IsSum.toBase_comp_join (h : IsSum ν₁ ν₂ ν s₁ s₂) :
    (Cap.toBase ν).comp h.join = doubleBase ν₁ ν₂ := rfl

variable {ι ι₁ ι₂ : Type} [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
  [DecidableEq ι₂] {H : CliffordBundle ℂ ν ι} {H₁ : CliffordBundle ℂ ν₁ ι₁}
  {H₂ : CliffordBundle ℂ ν₂ ι₂}

/-- **The product formula on the fibre product**: `q^*σ_H = p₁^*σ_{H₁} · p₂^*σ_{H₂}`. -/
theorem TensorIso.pull_join_symbol [CompactSpace B] [FiniteDimensional ℝ V₁]
    [FiniteDimensional ℝ V₂] (T : TensorIso H H₁ H₂ s₁ s₂) :
    pull T.isSum.join H.symbol =
      pull (fstCap ν₁ ν₂) H₁.symbol * pull (sndCap ν₁ ν₂) H₂.symbol := by
  have h (z) : 0 < joinHt ν₁ ν₂ z ^ 2 +
      ‖ν.pr (doubleBase ν₁ ν₂ z) (joinVec ν₁ ν₂ s₁ s₂ z)‖ ^ 2 := by
    rw [T.isSum.pr_joinVec]
    exact T.isSum.join_pos z
  have e₁ : pull (fstCap ν₁ ν₂) H₁.symbol = (H₁.oddFamily (doubleBase ν₁ ν₂)
      (.comp ⟨Cap.fst, Cap.continuous_fst⟩ (fstCap ν₁ ν₂))
      (.comp ⟨Cap.ht, Cap.continuous_ht⟩ (fstCap ν₁ ν₂)) fun z ↦ cap_pos _).toK :=
    (H₁.capFamily.toK_comp (fstCap ν₁ ν₂)).symm
  have e₂ : pull (sndCap ν₁ ν₂) H₂.symbol = (H₂.oddFamily (doubleBase ν₁ ν₂)
      (.comp ⟨Cap.fst, Cap.continuous_fst⟩ (sndCap ν₁ ν₂))
      (.comp ⟨Cap.ht, Cap.continuous_ht⟩ (sndCap ν₁ ν₂)) fun z ↦ cap_pos _).toK :=
    (H₂.capFamily.toK_comp (sndCap ν₁ ν₂)).symm
  have e : pull T.isSum.join H.symbol = (H.oddFamily (doubleBase ν₁ ν₂) (joinVec ν₁ ν₂ s₁ s₂)
      (joinHt ν₁ ν₂) h).toK := (H.toK_oddFamily T.isSum.pr_joinVec T.isSum.join_pos h).symm
  rw [e₁, e₂, e]
  exact (T.toK_mul_toK (fun z ↦ (fstCap ν₁ ν₂ z).pr_fst) (fun z ↦ (sndCap ν₁ ν₂ z).pr_fst) _ _
    (fun _ ↦ rfl) (fun _ ↦ rfl) h).symm

/-! ### The classes -/

omit [CharZero K] in
theorem coeff_double (u : EvenCohomology K (TopCat.of (Double ν₁ ν₂)))
    (A : (EvenCohomology K (TopCat.of B))⟦X⟧) (m k : ℕ) :
    coeff (m + k) (C u * seriesPull (doubleBase ν₁ ν₂) A * PowerSeries.X ^ m) =
      u * evenPull (doubleBase ν₁ ν₂) (coeff k A) := by
  rw [add_comm, coeff_mul_X_pow, coeff_C_mul, coeff_seriesPull]

variable [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂] {m₁ m₂ : ℕ}

omit [CharZero K] in
/-- The product `p₁^*u₁ · p₂^*u₂ · π^*(a)` determines `a`. -/
theorem double_mul_injective {u₁ : EvenCohomology K (TopCat.of ν₁.Cap)}
    {u₂ : EvenCohomology K (TopCat.of ν₂.Cap)} (h₁ : IsFibreClass ν₁ m₁ u₁)
    (h₂ : IsFibreClass ν₂ m₂ u₂) (hν₁ : ν₁.HasRank (2 * m₁)) (hm₁ : 0 < m₁)
    (hν₂ : ν₂.HasRank (2 * m₂)) (hm₂ : 0 < m₂) {a b : EvenCohomology K (TopCat.of B)}
    (h : evenPull (fstCap ν₁ ν₂) u₁ * evenPull (sndCap ν₁ ν₂) u₂ *
        evenPull (doubleBase ν₁ ν₂) a =
      evenPull (fstCap ν₁ ν₂) u₁ * evenPull (sndCap ν₁ ν₂) u₂ *
        evenPull (doubleBase ν₁ ν₂) b) : a = b := by
  have key (c : EvenCohomology K (TopCat.of B)) : evenPull (fstCap ν₁ ν₂) u₁ *
      evenPull (sndCap ν₁ ν₂) u₂ * evenPull (doubleBase ν₁ ν₂) c =
        evenPull (Cap.pullMap (Cap.toBase ν₁)) u₂ *
          evenPull (Cap.toBase _) (u₁ * evenPull (Cap.toBase ν₁) c) := by
    rw [map_mul, evenPull_evenPull]
    change _ = evenPull (sndCap ν₁ ν₂) u₂ * (evenPull (fstCap ν₁ ν₂) u₁ *
      evenPull (doubleBase ν₁ ν₂) c)
    ring
  rw [key, key] at h
  exact h₁.mul_injective hν₁ hm₁ ((h₂.pullback (Cap.toBase ν₁)).mul_injective
    (hν₂.pullback _) hm₂ h)

variable [ConnectedSpace ν.Cap] [ConnectedSpace ν₁.Cap] [ConnectedSpace ν₂.Cap] [CompactSpace B]

/-- The Chern character of `q^*σ_H`, in terms of the normalized classes of `H₁` and `H₂`. -/
theorem TensorIso.seriesPull_join (T : TensorIso H H₁ H₂ s₁ s₂) (hν₂ : ν₂.HasRank (2 * m₂))
    (hm₂ : 0 < m₂) {A₁ A₂ : (EvenCohomology K (TopCat.of B))⟦X⟧}
    {u₁ : EvenCohomology K (TopCat.of ν₁.Cap)} {u₂ : EvenCohomology K (TopCat.of ν₂.Cap)}
    (h₁ : chernCharacter ν₁.Cap K H₁.symbol = classProduct ν₁ m₁ u₁ A₁)
    (h₂ : chernCharacter ν₂.Cap K H₂.symbol = classProduct ν₂ m₂ u₂ A₂) :
    seriesPull T.isSum.join (chernCharacter ν.Cap K H.symbol) =
      C (evenPull (fstCap ν₁ ν₂) u₁ * evenPull (sndCap ν₁ ν₂) u₂) *
        seriesPull (doubleBase ν₁ ν₂) (A₁ * A₂) * PowerSeries.X ^ (m₁ + m₂) := by
  have : ConnectedSpace (Double ν₁ ν₂) := by
    obtain ⟨n, hn⟩ : ∃ n, 2 * m₂ = n + 1 := ⟨2 * m₂ - 1, by omega⟩
    exact ((hn ▸ hν₂).pullback (Cap.toBase ν₁)).connectedSpace_cap
  have e₁ : seriesPull (fstCap ν₁ ν₂) (classProduct ν₁ m₁ u₁ A₁) =
      C (evenPull (fstCap ν₁ ν₂) u₁) * seriesPull (doubleBase ν₁ ν₂) A₁ *
        PowerSeries.X ^ m₁ := by
    rw [classProduct, map_mul, map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C,
      seriesPull_seriesPull]
    rfl
  have e₂ : seriesPull (sndCap ν₁ ν₂) (classProduct ν₂ m₂ u₂ A₂) =
      C (evenPull (sndCap ν₁ ν₂) u₂) * seriesPull (doubleBase ν₁ ν₂) A₂ *
        PowerSeries.X ^ m₂ := by
    rw [classProduct, map_mul, map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C,
      seriesPull_seriesPull]
    rfl
  rw [← chernCharacter_pull, T.pull_join_symbol, map_mul, chernCharacter_pull, chernCharacter_pull]
  change seriesPull _ _ * seriesPull _ _ = _
  rw [h₁, h₂, e₁, e₂, map_mul, map_mul, pow_add]
  ring

/-- The part of degree `2(m₁ + m₂)` of `q^*ch(σ_H)` is `p₁^*u₁ · p₂^*u₂`. -/
theorem TensorIso.evenPull_join (T : TensorIso H H₁ H₂ s₁ s₂) (hν₂ : ν₂.HasRank (2 * m₂))
    (hm₂ : 0 < m₂) {A₁ A₂ : (EvenCohomology K (TopCat.of B))⟦X⟧} (hA₁ : constantCoeff A₁ = 1)
    (hA₂ : constantCoeff A₂ = 1)
    {u₁ : EvenCohomology K (TopCat.of ν₁.Cap)} {u₂ : EvenCohomology K (TopCat.of ν₂.Cap)}
    (h₁ : chernCharacter ν₁.Cap K H₁.symbol = classProduct ν₁ m₁ u₁ A₁)
    (h₂ : chernCharacter ν₂.Cap K H₂.symbol = classProduct ν₂ m₂ u₂ A₂) :
    evenPull T.isSum.join (coeff (m₁ + m₂) (chernCharacter ν.Cap K H.symbol)) =
      evenPull (fstCap ν₁ ν₂) u₁ * evenPull (sndCap ν₁ ν₂) u₂ := by
  have h := coeff_double (evenPull (fstCap ν₁ ν₂) u₁ * evenPull (sndCap ν₁ ν₂) u₂)
    (A₁ * A₂) (m₁ + m₂) 0
  rw [add_zero, coeff_zero_eq_constantCoeff_apply, map_mul constantCoeff, hA₁, hA₂, mul_one,
    map_one, mul_one] at h
  rw [← coeff_seriesPull, T.seriesPull_join hν₂ hm₂ h₁ h₂, h]

variable [ConnectedSpace B] [FiniteDimensional ℝ V]

omit [CharZero K] [ConnectedSpace ν₁.Cap] [ConnectedSpace ν₂.Cap] [CompactSpace B]
  [ConnectedSpace B] in
/-- The product `p₁^*u₁ · p₂^*u₂` is not zero. -/
theorem double_ne_zero [Nonempty B] {u₁ : EvenCohomology K (TopCat.of ν₁.Cap)}
    {u₂ : EvenCohomology K (TopCat.of ν₂.Cap)} (h₁ : IsFibreClass ν₁ m₁ u₁)
    (h₂ : IsFibreClass ν₂ m₂ u₂) (hν₁ : ν₁.HasRank (2 * m₁)) (hm₁ : 0 < m₁)
    (hν₂ : ν₂.HasRank (2 * m₂)) (hm₂ : 0 < m₂) :
    evenPull (fstCap ν₁ ν₂) u₁ * evenPull (sndCap ν₁ ν₂) u₂ ≠ 0 := fun h ↦ by
  have h₄ : (1 : EvenCohomology K (TopCat.of B)) = 0 :=
    double_mul_injective h₁ h₂ hν₁ hm₁ hν₂ hm₂ (by rw [h, zero_mul, zero_mul])
  obtain ⟨b⟩ := (inferInstance : Nonempty B)
  refine h₁.fibre b ?_
  have h₅ : (1 : EvenCohomology K (TopCat.of ν₁.Cap)) = 0 := by
    rw [← map_one (evenPull (Cap.toBase ν₁)), h₄, map_zero]
  rw [← mul_one u₁, h₅, mul_zero, map_zero]

omit [FiniteDimensional ℝ V] in
/-- The part of `ch(σ_H)` of degree `2(m₁ + m₂)` is not zero. -/
theorem TensorIso.coeff_ne_zero (T : TensorIso H H₁ H₂ s₁ s₂) (hν₁ : ν₁.HasRank (2 * m₁))
    (hm₁ : 0 < m₁) (hν₂ : ν₂.HasRank (2 * m₂)) (hm₂ : 0 < m₂)
    {A₁ A₂ : (EvenCohomology K (TopCat.of B))⟦X⟧} (h₁ : IsClass H₁ m₁ A₁)
    (h₂ : IsClass H₂ m₂ A₂) : coeff (m₁ + m₂) (chernCharacter ν.Cap K H.symbol) ≠ 0 := by
  obtain ⟨hA₁, u₁, hu₁, h₁⟩ := h₁
  obtain ⟨hA₂, u₂, hu₂, h₂⟩ := h₂
  intro h
  have h₃ := T.evenPull_join hν₂ hm₂ hA₁ hA₂ h₁ h₂
  rw [h, map_zero] at h₃
  exact double_ne_zero hu₁ hu₂ hν₁ hm₁ hν₂ hm₂ h₃.symm

/-- **The normalized class of a graded tensor product** is the product of the normalized
classes. -/
theorem TensorIso.isClass (T : TensorIso H H₁ H₂ s₁ s₂) (hν₁ : ν₁.HasRank (2 * m₁))
    (hm₁ : 0 < m₁) (hν₂ : ν₂.HasRank (2 * m₂)) (hm₂ : 0 < m₂) (hν : ν.HasRank (2 * (m₁ + m₂)))
    {A₁ A₂ : (EvenCohomology K (TopCat.of B))⟦X⟧} (h₁ : IsClass H₁ m₁ A₁)
    (h₂ : IsClass H₂ m₂ A₂) : IsClass H (m₁ + m₂) (A₁ * A₂) := by
  have cap {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {η : ProjectionBundle B W}
      {m : ℕ} (hη : η.HasRank (2 * m)) (hm : 0 < m) (b : B) :
      ConnectedSpace (η.pullback (.const PUnit b)).Cap := by
    obtain ⟨n, hn⟩ : ∃ n, 2 * m = n + 1 := ⟨2 * m - 1, by omega⟩
    exact ((hn ▸ hη).pullback _).connectedSpace_cap
  have hH : Nondeg K H (m₁ + m₂) := fun b ↦ by
    have := cap hν₁ hm₁ b
    have := cap hν₂ hm₂ b
    have := cap hν (Nat.add_pos_left hm₁ _) b
    have h := (T.pullback (.const PUnit b)).coeff_ne_zero (hν₁.pullback _) hm₁ (hν₂.pullback _) hm₂
      (h₁.pullback _) (h₂.pullback _)
    rwa [symbol_pullback, chernCharacter_pull, coeff_map] at h
  obtain ⟨A, hA⟩ := hH.exists_isClass hν (Nat.add_pos_left hm₁ _)
  suffices h : A = A₁ * A₂ from h ▸ hA
  obtain ⟨hA₀, u, hu, hA⟩ := hA
  obtain ⟨hA₁, u₁, hu₁, h₁⟩ := h₁
  obtain ⟨hA₂, u₂, hu₂, h₂⟩ := h₂
  have hq := T.evenPull_join hν₂ hm₂ hA₁ hA₂ h₁ h₂
  have hq' := T.seriesPull_join hν₂ hm₂ h₁ h₂
  rw [hA, coeff_classProduct_self u hA₀] at hq
  refine PowerSeries.ext fun k ↦ double_mul_injective hu₁ hu₂ hν₁ hm₁ hν₂ hm₂ ?_
  rw [← coeff_double _ (A₁ * A₂) (m₁ + m₂), ← hq', hA, coeff_seriesPull, coeff_classProduct,
    map_mul (evenPull T.isSum.join), evenPull_evenPull, T.isSum.toBase_comp_join, hq]

end Join

/-! ### Clifford modules over a point -/

section Point

omit [CharZero K] in
/-- The even cohomology of a point is concentrated in degree zero. -/
theorem evenComp_point {k : ℕ} (hk : k ≠ 0) (a : EvenCohomology K (TopCat.of PUnit)) :
    evenComp k a = 0 := by
  have : ContractibleSpace (TopCat.of PUnit) := inferInstanceAs (ContractibleSpace PUnit)
  have := subsingleton_cohomologyGroup_of_contractible K (TopCat.of PUnit)
    (Nat.mul_ne_zero two_ne_zero hk)
  rw [evenComp, Subsingleton.elim (a.val (2 * k)) 0, map_zero]

variable {ν : ProjectionBundle PUnit V} {ν₁ : ProjectionBundle PUnit V₁}
  {ν₂ : ProjectionBundle PUnit V₂} [FiniteDimensional ℝ V] [FiniteDimensional ℝ V₁]
  [FiniteDimensional ℝ V₂] [ConnectedSpace ν.Cap] [ConnectedSpace ν₁.Cap]
  [ConnectedSpace ν₂.Cap] {m₁ m₂ : ℕ} {ι ι₁ ι₂ κ κ₁ κ₂ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] [DecidableEq κ]
  [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂] {H : CliffordBundle ℂ ν ι}
  {S₁ : CliffordBundle ℂ ν₁ ι₁} {S₂ : CliffordBundle ℂ ν₂ ι₂} {H' : CliffordBundle ℂ ν κ}
  {H₁ : CliffordBundle ℂ ν₁ κ₁} {H₂ : CliffordBundle ℂ ν₂ κ₂}

/-- If the graded tensor product `S₁ ⊗̂ S₂` of two Clifford modules has a normalized class, so has
the first factor, provided that there are Clifford modules `H₁`, `H₂` for `ν₁`, `ν₂` that have
normalized classes. -/
theorem TensorIso.nondeg_left (T : TensorIso H S₁ S₂ s₁ s₂) (T' : TensorIso H' H₁ H₂ s₁ s₂)
    (hν₁ : ν₁.HasRank (2 * m₁)) (hm₁ : 0 < m₁) (hν₂ : ν₂.HasRank (2 * m₂)) (hm₂ : 0 < m₂)
    (hν : ν.HasRank (2 * (m₁ + m₂))) {A A₁ A₂ : (EvenCohomology K (TopCat.of PUnit))⟦X⟧}
    (h : IsClass H (m₁ + m₂) A) (h₁ : IsClass H₁ m₁ A₁) (h₂ : IsClass H₂ m₂ A₂) :
    Nondeg K S₁ m₁ := fun b h₀ ↦ by
  have hc : coeff m₁ (chernCharacter ν₁.Cap K S₁.symbol) = 0 := by
    let j : C(ν₁.Cap, (ν₁.pullback (.const PUnit b)).Cap) :=
      ⟨fun z ↦ .of z.pt z.vec z.vec_mem z.norm_vec,
        Sph.continuous_iff.2 ⟨Sph.continuous_pt, Sph.continuous_vec⟩⟩
    have hj : (Cap.pullMap (.const PUnit b)).comp j = .id ν₁.Cap := rfl
    rw [← map_zero (evenPull j), ← h₀, evenPull_evenPull, hj]
    exact (evenMap_id _).symm
  obtain ⟨hA₁, u₁, hu₁, h₁⟩ := h₁
  obtain ⟨hA₂, u₂, hu₂, h₂⟩ := h₂
  have hch : chernCharacter ν₁.Cap K S₁.symbol = 0 := PowerSeries.ext fun k ↦ by
    by_cases hk : k = m₁
    · rw [hk, hc, map_zero]
    · have hd : evenComp k (coeff k (chernCharacter ν₁.Cap K S₁.symbol)) =
          coeff k (chernCharacter ν₁.Cap K S₁.symbol) := by
        rw [← evenClass_chernPart, evenComp_evenClass]
      obtain ⟨a, ha, -⟩ := hu₁.existsUnique hν₁ hm₁
        (evenPull_south_chernCharacter (K := K) (H := S₁) k)
      have ha' : evenComp 0 a = a := eq_evenComp fun j hj ↦ evenComp_point hj a
      have h₃ := hu₁.evenComp_mul 0 (evenPull (Cap.toBase ν₁) a)
      rw [← evenPull_evenComp, ha', ← ha, add_zero] at h₃
      rw [map_zero, ← hd, ← h₃]
      exact evenComp_evenClass_of_ne hk _
  have hq : evenPull T.isSum.join (coeff (m₁ + m₂) (chernCharacter ν.Cap K H.symbol)) = 0 := by
    have : ConnectedSpace (Double ν₁ ν₂) := by
      obtain ⟨n, hn⟩ : ∃ n, 2 * m₂ = n + 1 := ⟨2 * m₂ - 1, by omega⟩
      exact ((hn ▸ hν₂).pullback (Cap.toBase ν₁)).connectedSpace_cap
    rw [← coeff_seriesPull, ← chernCharacter_pull, T.pull_join_symbol, map_mul,
      chernCharacter_pull, hch, map_zero, zero_mul, map_zero]
  obtain ⟨a, ha, -⟩ := h.isFibreClass.1.existsUnique hν (Nat.add_pos_left hm₁ _)
    (evenPull_south_chernCharacter (K := K) (H := H') (m₁ + m₂))
  refine double_ne_zero hu₁ hu₂ hν₁ hm₁ hν₂ hm₂ ?_
  rw [← T'.evenPull_join hν₂ hm₂ hA₁ hA₂ h₁ h₂, ha, map_mul (evenPull T'.isSum.join)]
  exact (congrArg (· * _) hq).trans (zero_mul _)

end Point

end CliffordBundle

end TopComb
