module

public import TopComb.CW.ConeComplex
public import TopComb.GCW.RelSubcomplex
public import TopComb.GCW.Whitehead

/-!
# The cones defined by the order of a finite family of linear forms

Let `λ_i`, `i ∈ κ`, be a finite family of linear forms on a finite dimensional real vector space
`E` which contains the form `0` and separates the points of `E`. Two points `x`, `y` belong to
the same cone if the forms take their values at `x` and at `y` in the same order: `λ_i(x) < λ_j(x)`
if and only if `λ_i(y) < λ_j(y)`. These cones form a finite partition of `E` into relatively open
polyhedral cones (`TopComb.OrderCone.isConePartition`).

Let a finite group `G` act linearly on `E` and on the index set `κ`, with `λ_{g i}(g x) = λ_i(x)`.
Then `G` permutes the cones, an element which maps a cone to itself fixes it pointwise
(`TopComb.OrderCone.smul_eq_of_mem`), and the fixed point set of `G` is a union of cones
(`TopComb.OrderCone.smul_eq_of_mem_of_smul_eq`). So a sphere `T = {ν = 1}` for a `G`-invariant
radial function `ν` is a `G`-complex with these cones as cells
(`TopComb.OrderCone.isCellularAction`). This is an elementary proof that the unit sphere of a
representation of a finite group is a `G`-complex (compare T. tom Dieck, *Transformation Groups*,
II.1, p. 98–102).
-/

@[expose] public section

noncomputable section

open Set Metric Topology Module Filter
open scoped Pointwise
open TopComb.CW TopComb.CW.ConeCell TopComb.CW.ConeComplex

universe u v

namespace TopComb.OrderCone

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {κ : Type*}

/-- The strict order of the values of the forms at `x`. -/
def pattern (lam : κ → E →L[ℝ] ℝ) (x : E) : Set (κ × κ) := {p | lam p.1 x < lam p.2 x}

/-- The cone of the points at which the forms take their values in the same order as at `x`. -/
def orderCone (lam : κ → E →L[ℝ] ℝ) (x : E) : Set E := {y | pattern lam y = pattern lam x}

/-- The set of all cones. -/
def orderCones (lam : κ → E →L[ℝ] ℝ) : Set (Set E) := range (orderCone lam)

variable {lam : κ → E →L[ℝ] ℝ}

theorem mem_orderCone_self (x : E) : x ∈ orderCone lam x := rfl

theorem lt_iff_of_mem {x y : E} (h : y ∈ orderCone lam x) (i j : κ) :
    lam i y < lam j y ↔ lam i x < lam j x :=
  Set.ext_iff.1 (h : pattern lam y = pattern lam x) (i, j)

theorem eq_iff_of_mem {x y : E} (h : y ∈ orderCone lam x) (i j : κ) :
    lam i y = lam j y ↔ lam i x = lam j x := by
  have h1 := lt_iff_of_mem h i j
  have h2 := lt_iff_of_mem h j i
  constructor
  · intro h3
    exact le_antisymm (not_lt.1 fun h4 ↦ h3.not_gt (h2.2 h4))
      (not_lt.1 fun h4 ↦ h3.not_lt (h1.2 h4))
  · intro h3
    exact le_antisymm (not_lt.1 fun h4 ↦ h3.not_gt (h2.1 h4))
      (not_lt.1 fun h4 ↦ h3.not_lt (h1.1 h4))

theorem mem_orderCone_iff {x y : E} : y ∈ orderCone lam x ↔
    ∀ i j, lam i y < lam j y ↔ lam i x < lam j x :=
  ⟨lt_iff_of_mem, fun h ↦ Set.ext fun p ↦ h p.1 p.2⟩

theorem orderCone_eq_of_mem {x y : E} (h : y ∈ orderCone lam x) :
    orderCone lam y = orderCone lam x := by
  ext z
  change _ = _ ↔ _ = _
  rw [show pattern lam y = pattern lam x from h]

theorem orderCone_eq_polyCone (x : E) : orderCone lam x =
    polyCone {f | ∃ i j, lam i x = lam j x ∧ f = lam j - lam i}
      {f | ∃ i j, lam i x < lam j x ∧ f = lam j - lam i} := by
  ext y
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro _ ⟨i, j, hij, rfl⟩
      rw [sub_apply, sub_eq_zero]
      exact ((eq_iff_of_mem h i j).2 hij).symm
    · rintro _ ⟨i, j, hij, rfl⟩
      rw [sub_apply, sub_pos]
      exact (lt_iff_of_mem h i j).2 hij
  · rintro ⟨h1, h2⟩
    have key : ∀ i j, lam i x < lam j x → lam i y < lam j y := fun i j hij ↦ by
      have := h2 _ ⟨i, j, hij, rfl⟩
      rwa [sub_apply, sub_pos] at this
    refine mem_orderCone_iff.2 fun i j ↦ ⟨fun h ↦ ?_, key i j⟩
    rcases lt_trichotomy (lam i x) (lam j x) with h3 | h3 | h3
    · exact h3
    · have := h1 _ ⟨i, j, h3, rfl⟩
      rw [sub_apply, sub_eq_zero] at this
      exact absurd this.symm h.ne
    · exact absurd (key j i h3) h.not_gt

theorem finite_forms [Finite κ] (r : κ → κ → Prop) :
    {f | ∃ i j, r i j ∧ f = lam j - lam i}.Finite := by
  refine (Set.finite_range fun p : κ × κ ↦ lam p.2 - lam p.1).subset ?_
  rintro _ ⟨i, j, -, rfl⟩
  exact ⟨(i, j), rfl⟩

/-- The closure of a nonempty relatively open polyhedral cone is the closed polyhedral cone. -/
theorem closure_polyCone {F G : Set (E →L[ℝ] ℝ)} (h : (polyCone F G).Nonempty) :
    closure (polyCone F G) = polyClosedCone F G := by
  refine Subset.antisymm (closure_minimal (fun x hx ↦ ⟨hx.1, fun g hg ↦ (hx.2 g hg).le⟩) ?_) ?_
  · have h1 : polyClosedCone F G = (⋂ f ∈ F, {x | f x = 0}) ∩ ⋂ g ∈ G, {x | 0 ≤ g x} := by
      ext x
      simp [polyClosedCone]
    rw [h1]
    exact (isClosed_biInter fun f _ ↦ isClosed_eq f.continuous continuous_const).inter
      (isClosed_biInter fun g _ ↦ isClosed_le continuous_const g.continuous)
  · intro x hx
    obtain ⟨p, hp⟩ := h
    have ht : Tendsto (fun t : ℝ ↦ x + t • p) (𝓝[>] 0) (𝓝 x) := by
      have h2 : Continuous fun t : ℝ ↦ x + t • p := by fun_prop
      have h3 := h2.tendsto 0
      rw [zero_smul, add_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht (eventually_mem_nhdsWithin.mono fun t (h0 : 0 < t) ↦
      ⟨fun f hf ↦ ?_, fun g hg ↦ ?_⟩)
    · rw [map_add, map_smul, hx.1 f hf, hp.1 f hf, smul_zero, add_zero]
    · rw [map_add, map_smul]
      exact add_pos_of_nonneg_of_pos (hx.2 g hg) (mul_pos h0 (hp.2 g hg))

/-- **The partition into order cones.** For a finite family of linear forms which contains `0` and
separates points, the order cones form a finite partition into relatively open polyhedral cones. -/
theorem isConePartition [Finite κ] (o : κ) (ho : lam o = 0)
    (hsep : ∀ x, (∀ i, lam i x = 0) → x = 0) : IsConePartition (orderCones lam) where
  finite := by
    refine (Set.finite_range fun R : Set (κ × κ) ↦ {y | pattern lam y = R}).subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨pattern lam x, rfl⟩
  polyCone := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, _, finite_forms _, orderCone_eq_polyCone x⟩
  nonempty := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, mem_orderCone_self x⟩
  sUnion_eq := eq_univ_of_forall fun x ↦ ⟨_, ⟨x, rfl⟩, mem_orderCone_self x⟩
  pairwiseDisjoint := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
    refine Set.disjoint_left.2 fun z hz hz' ↦ hne ?_
    exact (orderCone_eq_of_mem hz).symm.trans (orderCone_eq_of_mem hz')
  closure_subset := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ ⟨z, hz, hz'⟩
    have hne : (polyCone {f | ∃ i j, lam i x = lam j x ∧ f = lam j - lam i}
        {f | ∃ i j, lam i x < lam j x ∧ f = lam j - lam i}).Nonempty := by
      rw [← orderCone_eq_polyCone]
      exact ⟨x, mem_orderCone_self x⟩
    rw [orderCone_eq_polyCone x, closure_polyCone hne] at hz' ⊢
    intro w hw
    have hwz : w ∈ orderCone lam z := by
      rw [orderCone_eq_of_mem hz]
      exact hw
    refine ⟨?_, ?_⟩
    · rintro _ ⟨i, j, hij, rfl⟩
      have := hz'.1 _ ⟨i, j, hij, rfl⟩
      rw [sub_apply, sub_eq_zero] at this ⊢
      exact (eq_iff_of_mem hwz j i).2 this
    · rintro _ ⟨i, j, hij, rfl⟩
      have := hz'.2 _ ⟨i, j, hij, rfl⟩
      rw [sub_apply, sub_nonneg] at this ⊢
      exact not_lt.1 fun h ↦ this.not_gt ((lt_iff_of_mem hwz j i).1 h)
  zero_mem := by
    refine ⟨0, Set.ext fun y ↦ ⟨fun h ↦ hsep y fun i ↦ ?_, ?_⟩⟩
    · have := (eq_iff_of_mem h i o).2 (by simp)
      rwa [ho, zero_apply] at this
    · rintro rfl
      exact mem_orderCone_self _

section Action

variable {G : Type v} [Group G] [MulAction G E] [MulAction G κ]

theorem smul_mem_orderCone (hlam : ∀ (g : G) i x, lam (g • i) (g • x) = lam i x) (g : G) {x y : E}
    (h : y ∈ orderCone lam x) : g • y ∈ orderCone lam (g • x) := by
  refine mem_orderCone_iff.2 fun i j ↦ ?_
  have h1 : ∀ i z, lam i (g • z) = lam (g⁻¹ • i) z := fun i z ↦ by
    rw [← hlam g (g⁻¹ • i) z, smul_inv_smul]
  rw [h1, h1, h1, h1]
  exact lt_iff_of_mem h _ _

theorem smul_orderCone (hlam : ∀ (g : G) i x, lam (g • i) (g • x) = lam i x) (g : G) (x : E) :
    g • orderCone lam x = orderCone lam (g • x) := by
  ext y
  rw [mem_smul_set_iff_inv_smul_mem]
  constructor
  · intro h
    simpa using smul_mem_orderCone hlam g h
  · intro h
    simpa using smul_mem_orderCone hlam g⁻¹ h

/-- An element of finite order which maps a point into its own cone fixes the point: the forms
`λ`, `g λ`, `g² λ`, … would take strictly monotone values at the point otherwise. -/
theorem smul_eq_of_mem [Finite G] (hlam : ∀ (g : G) i x, lam (g • i) (g • x) = lam i x)
    (hsep : ∀ x y, (∀ i, lam i x = lam i y) → x = y) {g : G} {x : E}
    (h : g • x ∈ orderCone lam x) : g • x = x := by
  have hpow : ∀ i (n : ℕ), lam (g⁻¹ • i) x < lam i x → lam (g⁻¹ ^ (n + 1) • i) x < lam i x := by
    intro i n hi
    induction n with
    | zero => simpa using hi
    | succ n ih =>
      have h1 := (lt_iff_of_mem h (g⁻¹ ^ (n + 1) • i) i).2 ih
      have h2 : ∀ j, lam j (g • x) = lam (g⁻¹ • j) x := fun j ↦ by
        rw [← hlam g (g⁻¹ • j) x, smul_inv_smul]
      rw [h2, h2, smul_smul, ← pow_succ'] at h1
      exact h1.trans hi
  have hpow' : ∀ i (n : ℕ), lam i x < lam (g⁻¹ • i) x → lam i x < lam (g⁻¹ ^ (n + 1) • i) x := by
    intro i n hi
    induction n with
    | zero => simpa using hi
    | succ n ih =>
      have h1 := (lt_iff_of_mem h i (g⁻¹ ^ (n + 1) • i)).2 ih
      have h2 : ∀ j, lam j (g • x) = lam (g⁻¹ • j) x := fun j ↦ by
        rw [← hlam g (g⁻¹ • j) x, smul_inv_smul]
      rw [h2, h2, smul_smul, ← pow_succ'] at h1
      exact hi.trans h1
  obtain ⟨n, hn⟩ : ∃ n, g⁻¹ ^ (n + 1) = 1 := by
    have h0 := orderOf_pos g⁻¹
    refine ⟨orderOf g⁻¹ - 1, ?_⟩
    rw [Nat.sub_add_cancel h0]
    exact pow_orderOf_eq_one _
  refine hsep _ _ fun i ↦ ?_
  have h2 : lam i (g • x) = lam (g⁻¹ • i) x := by
    rw [← hlam g (g⁻¹ • i) x, smul_inv_smul]
  rw [h2]
  rcases lt_trichotomy (lam (g⁻¹ • i) x) (lam i x) with h3 | h3 | h3
  · have := hpow i n h3
    rw [hn, one_smul] at this
    exact absurd this (lt_irrefl _)
  · exact h3
  · have := hpow' i n h3
    rw [hn, one_smul] at this
    exact absurd this (lt_irrefl _)

/-- An element fixing a point fixes the cone of this point pointwise. -/
theorem smul_eq_of_mem_of_smul_eq (hlam : ∀ (g : G) i x, lam (g • i) (g • x) = lam i x)
    (hsep : ∀ x y, (∀ i, lam i x = lam i y) → x = y) {g : G} {x y : E} (hx : g • x = x)
    (h : y ∈ orderCone lam x) : g • y = y := by
  have h2 : ∀ z i, lam i (g • z) = lam (g⁻¹ • i) z := fun z i ↦ by
    rw [← hlam g (g⁻¹ • i) z, smul_inv_smul]
  refine hsep _ _ fun i ↦ ?_
  rw [h2]
  refine (eq_iff_of_mem h _ _).2 ?_
  rw [← h2, hx]

end Action

/-! ### The equivariant complex on an invariant sphere -/

section Complex

variable [FiniteDimensional ℝ E] {G : Type v} [Group G] [MulAction G E] [MulAction G κ]
  {ν : E → ℝ} {T : Set E}

/-- The action of `G` on the sphere `T = {ν = 1}` of an invariant radial function. -/
abbrev sphereAction (hT : ∀ x, x ∈ T ↔ ν x = 1) (hνG : ∀ (g : G) x, ν (g • x) = ν x) :
    MulAction G T where
  smul g x := ⟨g • x.1, (hT _).2 ((hνG g _).trans ((hT _).1 x.2))⟩
  one_smul x := Subtype.ext (one_smul G x.1)
  mul_smul g h x := Subtype.ext (mul_smul g h x.1)

variable [Finite G]

/-- **Spheres of representations of finite groups are `G`-complexes**: the action permutes the
cells of the complex of order cones, and an element which maps a cell to itself fixes it
pointwise. -/
theorem isCellularAction (hC : IsConePartition (orderCones lam)) (hν : IsRadial ν)
    (hT : ∀ x, x ∈ T ↔ ν x = 1) (hνG : ∀ (g : G) x, ν (g • x) = ν x)
    (hlam : ∀ (g : G) i x, lam (g • i) (g • x) = lam i x)
    (hsep : ∀ x y, (∀ i, lam i x = lam i y) → x = y) (hG : ∀ g : G, ∃ L : E ≃ₗ[ℝ] E,
      ∀ x, L x = g • x) :
    letI := cw hC hν hT
    letI := sphereAction hT hνG
    IsCellularAction G (univ : Set T) := by
  let _ := cw hC hν hT
  let _ := sphereAction hT hνG
  refine ⟨fun g n ↦ ?_, fun g n ↦ ?_⟩
  · rintro (⟨_, ⟨z, rfl⟩, h0, hn⟩ : Cell (orderCones lam) n)
    obtain ⟨L, hL⟩ := hG g
    have himg : g • orderCone lam z = L '' orderCone lam z := by
      ext y
      simp only [mem_smul_set, mem_image, hL]
    refine ⟨(⟨g • orderCone lam z, ⟨g • z, (smul_orderCone hlam g z).symm⟩, fun h ↦ h0 ?_, ?_⟩ :
      Cell (orderCones lam) n), ?_⟩
    · have hg0 : g • (0 : E) = 0 := by rw [← hL, map_zero]
      ext y
      have : g • y ∈ g • orderCone lam z ↔ y ∈ orderCone lam z := smul_mem_smul_set_iff
      rw [← this, h, mem_singleton_iff, mem_singleton_iff]
      constructor
      · intro hy
        exact MulAction.injective g (hy.trans hg0.symm)
      · rintro rfl
        exact hg0
    · rw [himg]
      change finrank ℝ (Submodule.span ℝ ((L : E →ₗ[ℝ] E) '' orderCone lam z)) = n + 1
      rw [← Submodule.map_span, LinearEquiv.finrank_map_eq]
      exact hn
    · refine (congrArg (g • ·) (openCell_eq hC hν hT n _)).trans
        (Eq.trans ?_ (openCell_eq hC hν hT n _).symm)
      ext y
      change y ∈ g • {x : T | x.1 ∈ orderCone lam z} ↔ y.1 ∈ g • orderCone lam z
      rw [mem_smul_set_iff_inv_smul_mem, mem_smul_set_iff_inv_smul_mem]
      rfl
  · rintro (⟨_, ⟨z, rfl⟩, h0, hn⟩ : Cell (orderCones lam) n) hi x hx
    have ho := openCell_eq hC hν hT n ⟨orderCone lam z, ⟨z, rfl⟩, h0, hn⟩
    have hx' : x ∈ {x : T | x.1 ∈ orderCone lam z} := ho.le hx
    have hgx : g • x ∈ {x : T | x.1 ∈ orderCone lam z} :=
      ho.le (hi.le (smul_mem_smul_set hx))
    have h1 : g • x.1 ∈ orderCone lam x.1 := by
      rw [orderCone_eq_of_mem hx']
      exact hgx
    exact Subtype.ext (smul_eq_of_mem hlam hsep h1)

end Complex

end TopComb.OrderCone
