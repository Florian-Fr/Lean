module

public import TopComb.CoxeterCatalan.Lattice
public import TopComb.CohenMacaulay.Shellable
public import TopComb.Shelling.LexPoset
public import PaperLib.Order.Interval.ShellablePoset
public import TopComb.Shelling.PosetLabeling

/-!
# The lattice of the noncrossing partitions of a finite reflection group is shellable

Let `c` be the Coxeter element of the simple list `α₁, …, αₙ`, and let `β₀, β₁, …` be the sequence
of the vectors `r₁ ⋯ rₖ αₖ₊₁`, where the simple reflections `r₁, …, rₙ, r₁, …` are repeated
cyclically. Every positive root is in this sequence. The *root index* of a positive root is its
first position. For the bipartite Coxeter elements this is the order of the positive roots used by
C. A. Athanasiadis, T. Brady and C. Watt.

* `TopComb.CoxeterCatalan.rootIndex`: the index of a positive root.
* `TopComb.CoxeterCatalan.IsSimpleList.coxForm_nonpos_of_rootIndex_le`: if `v` is before `w` in the
  order of the indices, then `E v w ≤ 0`, where `E` is the bilinear form of `c`.
* `TopComb.CoxeterCatalan.NC.rootLabel`: the label of a covering relation `a ⋖ a r`, where `r` is
  the reflection at the positive root `v`, is the index of `v`.
* `TopComb.CoxeterCatalan.IsSimpleList.isELLabeling_rootLabel`: **this is an EL-labeling of the
  poset of the noncrossing partitions** (C. A. Athanasiadis, T. Brady and C. Watt, for bipartite
  Coxeter elements).
* `TopComb.CoxeterCatalan.IsCoxeterElement.isShellable_orderComplex`,
  `TopComb.CoxeterCatalan.IsCoxeterElement.isHomotopyCohenMacaulay_orderComplex`,
  `TopComb.CoxeterCatalan.IsCoxeterElement.nonempty_homotopyEquiv_sphereWedge`: the proper part of
  the poset is shellable, homotopy Cohen–Macaulay, and homotopy equivalent to a wedge of spheres of
  dimension `n - 2`, where `n` is the rank. The number of the spheres is the absolute value of the
  Möbius number.

The increasing chain of an interval begins with the root of least index in the moved space. That no
other chain has increasing labels follows from the signs of `E`.

## References

* C. A. Athanasiadis, T. Brady and C. Watt, *Shellability of noncrossing partition lattices*, Proc.
  Amer. Math. Soc. 135 (2007), 939–949.
-/

@[expose] public section

open Module Submodule Set
open scoped RealInnerProductSpace NNReal ContinuousMap

namespace TopComb.CoxeterCatalan

open AffineArrangement AcyclicCat ArrowChain CategoryTheory
open TauCeti.AbstractSimplicialComplex hiding mem_bot

universe u₁

variable {V : Type u₁} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {W : Subgroup (V ≃ₗᵢ[ℝ] V)} {l m : List V} {x α u v w y : V}

/-! ### The order of the positive roots -/

/-- The vector `v` is the vector number `k` of the sequence `α₁, r₁ α₂, r₁ r₂ α₃, …` of the list
`l`, which is repeated cyclically. -/
def IsRootAt : ℕ → List V → V → Prop
  | _, [], _ => False
  | 0, α :: _, v => v = α
  | k + 1, α :: l, v => IsRootAt k (l ++ [α]) (vrefl α v)

open Classical in
/-- **The index of a positive root** with respect to a list of simple roots: the first position in
the sequence `α₁, r₁ α₂, r₁ r₂ α₃, …`. -/
noncomputable def rootIndex (l : List V) (v : V) : ℕ := sInf {k | IsRootAt k l v}

theorem rootIndex_head (α : V) (l : List V) : rootIndex (α :: l) α = 0 :=
  Nat.sInf_eq_zero.2 (Or.inl rfl)

namespace IsSimpleList

variable [FiniteDimensional ℝ V] [Finite W]

/-- Every positive root is in the sequence. -/
theorem exists_isRootAt (h : IsSimpleList W x l) (hx : ∀ v ∈ roots W, ⟪v, x⟫ ≠ 0)
    (hv : v ∈ roots W) (hvl : v ∈ posCone l) : ∃ k, IsRootAt k l v := by
  refine h.rotation_induction (P := fun l v => v ∈ roots W → ∃ k, IsRootAt k l v) ?_ ?_ hvl
    (ne_zero_of_mem_roots hv) hv
  · intro α l v h hvl _ h₁ hv
    refine ⟨0, ?_⟩
    by_contra hne
    exact h₁.not_ge (h.coxForm_head_nonpos hx hv hvl hne)
  · intro α l v h _ _ _ _ ih hv
    obtain ⟨k, hk⟩ := ih (apply_mem_roots (h.mem_roots α List.mem_cons_self).2 hv)
    exact ⟨k + 1, hk⟩

theorem isRootAt_rootIndex (h : IsSimpleList W x l) (hx : ∀ v ∈ roots W, ⟪v, x⟫ ≠ 0)
    (hv : v ∈ roots W) (hvl : v ∈ posCone l) : IsRootAt (rootIndex l v) l v :=
  Nat.sInf_mem (s := {k | IsRootAt k l v}) (h.exists_isRootAt hx hv hvl)

theorem rootIndex_rotate (h : IsSimpleList W x (α :: l)) (hx : ∀ v ∈ roots W, ⟪v, x⟫ ≠ 0)
    (hv : v ∈ roots W) (hvl : v ∈ posCone (α :: l)) (hne : v ≠ α) :
    rootIndex (α :: l) v = rootIndex (l ++ [α]) (vrefl α v) + 1 := by
  have hvr := apply_mem_roots (h.mem_roots α List.mem_cons_self).2 hv
  have hvl' : vrefl α v ∈ posCone (l ++ [α]) := by
    rw [posCone_rotate]
    exact h.vrefl_mem_posCone hx hv hvl hne
  refine le_antisymm (Nat.sInf_le (h.rotate.isRootAt_rootIndex hx hvr hvl')) ?_
  have h₁ := h.isRootAt_rootIndex hx hv hvl
  cases hk : rootIndex (α :: l) v with
  | zero =>
    rw [hk] at h₁
    exact (hne h₁).elim
  | succ k =>
    rw [hk] at h₁
    exact Nat.succ_le_succ (Nat.sInf_le h₁)

/-- **The order of the positive roots and the form**: if the index of `v` is not greater than the
index of `w ≠ v`, then `E v w ≤ 0`. -/
theorem coxForm_nonpos_of_rootIndex_le (h : IsSimpleList W x l) (hx : ∀ v ∈ roots W, ⟪v, x⟫ ≠ 0)
    (hv : v ∈ roots W) (hvl : v ∈ posCone l) (hw : w ∈ roots W) (hwl : w ∈ posCone l)
    (hvw : v ≠ w) (hi : rootIndex l v ≤ rootIndex l w) : coxForm (coxElt l) v w ≤ 0 := by
  induction hk : rootIndex l v generalizing l v w with
  | zero =>
    have h₁ := h.isRootAt_rootIndex hx hv hvl
    rw [hk] at h₁
    cases l with
    | nil => exact h₁.elim
    | cons α l =>
      obtain rfl : v = α := h₁
      exact h.coxForm_head_nonpos hx hw hwl hvw.symm
  | succ k ih =>
    cases l with
    | nil => exact (ne_zero_of_mem_roots hv (posCone_nil hvl)).elim
    | cons α l =>
      have hvα : v ≠ α := by
        rintro rfl
        rw [rootIndex_head] at hk
        omega
      have hwα : w ≠ α := by
        rintro rfl
        rw [rootIndex_head] at hi
        omega
      have hαr := (h.mem_roots α List.mem_cons_self).2
      rw [h.rootIndex_rotate hx hv hvl hvα] at hi hk
      rw [h.rootIndex_rotate hx hw hwl hwα] at hi
      rw [← h.coxForm_rotate (posCone_le_span hvl) (posCone_le_span hwl)]
      exact ih h.rotate (apply_mem_roots hαr hv)
        (posCone_rotate α l ▸ h.vrefl_mem_posCone hx hv hvl hvα) (apply_mem_roots hαr hw)
        (posCone_rotate α l ▸ h.vrefl_mem_posCone hx hw hwl hwα)
        (fun e => hvw ((vrefl α).injective e)) (by omega) (by omega)

/-- Different positive roots have different indices. -/
theorem rootIndex_injOn (h : IsSimpleList W x l) (hx : ∀ v ∈ roots W, ⟪v, x⟫ ≠ 0)
    (hv : v ∈ roots W) (hvl : v ∈ posCone l) (hw : w ∈ roots W) (hwl : w ∈ posCone l)
    (e : rootIndex l v = rootIndex l w) : v = w := by
  induction hk : rootIndex l v generalizing l v w with
  | zero =>
    have h₁ := h.isRootAt_rootIndex hx hv hvl
    have h₂ := h.isRootAt_rootIndex hx hw hwl
    rw [hk] at h₁
    rw [← e, hk] at h₂
    cases l with
    | nil => exact h₁.elim
    | cons α l => exact Eq.trans (b := α) h₁ (Eq.symm h₂)
  | succ k ih =>
    cases l with
    | nil => exact (ne_zero_of_mem_roots hv (posCone_nil hvl)).elim
    | cons α l =>
      have hvα : v ≠ α := by
        rintro rfl
        rw [rootIndex_head] at hk
        omega
      have hwα : w ≠ α := by
        rintro rfl
        rw [rootIndex_head] at e
        omega
      have hαr := (h.mem_roots α List.mem_cons_self).2
      rw [h.rootIndex_rotate hx hv hvl hvα] at e hk
      rw [h.rootIndex_rotate hx hw hwl hwα] at e
      exact (vrefl α).injective (ih h.rotate (apply_mem_roots hαr hv)
        (posCone_rotate α l ▸ h.vrefl_mem_posCone hx hv hvl hvα) (apply_mem_roots hαr hw)
        (posCone_rotate α l ▸ h.vrefl_mem_posCone hx hw hwl hwα) (by omega) (by omega))

end IsSimpleList

/-! ### Factorizations with increasing indices -/

/-- Let `m` be a list of nonzero vectors of `M(c)` such that `E w v = 0` and `E v w ≤ 0` if `v` is
before `w`. A vector `u` in the span of `m` with `E u v ≤ 0` for all `v` in `m` is a combination of
`m` with nonpositive coefficients. -/
theorem neg_mem_posCone_of_coxForm_nonpos {c : V ≃ₗᵢ[ℝ] V} (hm : ∀ v ∈ m, v ∈ movedSpace c)
    (h0 : ∀ v ∈ m, v ≠ 0)
    (hp : m.Pairwise fun v w => coxForm c w v = 0 ∧ coxForm c v w ≤ 0)
    (hu : u ∈ span ℝ {v | v ∈ m}) (h : ∀ v ∈ m, coxForm c u v ≤ 0) : -u ∈ posCone m := by
  induction m generalizing u with
  | nil =>
    have : {v : V | v ∈ ([] : List V)} = ∅ := by
      ext
      simp
    rw [this, span_empty, mem_bot] at hu
    rw [hu, neg_zero]
    exact zero_mem _
  | cons β m ih =>
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.1 hp
    obtain ⟨a, y, hy, rfl⟩ := mem_span_cons.1 hu
    have hβ := hm β List.mem_cons_self
    have hβ0 := h0 β List.mem_cons_self
    have hy0 : coxForm c y β = 0 := by
      have h₃ : span ℝ {v | v ∈ m} ≤ LinearMap.ker (coxFormLeft c β) :=
        span_le.2 fun v hv => (h₁ v hv).1
      exact h₃ hy
    have ha : a ≤ 0 := by
      have h₃ := h β List.mem_cons_self
      rw [coxForm_add_left, coxForm_smul_left, hy0, add_zero, coxForm_self hβ] at h₃
      by_contra! h₄
      have := mul_pos h₄ (half_pos (real_inner_self_pos.2 hβ0))
      linarith
    have h₃ := ih (fun v hv => hm v (List.mem_cons_of_mem _ hv))
      (fun v hv => h0 v (List.mem_cons_of_mem _ hv)) h₂ hy fun v hv => by
        have h₄ := h v (List.mem_cons_of_mem _ hv)
        rw [coxForm_add_left, coxForm_smul_left] at h₄
        have := mul_nonneg_of_nonpos_of_nonpos ha (h₁ v hv).2
        linarith
    exact mem_posCone_cons.2 ⟨-a, by linarith, -y, h₃, by rw [neg_add, neg_smul]⟩

section Factorization

variable [FiniteDimensional ℝ V]

/-- In a factorization of `g ≤ c` with the least number of reflections, `E w v = 0` if `v` is before
`w`. -/
theorem pairwise_coxForm_eq_zero {c : V ≃ₗᵢ[ℝ] V} (h0 : ∀ v ∈ m, v ≠ 0)
    (hm : AbsLE (coxElt m) c) (hr : movedRank (coxElt m) = m.length) :
    m.Pairwise fun v w => coxForm c w v = 0 := by
  induction m generalizing c with
  | nil => exact List.Pairwise.nil
  | cons β m ih =>
    have hi := movedRank_prod_eq_length_iff.1 hr
    have hM : movedSpace (coxElt (β :: m)) = span ℝ {v | v ∈ β :: m} := movedSpace_prod_vrefl hi
    have hβ0 := h0 β List.mem_cons_self
    have hβ : β ∈ movedSpace (coxElt (β :: m)) := hM ▸ subset_span List.mem_cons_self
    have h₁ := movedRank_vrefl_mul hβ0 hβ
    have h₂ := ((absLE_vrefl_iff hβ0).2 hβ).inv_mul
    rw [vrefl_inv] at h₂
    rw [coxElt_cons, vrefl_mul_cancel_left] at h₁ h₂
    rw [← coxElt_cons] at h₁ h₂
    rw [hr, List.length_cons] at h₁
    have hr' : movedRank (coxElt m) = m.length := by omega
    have hM' : movedSpace (coxElt m) = span ℝ {v | v ∈ m} :=
      movedSpace_prod_vrefl (movedRank_prod_eq_length_iff.1 hr')
    refine List.pairwise_cons.2 ⟨fun w hw => ?_,
      ih (fun v hv => h0 v (List.mem_cons_of_mem _ hv)) (h₂.trans hm) hr'⟩
    have hw' : w ∈ movedSpace (coxElt (β :: m)) := hM ▸ subset_span (List.mem_cons_of_mem _ hw)
    rw [← hm.coxForm_eq hw' hβ, ← mem_movedSpace_vrefl_mul_iff hβ0 hβ hw', coxElt_cons,
      vrefl_mul_cancel_left, hM']
    exact subset_span hw

/-- **Uniqueness of the first factor.** Let `c` be the Coxeter element of a simple list, and let `m`
be a list of positive roots with increasing indices such that the product of the reflections is
below `c` and has no shorter factorization. Then the first root of `m` has the least index of all
positive roots in the moved space of the product. -/
theorem IsSimpleList.rootIndex_le_of_pairwise [Finite W] (h : IsSimpleList W x l)
    (hx : ∀ v ∈ roots W, ⟪v, x⟫ ≠ 0) {β : V} (hm : ∀ v ∈ β :: m, v ∈ roots W ∧ v ∈ posCone l)
    (hle : AbsLE (coxElt (β :: m)) (coxElt l))
    (hr : movedRank (coxElt (β :: m)) = (β :: m).length)
    (hi : (β :: m).Pairwise fun v w => rootIndex l v < rootIndex l w) (hu : u ∈ roots W)
    (hul : u ∈ posCone l) (hu' : u ∈ movedSpace (coxElt (β :: m))) :
    rootIndex l β ≤ rootIndex l u := by
  by_contra! hlt
  have h0 : ∀ v ∈ β :: m, v ≠ 0 := fun v hv => ne_zero_of_mem_roots (hm v hv).1
  have hlt' : ∀ v ∈ β :: m, rootIndex l u < rootIndex l v := fun v hv => by
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hlt
    · exact hlt.trans ((List.pairwise_cons.1 hi).1 v hv)
  have hp : (β :: m).Pairwise fun v w =>
      coxForm (coxElt l) w v = 0 ∧ coxForm (coxElt l) v w ≤ 0 :=
    List.Pairwise.imp_of_mem (fun {v w} hv hw h₁ => ⟨h₁.1,
      h.coxForm_nonpos_of_rootIndex_le hx (hm v hv).1 (hm v hv).2 (hm w hw).1 (hm w hw).2
        (fun e => by rw [e] at h₁; exact lt_irrefl _ h₁.2) h₁.2.le⟩)
      ((pairwise_coxForm_eq_zero h0 hle hr).and hi)
  have hM : movedSpace (coxElt (β :: m)) = span ℝ {v | v ∈ β :: m} :=
    movedSpace_prod_vrefl (movedRank_prod_eq_length_iff.1 hr)
  have h₁ := neg_mem_posCone_of_coxForm_nonpos
    (fun v hv => h.mem_movedSpace_of_mem_posCone (hm v hv).2) h0 hp (hM ▸ hu') fun v hv =>
      h.coxForm_nonpos_of_rootIndex_le hx hu hul (hm v hv).1 (hm v hv).2
        (fun e => by have := hlt' v hv; rw [e] at this; exact lt_irrefl _ this) (hlt' v hv).le
  have h₂ := inner_nonneg_of_mem_posCone (x := x) (fun v hv =>
    inner_pos_of_mem_posCone h.pos (hm v hv).2 (h0 v hv)) h₁
  have h₃ := inner_pos_of_mem_posCone h.pos hul (ne_zero_of_mem_roots hu)
  rw [inner_neg_left] at h₂
  linarith

end Factorization

/-! ### The labeling -/

/-- A labeling of a finite poset is an EL-labeling if in every interval `[x, z]` with `x < z` there
is a first step `x ⋖ a` whose label is smaller than those of the other first steps and of the steps
`a ⋖ b ≤ z`, and no chain that begins with another first step has increasing labels. -/
theorem isELLabeling_of_first_step_of_not_isIncreasing {Q : Type*} [PartialOrder Q] [Finite Q]
    {Λ : Type*} [Preorder Λ] {ℓ : Q → Q → Λ}
    (h : ∀ ⦃x z : Q⦄, x < z → ∃ a, x ⋖ a ∧ a ≤ z ∧ (∀ b, a ⋖ b → b ≤ z → ℓ x a < ℓ a b) ∧
      ∀ b (hb : x ⋖ b), b ≤ z → b ≠ a → ℓ x a < ℓ x b ∧
        ∀ d : ArrowChain b z, d.IsSaturated → ¬ IsIncreasing (edgeLabeling ℓ) (covCons hb d)) :
    IsELLabeling (edgeLabeling ℓ) := by
  intro x z m
  induction x using WellFoundedGT.induction with
  | ind x ih =>
    by_cases hxz : x = z
    · subst hxz
      exact ⟨.nil x, ⟨trivial, Subsingleton.elim _ _⟩, List.isChain_nil,
        fun d _ _ hne => (hne d.eq_nil).elim⟩
    obtain ⟨a, hxa, haz, h₁, h₂⟩ := h (lt_of_le_of_ne (leOfHom m) hxz)
    obtain ⟨c, ⟨hc, -⟩, hi, hu⟩ := ih a hxa.lt (homOfLE haz)
    refine ⟨covCons hxa c, ⟨(isSaturated_covCons _ _).mpr hc, Subsingleton.elim _ _⟩, ?_, ?_⟩
    · rw [IsIncreasing, labels_covCons]
      cases c with
      | nil => exact List.isChain_singleton _
      | cons f hf c =>
        exact List.isChain_cons_cons.mpr
          ⟨h₁ _ ((indecomposable_iff_covBy f).mp hc.1) c.le, hi⟩
    · intro d hd _ hne
      obtain ⟨b, hxb, d, rfl, hd'⟩ := exists_eq_covCons hd hxz
      by_cases hba : b = a
      · subst hba
        obtain ⟨h₃, h₄⟩ := hu d hd' (Subsingleton.elim _ _) fun e => hne (by rw [e])
        refine ⟨fun h₅ => h₃ ?_, ?_⟩
        · rw [IsIncreasing, labels_covCons] at h₅
          exact h₅.tail
        · rw [labels_covCons, labels_covCons, lexPrec_cons_cons]
          exact Or.inr ⟨rfl, h₄⟩
      · obtain ⟨h₃, h₄⟩ := h₂ b hxb d.le hba
        refine ⟨h₄ d hd', ?_⟩
        rw [labels_covCons, labels_covCons, lexPrec_cons_cons]
        exact Or.inl h₃

namespace NC

variable [FiniteDimensional ℝ V] {c : W} {a b : NC W c}

open Classical in
/-- **The label of a covering relation** `a ⋖ b` of noncrossing partitions: the index of the
positive root `v` such that `b` is the product of `a` with the reflection at `v`. -/
noncomputable def rootLabel (l : List V) (a b : NC W c) : ℕ :=
  if h : ∃ v ∈ roots W, v ∈ posCone l ∧ b.1 = a.1 * vrefl v then rootIndex l h.choose else 0

end NC

namespace IsSimpleList

variable [FiniteDimensional ℝ V] {c : W} {a b : NC W c}

omit [FiniteDimensional ℝ V] in
/-- A positive root is determined by its reflection. -/
theorem eq_of_vrefl_eq (h : IsSimpleList W x l) (hv : v ∈ roots W) (hvl : v ∈ posCone l)
    (hw : w ∈ roots W) (hwl : w ∈ posCone l) (e : vrefl v = vrefl w) : v = w := by
  obtain ⟨a, ha⟩ := exists_eq_smul_of_vrefl_eq (ne_zero_of_mem_roots hv) e
  rcases eq_or_eq_neg_of_smul hv.1 hw.1 ha with h₁ | h₁
  · exact h₁
  · have h₂ := inner_pos_of_mem_posCone h.pos hvl (ne_zero_of_mem_roots hv)
    have h₃ := inner_pos_of_mem_posCone h.pos hwl (ne_zero_of_mem_roots hw)
    rw [h₁, inner_neg_left] at h₂
    linarith

omit [FiniteDimensional ℝ V] in
theorem rootLabel_eq (h : IsSimpleList W x l) (hv : v ∈ roots W) (hvl : v ∈ posCone l)
    (e : b.1 = a.1 * vrefl v) : NC.rootLabel l a b = rootIndex l v := by
  have h₁ : ∃ v ∈ roots W, v ∈ posCone l ∧ b.1 = a.1 * vrefl v := ⟨v, hv, hvl, e⟩
  rw [NC.rootLabel, dite_eq_left h₁]
  obtain ⟨h₂, h₃, h₄⟩ := h₁.choose_spec
  rw [h.eq_of_vrefl_eq h₂ h₃ hv hvl (mul_left_cancel (h₄.symm.trans e))]

variable [Finite W]

/-- The root of a covering relation. -/
theorem exists_root_of_covBy (hW : IsReflectionGroup W) (h : IsSimpleList W x l)
    (hx : ∀ v ∈ roots W, ⟪v, x⟫ ≠ 0) (hl : coxElt l = c.1) (hab : a ⋖ b) :
    ∃ v ∈ roots W, v ∈ posCone l ∧ b.1 = a.1 * vrefl v ∧ NC.rootLabel l a b = rootIndex l v := by
  obtain ⟨h₁, v, hv, h₂⟩ := (NC.covBy_iff_exists_root hW).1 hab
  have hvM : v ∈ movedSpace (coxElt l) := by
    have h₃ := (NC.le_iff.1 h₁).movedSpace_inv_mul_le
    rw [h₂, inv_mul_cancel_left, movedSpace_vrefl (ne_zero_of_mem_roots hv), ← h₂] at h₃
    rw [hl]
    exact b.absLE.movedSpace_le (h₃ (mem_span_singleton_self v))
  rcases lt_or_gt_of_ne (hx v hv) with h₃ | h₃
  · have h₄ : -v ∈ posCone l := (h.mem_posCone_iff (neg_mem_roots hv)).2
      ⟨neg_mem hvM, by rw [inner_neg_left]; linarith⟩
    have h₅ : b.1 = a.1 * vrefl (-v) := by rw [vrefl_neg, h₂]
    exact ⟨-v, neg_mem_roots hv, h₄, h₅, h.rootLabel_eq (neg_mem_roots hv) h₄ h₅⟩
  · have h₄ : v ∈ posCone l := (h.mem_posCone_iff hv).2 ⟨hvM, h₃⟩
    exact ⟨v, hv, h₄, h₂, h.rootLabel_eq hv h₄ h₂⟩

/-- The roots of a saturated chain. -/
theorem exists_list_of_isSaturated (hW : IsReflectionGroup W) (h : IsSimpleList W x l)
    (hx : ∀ v ∈ roots W, ⟪v, x⟫ ≠ 0) (hl : coxElt l = c.1) {d : ArrowChain a b}
    (hd : d.IsSaturated) : ∃ m : List V, (∀ v ∈ m, v ∈ roots W ∧ v ∈ posCone l) ∧
      b.1 = a.1 * coxElt m ∧ d.labels (edgeLabeling (NC.rootLabel l)) = m.map (rootIndex l) ∧
        movedRank b.1 = movedRank a.1 + m.length := by
  induction d with
  | nil => exact ⟨[], by simp, by simp [coxElt], rfl, rfl⟩
  | @cons a a' b f hf d ih =>
    have hcov := (indecomposable_iff_covBy f).1 hd.1
    obtain ⟨m, h₁, h₂, h₃, h₄⟩ := ih hd.2
    obtain ⟨v, hv, hvl, h₅, h₆⟩ := h.exists_root_of_covBy hW hx hl hcov
    refine ⟨v :: m, fun w hw => ?_, ?_, ?_, ?_⟩
    · rcases List.mem_cons.1 hw with rfl | hw
      · exact ⟨hv, hvl⟩
      · exact h₁ w hw
    · rw [h₂, h₅, coxElt_cons, mul_assoc]
    · rw [labels_cons, h₃, edgeLabeling_apply, h₆, List.map_cons]
    · rw [h₄, ((NC.covBy_iff hW).1 hcov).2, List.length_cons]
      omega

/-- **The poset of the noncrossing partitions is EL-shellable** (C. A. Athanasiadis, T. Brady and C.
Watt, *Shellability of noncrossing partition lattices*, 2007): the labeling of the covering
relations by the indices of the roots is an EL-labeling. -/
theorem isELLabeling_rootLabel (hW : IsReflectionGroup W) (h : IsSimpleList W x l)
    (hx : ∀ v ∈ roots W, ⟪v, x⟫ ≠ 0) (hl : coxElt l = c.1) :
    IsELLabeling (edgeLabeling (NC.rootLabel (c := c) l)) := by
  classical
  refine isELLabeling_of_first_step_of_not_isIncreasing fun a z haz => ?_
  set g := a.1⁻¹ * z.1
  have hgW : g ∈ W := W.mul_mem (W.inv_mem a.2.1) z.2.1
  have hgc : AbsLE g (coxElt l) := by
    rw [hl]
    exact ((NC.le_iff.1 haz.le).inv_mul_mono z.absLE).trans a.absLE.inv_mul
  -- the positive root of least index in the moved space
  have hfin : ({v | v ∈ roots W ∧ v ∈ posCone l ∧ v ∈ movedSpace g}).Finite :=
    (finite_roots (W := W)).subset fun v hv => hv.1
  obtain ⟨δ, ⟨hδ, hδl, hδg⟩, hmin⟩ := hfin.exists_minimalFor (rootIndex l) _ (by
    obtain ⟨v, hv, hvg⟩ := hW.exists_mem_roots_movedSpace hgW fun h₁ =>
      haz.ne (Subtype.ext (inv_mul_eq_one.1 h₁))
    rcases lt_or_gt_of_ne (hx v hv) with h₃ | h₃
    · exact ⟨-v, neg_mem_roots hv, (h.mem_posCone_iff (neg_mem_roots hv)).2
        ⟨neg_mem (hgc.movedSpace_le hvg), by rw [inner_neg_left]; linarith⟩, neg_mem hvg⟩
    · exact ⟨v, hv, (h.mem_posCone_iff hv).2 ⟨hgc.movedSpace_le hvg, h₃⟩, hvg⟩)
  have hmin' : ∀ v ∈ roots W, v ∈ posCone l → v ∈ movedSpace g → rootIndex l δ ≤ rootIndex l v :=
    fun v h₁ h₂ h₃ => by
      by_contra! h₄
      exact h₄.not_ge (hmin ⟨h₁, h₂, h₃⟩ h₄.le)
  have hlt : ∀ v ∈ roots W, v ∈ posCone l → v ∈ movedSpace g → v ≠ δ →
      rootIndex l δ < rootIndex l v := fun v h₁ h₂ h₃ h₄ =>
    lt_of_le_of_ne (hmin' v h₁ h₂ h₃) fun e => h₄ (h.rootIndex_injOn hx hδ hδl h₁ h₂ e).symm
  obtain ⟨d, hd, hd₁, hd₂, hd₃⟩ := NC.exists_mul_vrefl haz.le hδ hδg
  have hcov : a ⋖ d := (NC.covBy_iff hW).2 ⟨hd₁, hd₃⟩
  have hlabel := h.rootLabel_eq hδ hδl hd
  have hδ0 := ne_zero_of_mem_roots hδ
  refine ⟨d, hcov, hd₂, fun b hb hbz => ?_, fun b hb hbz hbd => ?_⟩
  · obtain ⟨v, hv, hvl, h₁, h₂⟩ := h.exists_root_of_covBy hW hx hl hb
    rw [hlabel, h₂]
    -- the next root is in the moved space of the product of the reflection at `δ` with `g`
    have h₃ : v ∈ movedSpace (vrefl δ * g) := by
      have h₄ := ((NC.le_iff.1 hb.le).inv_mul_mono (NC.le_iff.1 hbz)).movedSpace_le
      rw [h₁, inv_mul_cancel_left, movedSpace_vrefl (ne_zero_of_mem_roots hv), hd, mul_inv_rev,
        vrefl_inv, mul_assoc] at h₄
      exact h₄ (mem_span_singleton_self v)
    have hδg' := (absLE_vrefl_iff hδ0).2 hδg
    have h₅ := hδg'.movedSpace_inv_mul_le
    rw [vrefl_inv] at h₅
    refine hlt v hv hvl (h₅ h₃) ?_
    rintro rfl
    have h₆ := hδg'.disjoint
    rw [vrefl_inv, movedSpace_vrefl hδ0] at h₆
    exact hδ0 (disjoint_def.1 h₆ v (mem_span_singleton_self v) h₃)
  · obtain ⟨v, hv, hvl, h₁, h₂⟩ := h.exists_root_of_covBy hW hx hl hb
    have hvg : v ∈ movedSpace g := by
      have h₄ := ((NC.le_iff.1 hb.le).inv_mul_mono (NC.le_iff.1 hbz)).movedSpace_le
      rw [h₁, inv_mul_cancel_left, movedSpace_vrefl (ne_zero_of_mem_roots hv)] at h₄
      exact h₄ (mem_span_singleton_self v)
    have hvδ : v ≠ δ := by
      rintro rfl
      exact hbd (Subtype.ext (h₁.trans hd.symm))
    have hlt' := hlt v hv hvl hvg hvδ
    rw [hlabel, h₂]
    refine ⟨hlt', fun e he hi => ?_⟩
    obtain ⟨m, h₃, h₄, h₅, h₆⟩ := h.exists_list_of_isSaturated hW hx hl he
    have h₇ : g = coxElt (v :: m) := by
      rw [coxElt_cons]
      change a.1⁻¹ * z.1 = _
      rw [h₄, h₁, mul_assoc, inv_mul_cancel_left]
    have h₈ : movedRank (coxElt (v :: m)) = (v :: m).length := by
      have h₉ : movedRank a.1 + movedRank g = movedRank z.1 := NC.le_iff.1 haz.le
      have h₁₀ := ((NC.covBy_iff hW).1 hb).2
      rw [← h₇, List.length_cons]
      omega
    rw [IsIncreasing, labels_covCons, h₅, h₂, ← List.map_cons, List.isChain_iff_pairwise,
      List.pairwise_map] at hi
    refine hlt'.not_ge (h.rootIndex_le_of_pairwise hx (fun w hw => ?_) (h₇ ▸ hgc) h₈ hi hδ hδl
      (h₇ ▸ hδg))
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ⟨hv, hvl⟩
    · exact h₃ w hw

/-- All maximal chains have the same length, the rank. -/
theorem length_of_isSaturated (hW : IsReflectionGroup W) (h : IsSimpleList W x l)
    (hx : ∀ v ∈ roots W, ⟪v, x⟫ ≠ 0) (hl : coxElt l = c.1) {d : ArrowChain a b}
    (hd : d.IsSaturated) : movedRank b.1 = movedRank a.1 + d.length := by
  obtain ⟨m, -, -, h₁, h₂⟩ := h.exists_list_of_isSaturated hW hx hl hd
  have h₃ := congrArg List.length h₁
  rw [length_labels, List.length_map] at h₃
  rw [h₂, h₃]

end IsSimpleList

/-! ### The order complex of the proper part -/

namespace IsCoxeterElement

variable [FiniteDimensional ℝ V] [Finite W] {c : W}

theorem nonempty_properPart (hW : IsReflectionGroup W) (hr : 2 ≤ movedRank c.1) :
    Nonempty {a : NC W c // a ≠ ⊥ ∧ a ≠ ⊤} := by
  have h0 : (⊥ : NC W c) ≠ ⊤ := fun e => by
    have h₁ := congrArg (fun a : NC W c => movedRank a.1) e
    simp only [NC.val_bot, NC.val_top, movedRank_one] at h₁
    omega
  by_contra hE
  have hcov : (⊥ : NC W c) ⋖ ⊤ :=
    ⟨bot_lt_iff_ne_bot.2 h0.symm, fun a h₁ h₂ => hE ⟨⟨a, h₁.ne', h₂.ne⟩⟩⟩
  have := ((NC.covBy_iff hW).1 hcov).2
  rw [NC.val_bot, NC.val_top, movedRank_one] at this
  omega

/-- **The proper part of the lattice of the noncrossing partitions is shellable** of dimension
`n - 2`, where `n = d + 2` is the dimension of the span of the roots. (C. A. Athanasiadis, T. Brady
and C. Watt, *Shellability of noncrossing partition lattices*, 2007.) -/
theorem isShellable_orderComplex (hW : IsReflectionGroup W) (hc : IsCoxeterElement W c.1) {d : ℕ}
    (hd : movedRank c.1 = d + 2) : (orderComplex {a : NC W c //
      a ≠ ⊥ ∧ a ≠ ⊤}).toPreAbstractSimplicialComplex.IsShellable d := by
  have := nonempty_properPart hW (c := c) (by omega)
  obtain ⟨x, l, hx, h, -, hl⟩ := hc
  refine isShellable_iff_isNonpureShellable.2 ⟨isNonpureShellable_orderComplex_of_hasImprovements
    exists_eq_subtype_iff (h.isELLabeling_rootLabel hW hx hl).hasImprovements, ?_⟩
  let _ := NC.gradeOrder (c := c) hW
  have h₀ := Order.isPure_orderComplex_Ioo (⊥ : NC W c) ⊤
  have h₁ : grade ℕ (⊥ : NC W c) = 0 := movedRank_one
  have h₂ : grade ℕ (⊤ : NC W c) = d + 2 := hd
  have h₃ : Set.Ioo (⊥ : NC W c) ⊤ = {a | a ≠ ⊥ ∧ a ≠ ⊤} := by
    ext a
    exact and_congr bot_lt_iff_ne_bot lt_top_iff_ne_top
  rw [h₁, h₂, h₃] at h₀
  exact h₀

open Classical in
/-- The proper part of the lattice of the noncrossing partitions is homotopy Cohen–Macaulay. -/
theorem isHomotopyCohenMacaulay_orderComplex (hW : IsReflectionGroup W)
    (hc : IsCoxeterElement W c.1) (hr : 2 ≤ movedRank c.1) :
    IsHomotopyCohenMacaulay (orderComplex {a : NC W c //
      a ≠ ⊥ ∧ a ≠ ⊤}).toPreAbstractSimplicialComplex :=
  isHomotopyCohenMacaulay_of_isShellable
    (hc.isShellable_orderComplex hW (Nat.sub_add_cancel hr).symm)

/-- **The homotopy type of the lattice of the noncrossing partitions.** Let `n ≥ 2` be the dimension
of the span of the roots. The order complex of the proper part of the lattice of the noncrossing
partitions is homotopy equivalent to a wedge of spheres of dimension `n - 2`, and the number of the
spheres is the absolute value of the Möbius number `μ 1 c`. -/
theorem nonempty_homotopyEquiv_sphereWedge (hW : IsReflectionGroup W) (hc : IsCoxeterElement W c.1)
    (hr : 2 ≤ movedRank c.1) [LocallyFiniteOrder (NC W c)] [DecidableEq (NC W c)] :
    Nonempty (Nerve.Poly (orderComplex {a : NC W c //
      a ≠ ⊥ ∧ a ≠ ⊤}).toPreAbstractSimplicialComplex ≃ₕ
        TopCat.sphereWedge.{u₁} fun _ : ULift.{u₁}
          (Fin (IncidenceAlgebra.mu ℤ (⊥ : NC W c) ⊤).natAbs) => movedRank c.1 - 2) := by
  classical
  have hne := nonempty_properPart hW hr
  obtain ⟨x, l, hx, hs, -, hl⟩ := hc
  have h := (hs.isELLabeling_rootLabel (c := c) hW hx hl).hasImprovements
  have hlen (d : SaturatedChain (⊥ : NC W c) ⊤) : d.1.length = movedRank c.1 := by
    have := hs.length_of_isSaturated hW hx hl d.2
    rw [NC.val_bot, NC.val_top, movedRank_one] at this
    omega
  have hf : Finite (SaturatedChain (⊥ : NC W c) ⊤) := by
    obtain ⟨m, e, -⟩ := exists_equiv_fin_lexPrec
      fun d : SaturatedChain (⊥ : NC W c) ⊤ => d.1.labels (edgeLabeling (NC.rootLabel l))
    exact .of_equiv _ e
  let I := {d : SaturatedChain (⊥ : NC W c) ⊤ // IsMediocre (edgeLabeling (NC.rootLabel l)) d.1}
  have : Fintype I := Fintype.ofFinite I
  have hmu : (IncidenceAlgebra.mu ℤ (⊥ : NC W c) ⊤) = ∑ᶠ d : I, (-1 : ℤ) ^ d.1.1.length :=
    mu_bot_top_eq_finsum_mediocre (let ⟨x⟩ := hne; ⟨x.1, x.2⟩) h
  simp only [hlen, finsum_eq_sum_of_fintype, Finset.sum_const, nsmul_eq_mul] at hmu
  have hcard : (IncidenceAlgebra.mu ℤ (⊥ : NC W c) ⊤).natAbs = Fintype.card I := by
    rw [hmu, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, mul_one,
      Finset.card_univ, Int.natAbs_natCast]
  obtain ⟨φ⟩ : Nonempty (Nerve.Poly (orderComplex {a : NC W c //
      a ≠ ⊥ ∧ a ≠ ⊤}).toPreAbstractSimplicialComplex ≃ₕ
        TopCat.sphereWedge.{u₁} fun d : I => d.1.1.length - 2) :=
    nonempty_homotopyEquiv_sphereWedge_orderComplex exists_eq_subtype_iff h
  have hd : (fun d : I => d.1.1.length - 2) = fun _ => movedRank c.1 - 2 :=
    funext fun d => by rw [hlen]
  rw [hd] at φ
  rw [hcard]
  let E := (Equiv.ulift.{u₁} (α := Fin (Fintype.card I))).trans (Fintype.equivFin I).symm
  obtain ⟨ψ⟩ := nonempty_sphereWedge_homeomorph E fun _ => movedRank c.1 - 2
  exact ⟨φ.trans ψ.symm.toHomotopyEquiv⟩

end IsCoxeterElement

end TopComb.CoxeterCatalan
