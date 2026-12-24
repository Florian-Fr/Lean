module

public import TopComb.EquivariantRetracts.SimplexExtension
public import TopComb.EquivariantHomotopy.Suspension.DiskPair
public import TopComb.GCW.Whitehead
public import TopComb.TransformationGroups.EquivariantFibration.Basic

/-!
# Strict lifting of disks, and the path fibration of an equivariant map

* `TopComb.HasStrictDiskLifting f q`: a map `D^q → Z` with a lift along `f : Y → Z` on the boundary
  has a lift on `D^q` which extends the given one. For a fibration this is the condition
  `TopComb.HasDiskLifting`, in which the lift is only a lift up to homotopy.
* `TopComb.isDiskPair_simplexFace`: a simplex with its boundary is homeomorphic to a disk with its
  boundary sphere.
* `TopComb.pathEnd f`: the `G`-fibration `{(y, w) | w(0) = f(y)} → Z`, `(y, w) ↦ w(1)`, which
  replaces a `G`-map `f : Y → Z`; it has an equivariant lifting function
  (`TopComb.exists_liftingFunction_pathEnd`).
* `TopComb.HasDiskLifting.hasStrictDiskLifting_pathEnd`: if the map of `K`-fixed points induced by
  `f` has the disk lifting property, then the map of `K`-fixed points induced by the fibration has
  the strict one.
-/

@[expose] public section

noncomputable section

open Set Topology Metric unitInterval

namespace TopComb

/-! ### Strict lifting of disks -/

section Strict

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

/-- **The strict disk lifting property** of `f : Y → Z` in dimension `q`: for `a : S^{q-1} → Y` and
`b : Dᵠ → Z` with `b = f ∘ a` on `S^{q-1}` there is `a' : Dᵠ → Y` which extends `a` and satisfies
`f ∘ a' = b`. -/
def HasStrictDiskLifting (f : C(Y, Z)) (q : ℕ) : Prop :=
  ∀ (a : C(CubeDisk.boundary q, Y)) (b : C(CubeDisk q, Z)),
    (∀ x : CubeDisk.boundary q, b x = f (a x)) →
    ∃ a' : C(CubeDisk q, Y), (∀ x : CubeDisk.boundary q, a' x = a x) ∧ ∀ x, f (a' x) = b x

/-- The strict disk lifting property for a pair homeomorphic to `(Dⁿ, S^{n-1})`. -/
theorem HasStrictDiskLifting.exists_lift_pair {f : C(Y, Z)} {n : ℕ}
    (hf : HasStrictDiskLifting f n) {P : Type*} [TopologicalSpace P] {B : Set P}
    (hP : IsDiskPair B n) (a : C(B, Y)) (b : C(P, Z)) (hab : ∀ x : B, b x = f (a x)) :
    ∃ a' : C(P, Y), (∀ x : B, a' x = a x) ∧ ∀ x, f (a' x) = b x := by
  obtain ⟨e, he⟩ := hP
  have hmem : ∀ x : CubeDisk.boundary n, e.symm x ∈ B := fun x ↦ by
    rw [← he, e.apply_symm_apply]
    exact x.2
  obtain ⟨a', ha', hL⟩ := hf ⟨fun x ↦ a ⟨e.symm x, hmem x⟩, by fun_prop⟩
    (b.comp (e.symm : C(CubeDisk n, P))) (fun x ↦ hab ⟨e.symm x, hmem x⟩)
  refine ⟨a'.comp (e : C(_, _)), fun x ↦ ?_, fun x ↦ (hL (e x)).trans ?_⟩
  · refine (ha' ⟨e x, (he x).2 x.2⟩).trans (congrArg a (Subtype.ext (e.symm_apply_apply x)))
  · exact congrArg b (e.symm_apply_apply x)

end Strict

/-! ### Simplices -/

section Simplex

variable {ι : Type*}

/-- A simplex with `n + 1` vertices is homeomorphic to `Dⁿ`, with its boundary corresponding to
`S^{n-1}`. -/
theorem isDiskPair_simplexFace {n : ℕ} {τ : Finset ι} (hτ : τ.card = n + 1) :
    IsDiskPair {w : simplexFace τ | ∃ i ∈ τ, (w : ι → ℝ) i = 0} n := by
  classical
  let e : Fin (n + 1) ≃ τ := (Fintype.equivFinOfCardEq (by simpa using hτ)).symm
  -- the projection onto the coordinate simplex and its inverse
  let p : (ι → ℝ) → Fin n → ℝ := fun w j ↦ w (e j.succ)
  have hp : Continuous p := continuous_pi fun j ↦ continuous_apply _
  let q : (Fin n → ℝ) → Fin (n + 1) → ℝ := fun x ↦ Fin.cons (1 - ∑ j, x j) x
  have hq0 : ∀ x, q x 0 = 1 - ∑ j, x j := fun _ ↦ rfl
  have hqs : ∀ x j, q x (Fin.succ j) = x j := fun _ _ ↦ rfl
  have hq : Continuous q := continuous_pi fun m ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) m
    · simp only [hq0]
      fun_prop
    · simp only [hqs]
      fun_prop
  let s : (Fin n → ℝ) → ι → ℝ := fun x i ↦ if h : i ∈ τ then q x (e.symm ⟨i, h⟩) else 0
  have hs : Continuous s := by
    refine continuous_pi fun i ↦ ?_
    by_cases h : i ∈ τ
    · simpa only [s, h, dite_true, Function.comp_def] using (continuous_apply _).comp hq
    · simpa only [s, h, dite_false] using continuous_const
  have hse : ∀ x m, s x (e m) = q x m := fun x m ↦ by simp [s]
  have hsn : ∀ x, ∀ i ∉ τ, s x i = 0 := fun x i hi ↦ dite_eq_right hi
  have hsum : ∀ w : ι → ℝ, ∑ i ∈ τ, w i = w (e 0) + ∑ j, p w j := fun w ↦ by
    rw [← Finset.sum_coe_sort, ← e.sum_comp fun i : τ ↦ w i, Fin.sum_univ_succ]
  have hall : ∀ {P : ι → Prop}, (∀ m, P (e m)) → ∀ i ∈ τ, P i := fun h i hi ↦ by
    obtain ⟨m, hm⟩ := e.surjective ⟨i, hi⟩
    have : i = e m := by rw [hm]
    exact this ▸ h m
  have hps : ∀ x, p (s x) = x := fun x ↦ funext fun j ↦ (hse x _).trans (hqs x j)
  have hq' : ∀ w ∈ simplexFace τ, ∀ m, q (p w) m = w (e m) := fun w hw m ↦ by
    refine Fin.cases ?_ (fun j ↦ hqs _ _) m
    have := hsum w
    rw [hw.2.2] at this
    rw [hq0]
    linarith
  have hsp : ∀ w ∈ simplexFace τ, s (p w) = w := fun w hw ↦ funext fun i ↦ by
    by_cases h : i ∈ τ
    · exact hall (P := fun i ↦ s (p w) i = w i) (fun m ↦ (hse _ _).trans (hq' w hw m)) i h
    · rw [hsn _ i h, hw.2.1 i h]
  have hqm : ∀ x, x ∈ TauCeti.coordinateSimplex (Fin n) ↔ ∀ m, 0 ≤ q x m := fun x ↦ by
    rw [TauCeti.mem_coordinateSimplex, Fin.forall_fin_succ, hq0, sub_nonneg, and_comm]
    rfl
  have hsmem : ∀ x ∈ TauCeti.coordinateSimplex (Fin n), s x ∈ simplexFace τ := by
    intro x hx
    refine ⟨fun i ↦ ?_, hsn x, ?_⟩
    · by_cases h : i ∈ τ
      · exact hall (P := fun i ↦ 0 ≤ s x i) (fun m ↦ (hse x m).symm ▸ (hqm x).1 hx m) i h
      · exact (hsn x i h).ge
    · rw [hsum, hps, hse, hq0]
      ring
  have hpmem : ∀ w ∈ simplexFace τ, p w ∈ TauCeti.coordinateSimplex (Fin n) := fun w hw ↦
    (hqm _).2 fun m ↦ (hq' w hw m).symm ▸ hw.1 _
  have hfr : ∀ w ∈ simplexFace τ,
      p w ∈ frontier (TauCeti.coordinateSimplex (Fin n)) ↔ ∃ i ∈ τ, w i = 0 := fun w hw ↦ by
    have h1 : (∃ i ∈ τ, w i = 0) ↔ ∃ m, q (p w) m = 0 := by
      constructor
      · rintro ⟨i, hi, h⟩
        obtain ⟨m, hm⟩ := e.surjective ⟨i, hi⟩
        exact ⟨m, by rw [hq' w hw, hm]; exact h⟩
      · rintro ⟨m, h⟩
        exact ⟨e m, (e m).2, by rw [← hq' w hw, h]⟩
    rw [h1, TauCeti.mem_frontier_coordinateSimplex, Fin.exists_fin_succ, hq0, sub_eq_zero]
    have h2 := (TauCeti.mem_coordinateSimplex _ _).1 (hpmem w hw)
    constructor
    · rintro ⟨-, ⟨j, hj⟩ | h⟩
      · exact Or.inr ⟨j, hj⟩
      · exact Or.inl h.symm
    · rintro (h | ⟨j, hj⟩)
      · exact ⟨h2, Or.inr h.symm⟩
      · exact ⟨h2, Or.inl ⟨j, hj⟩⟩
  have hcl : IsClosed (TauCeti.coordinateSimplex (Fin n)) := by
    have : TauCeti.coordinateSimplex (Fin n) = ⋂ m, {x | 0 ≤ q x m} := by
      ext x
      simp [hqm]
    rw [this]
    exact isClosed_iInter fun m ↦ isClosed_le continuous_const ((continuous_apply m).comp hq)
  obtain ⟨H, -, hH, hHf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (TauCeti.convex_coordinateSimplex (Fin n)) (TauCeti.nonempty_interior_coordinateSimplex (Fin n))
    (TauCeti.isCompact_coordinateSimplex (Fin n)).isBounded
  rw [hcl.closure_eq] at hH
  refine ⟨{ toFun := fun w ↦ ⟨H (p w), hH ▸ mem_image_of_mem H (hpmem w w.2)⟩
            invFun := fun y ↦ ⟨s (H.symm y), hsmem _ (by
              obtain ⟨x, hx, h⟩ := hH.ge y.2
              rw [← h, H.symm_apply_apply]
              exact hx)⟩
            left_inv := fun w ↦ Subtype.ext (by simp [hsp w w.2])
            right_inv := fun y ↦ Subtype.ext (by simp [hps])
            continuous_toFun := by fun_prop
            continuous_invFun := by fun_prop }, fun w ↦ ?_⟩
  refine Iff.trans ?_ (hfr w w.2)
  change ‖H (p w)‖ = 1 ↔ _
  rw [← mem_sphere_zero_iff_norm, ← hHf]
  exact H.injective.mem_set_image

end Simplex

/-! ### The path fibration of an equivariant map -/

section PathFibration

variable {G : Type*} [Group G] {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
  [MulAction G Y] [MulAction G Z] [ContinuousConstSMul G Z]

/-- The end point map `{(y, w) | w(0) = f(y)} → Z`, `(y, w) ↦ w(1)`, of the mapping path space of a
`G`-map `f : Y → Z`. -/
def pathEnd (f : EquivariantMap G Y Z) : EquivariantMap G (mappingPathSub f) Z :=
  ⟨⟨fun z ↦ z.1.2 1, by fun_prop⟩, fun _ _ ↦ rfl⟩

@[simp]
theorem pathEnd_apply (f : EquivariantMap G Y Z) (z : mappingPathSub f) :
    pathEnd f z = z.1.2 1 := rfl

/-- **The path fibration.** The map `TopComb.pathEnd f` has an equivariant lifting function. -/
theorem exists_liftingFunction_pathEnd [ContinuousConstSMul G Y] (f : EquivariantMap G Y Z) :
    ∃ Λ : EquivariantMap G (mappingPathSub (pathEnd f)) C(I, mappingPathSub f),
      ∀ z, Λ z 0 = z.1.1 ∧ ∀ t, pathEnd f (Λ z t) = z.1.2 t := by
  -- the path `w`, followed by `v` up to the time `t`
  let c : mappingPathSub (pathEnd f) × I × I → Z := fun p ↦
    if (p.2.2 : ℝ) * (1 + p.2.1) ≤ 1 then
      p.1.1.1.1.2 (projIcc 0 1 zero_le_one ((p.2.2 : ℝ) * (1 + p.2.1)))
    else p.1.1.2 (projIcc 0 1 zero_le_one ((p.2.2 : ℝ) * (1 + p.2.1) - 1))
  have hc : Continuous c := by
    refine Continuous.if_le ?_ ?_ (by fun_prop) continuous_const fun p hp ↦ ?_
    · exact (continuous_snd.comp (continuous_subtype_val.comp (continuous_fst.comp
        (continuous_subtype_val.comp continuous_fst)))).eval (continuous_projIcc.comp (by fun_prop))
    · exact (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).eval
        (continuous_projIcc.comp (by fun_prop))
    · rw [hp, sub_self, projIcc_right, projIcc_left]
      exact p.1.2.symm
  have hc0 : ∀ z t, c (z, t, 0) = f z.1.1.1.1 := fun z t ↦ by
    simp only [c, Icc.coe_zero, zero_mul, zero_le_one, ite_true, projIcc_left]
    exact z.1.1.2
  have hc1 : ∀ z t, c (z, t, 1) = z.1.2 t := fun z t ↦ by
    simp only [c, Icc.coe_one, one_mul, add_sub_cancel_left, projIcc_val]
    split_ifs with h
    · have h0 : t = 0 := le_antisymm (Subtype.coe_le_coe.1 (by simpa using h)) t.2.1
      subst h0
      simp only [Icc.coe_zero, add_zero, projIcc_right]
      exact z.2.symm
    · rfl
  have hct : ∀ z s, c (z, 0, s) = z.1.1.1.2 s := fun z s ↦ by
    simp only [c, Icc.coe_zero, add_zero, mul_one, projIcc_val, s.2.2, ite_true]
  have hcG : ∀ (g : G) z t s, c (g • z, t, s) = g • c (z, t, s) := fun g z t s ↦ by
    simp only [c]
    split_ifs <;> rfl
  let c' : C(mappingPathSub (pathEnd f) × I, C(I, Z)) := ContinuousMap.curry
    ⟨fun p ↦ c (p.1.1, p.1.2, p.2), by fun_prop⟩
  let L : C(mappingPathSub (pathEnd f) × I, mappingPathSub f) :=
    ⟨fun p ↦ ⟨(p.1.1.1.1.1, c' p), hc0 _ _⟩, Continuous.subtype_mk (by fun_prop) _⟩
  refine ⟨⟨L.curry, fun g z ↦ ContinuousMap.ext fun t ↦ Subtype.ext (Prod.ext rfl
    (ContinuousMap.ext fun s ↦ hcG g z t s))⟩, fun z ↦ ⟨?_, fun t ↦ hc1 z t⟩⟩
  exact Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun s ↦ hct z s))

/-- If the map `f^K : Y^K → Z^K` has the disk lifting property in dimension `q`, then the map of
`K`-fixed points induced by the path fibration of `f` has the strict disk lifting property in
dimension `q`. -/
theorem HasDiskLifting.hasStrictDiskLifting_pathEnd {f : EquivariantMap G Y Z} {K : Subgroup G}
    {q : ℕ} (hf : HasDiskLifting (fixedSetMap f.toContinuousMap f.map_smul K) q) :
    HasStrictDiskLifting (fixedSetMap (pathEnd f).toContinuousMap (pathEnd f).map_smul K) q := by
  intro a b hab
  have hY : ∀ x, (a x).1.1.1 ∈ MulAction.fixedPoints K Y := fun x k ↦
    congrArg (fun z : mappingPathSub f ↦ z.1.1) ((a x).2 k)
  have hZ : ∀ x t, (a x).1.1.2 t ∈ MulAction.fixedPoints K Z := fun x t k ↦
    congrArg (fun z : mappingPathSub f ↦ z.1.2 t) ((a x).2 k)
  have hac : Continuous fun x ↦ ((a x).1.1 : Y × C(I, Z)) := by fun_prop
  obtain ⟨H, L, hH0, hHs, hL, hLH⟩ := hf.exists_lift b
    ⟨fun p ↦ ⟨(a p.2).1.1.2 (σ p.1), hZ _ _⟩, Continuous.subtype_mk
      ((continuous_snd.comp (hac.comp continuous_snd)).eval (by fun_prop)) _⟩
    (fun x ↦ Subtype.ext (by
      change (a x).1.1.2 (σ 0) = _
      rw [symm_zero]
      exact (congrArg Subtype.val (hab x)).symm))
    ⟨fun x ↦ ⟨(a x).1.1.1, hY x⟩, by fun_prop⟩ (fun x ↦ Subtype.ext (by
      change f (a x).1.1.1 = (a x).1.1.2 (σ 1)
      rw [symm_one]
      exact (a x).1.2.symm))
  let v : C(CubeDisk q, C(I, Z)) := ContinuousMap.curry
    ⟨fun p ↦ (H (σ p.2, p.1) : Z), by fun_prop⟩
  have hv : ∀ x t, v x t = H (σ t, x) := fun _ _ ↦ rfl
  refine ⟨⟨fun x ↦ ⟨⟨((L x : Y), v x), ?_⟩, fun k ↦ Subtype.ext (Prod.ext ((L x).2 k)
    (ContinuousMap.ext fun t ↦ (H (σ t, x)).2 k))⟩, ?_⟩, fun x ↦ ?_, fun x ↦ ?_⟩
  · change v x 0 = f (L x)
    rw [hv, symm_zero]
    exact (congrArg Subtype.val (hLH x)).symm
  · exact Continuous.subtype_mk (Continuous.subtype_mk (by fun_prop) _) _
  · refine Subtype.ext (Subtype.ext (Prod.ext (congrArg Subtype.val (hL x))
      (ContinuousMap.ext fun t ↦ ?_)))
    change (H (σ t, x) : Z) = (a x).1.1.2 t
    rw [hHs]
    change (a x).1.1.2 (σ (σ t)) = _
    rw [symm_symm]
  · refine Subtype.ext ?_
    change (H (σ 1, x) : Z) = b x
    rw [symm_one, hH0]

end PathFibration

end TopComb
