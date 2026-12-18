module

public import TopComb.TransformationGroups.TorusActions

/-!
# Circle actions on tori: Lemma IV.9.4

Lemma IV.9.4 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 216: for an effective action of the circle on `Tᵏ = (ℝ/ℤ)ᵏ`, the inclusion of an orbit
induces a monomorphism of fundamental groups.

* `exists_circleLift`: the map `(s, y) ↦ e^{is} • p y` lifts to an action `Φ` of `ℝ` on `ℝᵏ` by maps
  commuting with the translations by `ℤᵏ` (the covering action of Theorem I.9.1, with covering
  group `ℝ`).
* `eq_zero_of_forall_circleLift_eq`: `Φ (t, ·)` is the identity only for `t = 0`, that is, the
  kernel `ℤ` of `ℝ → S` acts on `ℝᵏ` by deck transformations without being absorbed. The book
  excludes a compact covering group through Theorem III.7.11 (a subgroup of prime order would have
  a stationary point); here a periodic `Φ` would give an effective action of the circle on `ℝᵏ`
  with orbits of bounded diameter, excluded by Corollary III.9.7.
* `homotopic_refl_of_map_homotopic` and `injective_fundamentalGroup_map_orbit` (Lemma IV.9.4).
-/

@[expose] public section

noncomputable section

open Set Topology Function Real

namespace TopComb.Torus

variable {k : ℕ}

/-- The circle group is nontrivial. -/
theorem nontrivial_circle : Nontrivial Circle := by
  refine ⟨⟨Circle.exp π, 1, fun h ↦ ?_⟩⟩
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h
  have h₁ : (1 : ℝ) = 2 * n := by
    have := pi_pos
    field_simp at hn
    linarith
  have h₂ : (1 : ℤ) = 2 * n := by exact_mod_cast h₁
  omega

variable [MulAction Circle (Fin k → AddCircle (1 : ℝ))]
  [ContinuousSMul Circle (Fin k → AddCircle (1 : ℝ))]

/-- **The lifted action of `ℝ`**: the map `(s, y) ↦ e^{is} • p y` lifts to an action
`Φ : ℝ × ℝᵏ → ℝᵏ` of `ℝ` by maps commuting with the translations by `ℤᵏ`. -/
theorem exists_circleLift : ∃ Φ : C(ℝ × EuclideanSpace ℝ (Fin k), EuclideanSpace ℝ (Fin k)),
    (∀ y, Φ (0, y) = y) ∧ (∀ s y, cover k (Φ (s, y)) = Circle.exp s • cover k y) ∧
      (∀ s y m, cover k m = 0 → Φ (s, y + m) = Φ (s, y) + m) ∧
        ∀ s t y, Φ (s + t, y) = Φ (s, Φ (t, y)) := by
  obtain ⟨Φ, h₀, hp, hm⟩ := exists_lift_prod (k := k) Circle.exp (s₀ := 0) Circle.exp_zero
  refine ⟨Φ, h₀, hp, hm, fun s t y ↦ ?_⟩
  have := isCoveringMap_cover.eq_of_comp_eq (g₁ := fun q : ℝ × EuclideanSpace ℝ (Fin k) ↦
      Φ (q.1 + t, q.2)) (g₂ := fun q ↦ Φ (q.1, Φ (t, q.2))) (by fun_prop) (by fun_prop)
    (funext fun q ↦ by simp [hp, Circle.exp_add, mul_smul]) (0, 0) (by simp [h₀])
  exact congrFun this (s, y)

omit [ContinuousSMul Circle (Fin k → AddCircle (1 : ℝ))] in
/-- **The lifted action of `ℝ` is not periodic** (the covering group of Lemma IV.9.4 is not a
circle). Let `Φ` be the lift of an effective action of the circle on `Tᵏ` as in
`exists_circleLift`. If `Φ (t₁, ·)` is the identity, then `t₁ = 0`. Otherwise the periods of `Φ`
are the multiples of `2π N` for some `N ≠ 0`, and `z ↦ Φ (N arg z, ·)` is an effective action of
the circle on `ℝᵏ` with orbits of bounded diameter, contradicting Corollary III.9.7. -/
theorem eq_zero_of_forall_circleLift_eq [FaithfulSMul Circle (Fin k → AddCircle (1 : ℝ))]
    (Φ : C(ℝ × EuclideanSpace ℝ (Fin k), EuclideanSpace ℝ (Fin k))) (h₀ : ∀ y, Φ (0, y) = y)
    (hp : ∀ s y, cover k (Φ (s, y)) = Circle.exp s • cover k y)
    (hm : ∀ s y m, cover k m = 0 → Φ (s, y + m) = Φ (s, y) + m)
    (hadd : ∀ s t y, Φ (s + t, y) = Φ (s, Φ (t, y))) {t₁ : ℝ} (h : ∀ y, Φ (t₁, y) = y) :
    t₁ = 0 := by
  by_contra ht₁
  have hper : ∀ t, (∀ y, Φ (t, y) = y) → ∃ j : ℤ, t = j * (2 * π) := by
    intro t ht
    refine Circle.exp_eq_one.1 (FaithfulSMul.eq_of_smul_eq_smul
      (α := Fin k → AddCircle (1 : ℝ)) fun z ↦ ?_)
    obtain ⟨y, rfl⟩ := surjective_cover z
    rw [← hp, ht, one_smul]
  let Q : AddSubgroup ℤ :=
    { carrier := {j | ∀ y, Φ (j * (2 * π), y) = y}
      zero_mem' := by simp [h₀]
      add_mem' := fun {a b} ha hb y ↦ by
        simp only [Int.cast_add, add_mul, hadd, hb y, ha y]
      neg_mem' := fun {a} ha y ↦ by
        have := hadd (-(a * (2 * π))) (a * (2 * π)) y
        rw [neg_add_cancel, h₀, ha y] at this
        simpa using this.symm }
  obtain ⟨n, hn⟩ := hper t₁ h
  have hnQ : n ∈ Q := fun y ↦ by rw [← hn]; exact h y
  obtain ⟨⟨N, hNQ⟩, hgen⟩ := IsAddCyclic.exists_generator (α := Q)
  have hdvd : ∀ j ∈ Q, N ∣ j := by
    intro j hj
    obtain ⟨i, hi⟩ := AddSubgroup.mem_zmultiples_iff.1 (hgen ⟨j, hj⟩)
    have := congrArg Subtype.val hi
    simp only [AddSubgroup.coe_zsmul, smul_eq_mul] at this
    exact ⟨i, by rw [← this, mul_comm]⟩
  have hN : N ≠ 0 := by
    rintro rfl
    obtain ⟨i, rfl⟩ := hdvd n hnQ
    exact ht₁ (by simp [hn])
  have hQ : ∀ j : ℤ, ∀ y, Φ ((N * j : ℤ) * (2 * π), y) = y := fun j ↦ by
    have := Q.zsmul_mem hNQ j
    rwa [smul_eq_mul, mul_comm] at this
  -- the action of the circle `z ↦ Φ (N arg z, ·)`
  let F : Circle → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) :=
    fun z y ↦ Φ (N * Complex.arg z, y)
  have hF : ∀ s y, F (Circle.exp s) y = Φ (N * s, y) := by
    intro s y
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp s))
    change Φ (N * Complex.arg (Circle.exp s), y) = _
    rw [hj, show (N : ℝ) * (s + j * (2 * π)) = N * s + (N * j : ℤ) * (2 * π) by push_cast; ring,
      hadd, hQ]
  have : Nontrivial Circle := nontrivial_circle
  have hq : IsOpenQuotientMap (Prod.map Circle.exp (id : EuclideanSpace ℝ (Fin k) → _)) :=
    (Circle.isAddQuotientCoveringMap_exp.isOpenQuotientMap).prodMap IsOpenQuotientMap.id
  have hc : Continuous fun q : Circle × EuclideanSpace ℝ (Fin k) ↦ F q.1 q.2 := by
    refine hq.isQuotientMap.continuous_iff.2 ?_
    have : ((fun q : Circle × EuclideanSpace ℝ (Fin k) ↦ F q.1 q.2) ∘
        Prod.map Circle.exp id) = fun q ↦ Φ (N * q.1, q.2) :=
      funext fun q ↦ hF q.1 q.2
    rw [this]
    fun_prop
  obtain ⟨C, hC⟩ := exists_forall_dist_le F hc fun z y m hm' ↦ hm _ y m hm'
  refine Cech.false_of_forall_dist_le Circle TopologicalGroup.isFiniteDimRealLieGroup_circle F
    (fun y ↦ ?_) (fun a b y ↦ ?_) hc (fun a b hab ↦ ?_) C hC
  · rw [← Circle.exp_zero, hF, mul_zero, h₀]
  · obtain ⟨a, rfl⟩ := Circle.exp_surjective a
    obtain ⟨b, rfl⟩ := Circle.exp_surjective b
    rw [← Circle.exp_add, hF, hF, hF, mul_add, hadd]
  · obtain ⟨a, rfl⟩ := Circle.exp_surjective a
    obtain ⟨b, rfl⟩ := Circle.exp_surjective b
    have hd : ∀ y, Φ (N * (a - b), y) = y := fun y ↦ by
      have h₁ := hab (Φ (-(N * b), y))
      rw [hF, hF, ← hadd, ← hadd, add_neg_cancel, h₀] at h₁
      rw [mul_sub, sub_eq_add_neg]
      exact h₁
    obtain ⟨j, hj⟩ := hper _ hd
    obtain ⟨i, rfl⟩ := hdvd j fun y ↦ by rw [← hj]; exact hd y
    refine Circle.exp_eq_exp.2 ⟨i, ?_⟩
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    have : (N : ℝ) * (a - b) = N * (i * (2 * π)) := by rw [hj]; push_cast; ring
    have := mul_left_cancel₀ hN' this
    linarith

/-- **Loops in the circle that die in the torus.** Let the circle act continuously and
effectively on `Tᵏ`, and let `σ` be a loop at `1` in the circle. If the loop `t ↦ σ t • x` of `Tᵏ`
is null-homotopic, then so is `σ`. Lifting `σ` to a path in `ℝ` from `0` to `t₁`, the lifted action
`Φ` of `ℝ` carries a point over `x` along a lift of `t ↦ σ t • x`, which is closed; so `Φ (t₁, ·)`
is the identity, `t₁ = 0`, and `σ` lifts to a loop of the simply connected `ℝ`. -/
theorem homotopic_refl_of_map_homotopic [FaithfulSMul Circle (Fin k → AddCircle (1 : ℝ))]
    {x : Fin k → AddCircle (1 : ℝ)} (a : C(Circle, Fin k → AddCircle (1 : ℝ)))
    (ha : ∀ s, a s = s • x) (σ : Path (1 : Circle) 1)
    (hσ : (σ.map a.continuous).Homotopic (Path.refl (a 1))) : σ.Homotopic (Path.refl 1) := by
  obtain ⟨Φ, h₀, hp, hm, hadd⟩ := exists_circleLift (k := k)
  obtain ⟨e₀, rfl⟩ := surjective_cover x
  have hσ₀ : σ.toContinuousMap 0 = Circle.exp 0 := by simp
  set σ' := Circle.isCoveringMap_exp.liftPath σ.toContinuousMap 0 hσ₀
  have hσ' : ∀ t, Circle.exp (σ' t) = σ t :=
    congrFun (Circle.isCoveringMap_exp.liftPath_lifts _ _ _)
  have hσ'₀ : σ' 0 = 0 := Circle.isCoveringMap_exp.liftPath_zero _ _ _
  have key : ∀ (γ : C(unitInterval, Fin k → AddCircle (1 : ℝ))) (h₀ : γ 0 = cover k e₀)
      (Γ : C(unitInterval, EuclideanSpace ℝ (Fin k))), cover k ∘ Γ = γ → Γ 0 = e₀ →
      isCoveringMap_cover.liftPath γ e₀ h₀ = Γ := fun γ h₀ Γ h₁ h₂ ↦
    ((isCoveringMap_cover.eq_liftPath_iff' h₀).2 ⟨h₁, h₂⟩).symm
  obtain ⟨H⟩ := hσ
  have hl := isCoveringMap_cover.liftPath_apply_one_eq_of_homotopicRel ⟨H⟩ e₀
    (by simp [ha]) (by simp [ha])
  rw [key _ _ ⟨fun t ↦ Φ (σ' t, e₀), by fun_prop⟩ ?_ ?_,
    key _ _ (ContinuousMap.const _ e₀) ?_ ?_] at hl
  rotate_left
  iterate 4
    first
    | rfl
    | (funext t; simp [hp, hσ', ha])
    | simp [hσ'₀, h₀]
  change Φ (σ' 1, e₀) = e₀ at hl
  have hid : ∀ y, Φ (σ' 1, y) = y := by
    have := isCoveringMap_cover.eq_of_comp_eq (g₁ := fun y ↦ Φ (σ' 1, y)) (g₂ := id)
      (by fun_prop) continuous_id (funext fun y ↦ by simp [hp, hσ']) e₀ hl
    exact congrFun this
  have h₁ := eq_zero_of_forall_circleLift_eq Φ h₀ hp hm hadd hid
  let P : Path (0 : ℝ) 0 := ⟨σ', hσ'₀, h₁⟩
  have e₁ : σ = (P.map Circle.exp.continuous).cast Circle.exp_zero.symm Circle.exp_zero.symm := by
    exact Path.ext (funext fun t ↦ (hσ' t).symm)
  have e₂ : Path.refl (1 : Circle) =
      ((Path.refl (0 : ℝ)).map Circle.exp.continuous).cast Circle.exp_zero.symm
        Circle.exp_zero.symm := by
    ext t
    simp
  rw [← Path.Homotopic.Quotient.eq, e₁, e₂, Path.Homotopic.Quotient.mk_cast,
    Path.Homotopic.Quotient.mk_cast,
    Path.Homotopic.Quotient.eq.2 ((SimplyConnectedSpace.paths_homotopic P (Path.refl 0)).map
      Circle.exp)]

/-- **Orbits of circle actions on tori are π₁-injective** (Bredon, *Introduction to Compact
Transformation Groups*, Lemma IV.9.4 (p. 216)). Let the
circle act continuously and effectively on `Tᵏ`. Then for every `x ∈ Tᵏ` the inclusion of the
orbit `S(x)` induces a monomorphism `π₁(S(x), x) → π₁(Tᵏ, x)`. The action is free
(`eq_one_of_smul_eq`), so `s ↦ s x` is a homeomorphism of the circle onto `S(x)`, and
`homotopic_refl_of_map_homotopic` applies. -/
theorem injective_fundamentalGroup_map_orbit [FaithfulSMul Circle (Fin k → AddCircle (1 : ℝ))]
    (x : Fin k → AddCircle (1 : ℝ)) :
    Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(MulAction.orbit Circle x, Fin k → AddCircle (1 : ℝ)))
      ⟨x, MulAction.mem_orbit_self x⟩) := by
  set O := MulAction.orbit Circle x
  set x₀ : O := ⟨x, MulAction.mem_orbit_self x⟩
  let ω : Circle → O := fun s ↦ ⟨s • x, MulAction.mem_orbit x s⟩
  have hωc : Continuous ω := (continuous_id.smul continuous_const).subtype_mk _
  have hinj : Injective ω := fun s t hst ↦ by
    have h : (t⁻¹ * s) • x = x := by
      rw [mul_smul, show s • x = t • x from congrArg Subtype.val hst, inv_smul_smul]
    have := eq_one_of_smul_eq TopologicalGroup.isFiniteDimRealLieGroup_circle h
    rwa [inv_mul_eq_one, eq_comm] at this
  have hsurj : Surjective ω := fun ⟨y, s, hs⟩ ↦ ⟨s, Subtype.ext hs⟩
  let e : Circle ≃ₜ O := hωc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ω ⟨hinj, hsurj⟩)
  have he : ∀ s, e s = ω s := fun _ ↦ rfl
  have he₁ : (e : C(Circle, O)) 1 = x₀ := Subtype.ext (one_smul Circle x)
  have hψ : (e.symm : C(O, Circle)) x₀ = 1 := by
    rw [ContinuousMap.coe_ofClass, Homeomorph.symm_apply_eq]
    exact he₁.symm
  let a : C(Circle, Fin k → AddCircle (1 : ℝ)) :=
    ⟨fun s ↦ s • x, continuous_id.smul continuous_const⟩
  have ha : a 1 = x := one_smul Circle x
  refine (injective_iff_map_eq_one _).2 fun γ hγ ↦ ?_
  rw [← FundamentalGroup.mapOfEq_mapOfEq_of_comp_eq_id (e : C(Circle, O)) (e.symm : C(O, Circle))
    hψ he₁ (by ext; simp) γ] at hγ ⊢
  generalize FundamentalGroup.mapOfEq (e.symm : C(O, Circle)) hψ γ = δ at hγ ⊢
  rw [← FundamentalGroup.mapOfEq_rfl, FundamentalGroup.mapOfEq_comp,
    FundamentalGroup.mapOfEq_congr (f₂ := a) (by ext; rfl) _ ha] at hγ
  suffices hδ : δ = 1 by rw [hδ, map_one]
  obtain ⟨δ⟩ := δ
  induction δ using Path.Homotopic.Quotient.ind with | mk σ =>
  have hσ := (FundamentalGroup.mapOfEq_fromPath_eq_one_iff a ha σ).1 hγ
  have := homotopic_refl_of_map_homotopic a (fun _ ↦ rfl) σ hσ
  rw [FundamentalGroup.one_def, ← Path.Homotopic.Quotient.mk_refl]
  exact congrArg CategoryTheory.End.of (Quotient.sound this)

end TopComb.Torus
