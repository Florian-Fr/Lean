module

public import TopComb.EquivariantHomotopy.Stable.StableClasses

/-!
# Each representation of a subgroup is a summand of a restricted representation

Let `H` be a subgroup of a finite group `G` and let `U` be a complex representation of `H`. The
space of the functions `f : G → U` with `f(h x) = h f(x)` for `h ∈ H` is a representation of `G`
under `(g f)(x) = f(x g)` (`TopComb.coinducedFunctions`), and `f ↦ f(1)` is an `H`-equivariant
surjection onto `U` which is split by `u ↦ (x ↦ x u` for `x ∈ H`, `0` otherwise`)`. Hence `U` is a
direct summand of the restriction to `H` of a representation of `G`
(`TopComb.exists_restricted_summand`).

This is the cofinality of the restricted representations which is used in T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, p. 146, for the passage from `[S^V ∧ X, S^V ∧ Y]⁰_H`,
`V` a representation of `G`, to the stable homotopy group `ω₀ᴴ(X; Y)`.
-/

@[expose] public section

noncomputable section

open Set

namespace TopComb

variable {G : Type*} [Group G] (H : Subgroup G) (U : Type*) [NormedAddCommGroup U]
  [NormedSpace ℂ U] [DistribMulAction H U] [SMulCommClass H ℂ U]

/-- The functions `f : G → U` with `f(h x) = h f(x)` for `h ∈ H`. -/
def coinducedFunctions : Submodule ℂ (G → U) where
  carrier := {f | ∀ (h : H) x, f (h * x) = h • f x}
  add_mem' {f f'} hf hf' h x := by
    rw [Pi.add_apply, hf, hf', ← smul_add]
    rfl
  zero_mem' h x := (smul_zero h).symm
  smul_mem' c f hf h x := by
    rw [Pi.smul_apply, hf, Pi.smul_apply, smul_comm h c]

/-- The functions `f : G → U` with `f(h x) = h f(x)` for `h ∈ H` and `f(1) = 0`. -/
def coinducedKernel : Submodule ℂ (G → U) where
  carrier := {f | (∀ (h : H) x, f (h * x) = h • f x) ∧ f 1 = 0}
  add_mem' {f f'} hf hf' := ⟨(coinducedFunctions H U).add_mem hf.1 hf'.1, by
    rw [Pi.add_apply, hf.2, hf'.2, add_zero]⟩
  zero_mem' := ⟨(coinducedFunctions H U).zero_mem, rfl⟩
  smul_mem' c f hf := ⟨(coinducedFunctions H U).smul_mem c hf.1, by
    rw [Pi.smul_apply, hf.2, smul_zero]⟩

/-- The action `(g f)(x) = f(x g)` of `G`. -/
instance : DistribMulAction G (coinducedFunctions H U) where
  smul g f := ⟨fun x ↦ f.1 (x * g), fun h _ ↦ (congrArg f.1 (mul_assoc _ _ _)).trans (f.2 h _)⟩
  one_smul f := Subtype.ext (funext fun x ↦ congrArg f.1 (mul_one x))
  mul_smul g g' f := Subtype.ext (funext fun x ↦ congrArg f.1 (mul_assoc x g g').symm)
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

instance : SMulCommClass G ℂ (coinducedFunctions H U) := ⟨fun _ _ _ ↦ Subtype.ext rfl⟩

/-- The action `(h f)(x) = f(x h)` of `H`. -/
instance : DistribMulAction H (coinducedKernel H U) where
  smul h f := ⟨fun x ↦ f.1 (x * h), fun h' _ ↦
    (congrArg f.1 (mul_assoc _ _ _)).trans (f.2.1 h' _), by
      change f.1 (1 * h) = 0
      rw [one_mul, ← mul_one (h : G), f.2.1, f.2.2, smul_zero]⟩
  one_smul f := Subtype.ext (funext fun x ↦ congrArg f.1 (mul_one x))
  mul_smul g g' f := Subtype.ext (funext fun x ↦ congrArg f.1 (mul_assoc x (g : G) g').symm)
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

instance : SMulCommClass H ℂ (coinducedKernel H U) := ⟨fun _ _ _ ↦ Subtype.ext rfl⟩

variable {H U}

open Classical in
/-- The function `x ↦ x u` on `H`, extended by zero. -/
def coinducedSection (u : U) : coinducedFunctions H U :=
  ⟨fun x ↦ if hx : x ∈ H then (⟨x, hx⟩ : H) • u else 0, fun h x ↦ by
    beta_reduce
    by_cases hx : x ∈ H
    · rw [dite_eq_left hx, dite_eq_left (H.mul_mem h.2 hx), ← mul_smul]
      rfl
    · rw [dite_eq_right hx, dite_eq_right fun h' ↦ hx ((H.mul_mem_cancel_left h.2).1 h'),
          smul_zero]⟩

theorem coinducedSection_apply_of_mem (u : U) (x : H) :
    (coinducedSection u : coinducedFunctions H U).1 (x : G) = x • u :=
  dite_eq_left x.2

theorem coinducedSection_apply_of_notMem (u : U) {x : G} (hx : x ∉ H) :
    (coinducedSection u : coinducedFunctions H U).1 x = 0 :=
  dite_eq_right hx

theorem coinducedSection_one (u : U) : (coinducedSection u : coinducedFunctions H U).1 1 = u :=
  (coinducedSection_apply_of_mem u (1 : H)).trans (one_smul H u)

variable (H U) in
/-- The decomposition of the restriction to `H` of `coinducedFunctions H U` into the kernel of
`f ↦ f(1)` and `U`. -/
def coinducedDecomposition : (coinducedKernel H U × U) ≃ₗ[ℂ] coinducedFunctions H U where
  toFun p := ⟨p.1.1, p.1.2.1⟩ + coinducedSection p.2
  invFun f := (⟨f.1 - (coinducedSection (f.1 1) : coinducedFunctions H U).1,
    (f - coinducedSection (f.1 1)).2, by
      rw [Pi.sub_apply, coinducedSection_one, sub_self]⟩, f.1 1)
  map_add' p q := by
    refine Subtype.ext (funext fun x ↦ ?_)
    change p.1.1 x + q.1.1 x + (coinducedSection (p.2 + q.2) : coinducedFunctions H U).1 x =
      (p.1.1 x + (coinducedSection p.2 : coinducedFunctions H U).1 x) +
        (q.1.1 x + (coinducedSection q.2 : coinducedFunctions H U).1 x)
    have h : (coinducedSection (p.2 + q.2) : coinducedFunctions H U).1 x =
        (coinducedSection p.2 : coinducedFunctions H U).1 x +
          (coinducedSection q.2 : coinducedFunctions H U).1 x := by
      by_cases hx : x ∈ H
      · rw [coinducedSection_apply_of_mem _ (⟨x, hx⟩ : H),
          coinducedSection_apply_of_mem _ (⟨x, hx⟩ : H),
          coinducedSection_apply_of_mem _ (⟨x, hx⟩ : H), smul_add]
      · rw [coinducedSection_apply_of_notMem _ hx, coinducedSection_apply_of_notMem _ hx,
          coinducedSection_apply_of_notMem _ hx, add_zero]
    rw [h]
    abel
  map_smul' c p := by
    refine Subtype.ext (funext fun x ↦ ?_)
    change c • p.1.1 x + (coinducedSection (c • p.2) : coinducedFunctions H U).1 x =
      c • (p.1.1 x + (coinducedSection p.2 : coinducedFunctions H U).1 x)
    rw [smul_add]
    refine congrArg _ ?_
    by_cases hx : x ∈ H
    · rw [coinducedSection_apply_of_mem _ (⟨x, hx⟩ : H),
        coinducedSection_apply_of_mem _ (⟨x, hx⟩ : H), smul_comm _ c]
    · rw [coinducedSection_apply_of_notMem _ hx, coinducedSection_apply_of_notMem _ hx, smul_zero]
  left_inv p := by
    have h : (p.1.1 + (coinducedSection p.2 : coinducedFunctions H U).1) 1 = p.2 := by
      rw [Pi.add_apply, p.1.2.2, zero_add, coinducedSection_one]
    refine Prod.ext (Subtype.ext ?_) h
    change p.1.1 + (coinducedSection p.2 : coinducedFunctions H U).1 -
      (coinducedSection ((p.1.1 + (coinducedSection p.2 : coinducedFunctions H U).1) 1) :
        coinducedFunctions H U).1 = p.1.1
    rw [h, add_sub_cancel_right]
  right_inv f := Subtype.ext (sub_add_cancel _ _)

theorem coinducedDecomposition_smul (h : H) (p : coinducedKernel H U × U) :
    coinducedDecomposition H U (h • p) = (h : G) • coinducedDecomposition H U p := by
  refine Subtype.ext (funext fun x ↦ ?_)
  change p.1.1 (x * h) + (coinducedSection (h • p.2) : coinducedFunctions H U).1 x =
    p.1.1 (x * h) + (coinducedSection p.2 : coinducedFunctions H U).1 (x * h)
  refine congrArg _ ?_
  by_cases hx : x ∈ H
  · exact (coinducedSection_apply_of_mem _ (⟨x, hx⟩ : H)).trans ((mul_smul _ h p.2).symm.trans
      (coinducedSection_apply_of_mem p.2 ((⟨x, hx⟩ : H) * h)).symm)
  · rw [coinducedSection_apply_of_notMem _ hx,
      coinducedSection_apply_of_notMem _ fun h' ↦ hx ((H.mul_mem_cancel_right h.2).1 h')]

variable (U) in
/-- **Each complex representation of a subgroup `H` of a finite group `G` is a direct summand of the
restriction of a representation of `G`.** -/
theorem exists_restricted_summand [Finite G] [FiniteDimensional ℂ U] :
    ∃ (V : ComplexModule G) (U' : ComplexModule H) (φ : (U'.Space × U) ≃ₗ[ℂ] V.Space),
      ∀ (h : H) p, φ (h • p) = h • φ p := by
  obtain ⟨V, e, he⟩ := exists_complexModule G (coinducedFunctions H U)
  obtain ⟨U', k, hk⟩ := exists_complexModule H (coinducedKernel H U)
  refine ⟨V, U', (k.symm.prodCongr (LinearEquiv.refl ℂ U)).trans
    ((coinducedDecomposition H U).trans e), fun h p ↦ ?_⟩
  have h1 : (k.symm (h • p.1), h • p.2) = h • (k.symm p.1, p.2) :=
    Prod.ext (symm_smul_of_smul hk h p.1) rfl
  change e (coinducedDecomposition H U (k.symm (h • p.1), h • p.2)) =
    (h : G) • e (coinducedDecomposition H U (k.symm p.1, p.2))
  rw [h1, coinducedDecomposition_smul, he]

end TopComb
