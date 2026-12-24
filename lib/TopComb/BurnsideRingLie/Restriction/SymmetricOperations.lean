module

public import TopComb.BurnsideRing.PowerOperations.GradedRing
public import TopComb.BurnsideRingLie.Restriction.ComponentReduction

/-!
# Symmetric operations on the Burnside ring of a compact Lie group

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), (2.19)–(2.21) (pp. 245–247). Let `G` be a
compact Lie group and `S_r` the symmetric group of `{0, …, r - 1}`. The graded ring
`A = ⨁_{r ≥ 0} A(S_r)` is `BurnsideRing.SymmetricBurnsideRing`, with the product `∘` and the
operation `*`.

* `LieBurnsideRing.setOperation ρ b : A(K) → A(G)`: the operation of the Burnside ring of finite
  `K`-sets, `[M] ↦ [(M × X^ι)/K]` for `b = [X]` (`setOperation_classOf`);
* `LieBurnsideRing.symmetricOperation b : A → A(G)`, `a ↦ a · b`, a ring homomorphism:
  `(a₁ ∘ a₂) · b = (a₁ · b)(a₂ · b)`;
* `LieBurnsideRing.symmetricOperation_plethysmHom`: `(a₁ * a₂) · b = a₁ · (a₂ · b)`;
* `LieBurnsideRing.permutationPower Q : A(G) → A(G)`, `[X] ↦ [X^r/Q]`.

The identities are deduced from the case of finite groups with the homomorphisms
`A(G) → A(H/H₀)`, `[X] ↦ [X^{H₀}]`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Equiv

namespace TopComb

namespace LieBurnsideRing

variable {K G ι : Type} [Group K] [Finite K] [Finite ι] (ρ : K →* Perm ι) [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **The operation of the Burnside ring of finite `K`-sets on `A(G)`** (tom Dieck, *Transformation
Groups*, (2.19) (p. 246)), `a ↦ a · b`. For `a = [M]` and `b = [X]` it is `[(M × X^ι)/K]`, see
`setOperation_classOf`. -/
def setOperation (b : LieBurnsideRing G) : BurnsideRing K →+ LieBurnsideRing G :=
  letI : TopologicalSpace K := ⊥
  haveI : DiscreteTopology K := ⟨rfl⟩
  (powerOperation ρ b).comp (finiteEquiv K).toRingHom.toAddMonoidHom

/-- The operation for the discrete topology on `K`. -/
theorem setOperation_apply [TopologicalSpace K] [h : DiscreteTopology K] (b : LieBurnsideRing G)
    (a : BurnsideRing K) : setOperation ρ b a = powerOperation ρ b (finiteEquiv K a) := by
  obtain rfl := h.eq_bot
  rfl

/-- **`[M] · [X] = [(M × X^ι)/K]`** for a finite `K`-set `M` and a compact `G`-ENR `X`. -/
theorem setOperation_classOf [TopologicalSpace K] [DiscreteTopology K] (M : Type) [MulAction K M]
    [Finite M] [TopologicalSpace M] [DiscreteTopology M] (X : CompactGENR G) :
    setOperation ρ (ofGENR X) (BurnsideRing.classOf M) =
      ofGENR ((CompactGENR.ofFinite M).powerQuotient ρ X) := by
  rw [setOperation_apply, finiteEquiv_classOf, powerOperation_ofGENR]

/-- For a finite group `G` the operation is the one defined by finite sets. -/
theorem setOperation_finiteEquiv [Finite G] [DiscreteTopology G] (a : BurnsideRing K)
    (b : BurnsideRing G) :
    setOperation ρ (finiteEquiv G b) a = finiteEquiv G (BurnsideRing.powerQuotient ρ a b) := by
  let _ : TopologicalSpace K := ⊥
  have : DiscreteTopology K := ⟨rfl⟩
  rw [setOperation_apply, finiteEquiv_powerQuotient]

/-- The operation is natural for restriction. -/
theorem res_setOperation {G' : Type} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    [CompactSpace G'] [T2Space G'] [Fact (TopologicalGroup.IsFiniteDimRealLieGroup G')]
    (α : G' →* G) (hα : Continuous α) (a : BurnsideRing K) (b : LieBurnsideRing G) :
    res α hα (setOperation ρ b a) = setOperation ρ (res α hα b) a := by
  let _ : TopologicalSpace K := ⊥
  have : DiscreteTopology K := ⟨rfl⟩
  rw [setOperation_apply, setOperation_apply, res_powerOperation]

/-- **The operation in terms of finite groups**: its image in the Burnside ring of `H/H₀` is given
by the operation for finite sets. -/
theorem componentHom_setOperation (H : SubgroupSpace G) (a : BurnsideRing K)
    (b : LieBurnsideRing G) :
    componentHom H (setOperation ρ b a) = finiteEquiv _
      (BurnsideRing.powerQuotient ρ a ((finiteEquiv _).symm (componentHom H b))) := by
  let _ : TopologicalSpace K := ⊥
  have : DiscreteTopology K := ⟨rfl⟩
  rw [setOperation_apply, componentHom_powerOperation, finiteEquiv_powerQuotient,
    RingEquiv.apply_symm_apply]

/-! ### The operation of the graded ring -/

variable {r t : ℕ}

/-- **The operation of `A(S_r)` on `A(G)`** (tom Dieck, *Transformation Groups*, (2.19) (p. 246)),
`a ↦ a · b`, induced by `(M, X) ↦ (M × X^r)/S_r`. -/
def symmetricAction (b : LieBurnsideRing G) : BurnsideRing (Perm (Fin r)) →+ LieBurnsideRing G :=
  setOperation (MonoidHom.id (Perm (Fin r))) b

/-- The operation of `A(S_r)` is the one of a finite group acting by permutations. -/
theorem symmetricAction_apply (b : LieBurnsideRing G) (a : BurnsideRing (Perm (Fin r))) :
    symmetricAction b a = setOperation (MonoidHom.id (Perm (Fin r))) b a := rfl

/-- The image of `a · b` in the Burnside ring of `H/H₀`. -/
theorem componentHom_symmetricAction (H : SubgroupSpace G) (a : BurnsideRing (Perm (Fin r)))
    (b : LieBurnsideRing G) : componentHom H (symmetricAction b a) = finiteEquiv _
      (BurnsideRing.symmetricAction ((finiteEquiv _).symm (componentHom H b)) a) :=
  componentHom_setOperation _ H a b

/-- For a finite group `G` the operation of `A(S_r)` is the one defined by finite sets. -/
theorem symmetricAction_finiteEquiv [Finite G] [DiscreteTopology G]
    (a : BurnsideRing (Perm (Fin r))) (b : BurnsideRing G) :
    symmetricAction (finiteEquiv G b) a = finiteEquiv G (BurnsideRing.symmetricAction b a) :=
  setOperation_finiteEquiv _ a b

/-- **The first identity of (2.21)** (tom Dieck, *Transformation Groups*, p. 247):
`(a₁ ∘ a₂) · b = (a₁ · b)(a₂ · b)`. -/
theorem symmetricAction_juxtapose (a₁ : BurnsideRing (Perm (Fin r)))
    (a₂ : BurnsideRing (Perm (Fin t))) (b : LieBurnsideRing G) :
    symmetricAction b (BurnsideRing.juxtapose a₁ a₂) =
      symmetricAction b a₁ * symmetricAction b a₂ :=
  ext_componentHom fun H => by
    rw [map_mul, componentHom_symmetricAction, componentHom_symmetricAction,
      componentHom_symmetricAction, BurnsideRing.symmetricAction_juxtapose, map_mul]

/-- **The second identity of (2.21)** (tom Dieck, *Transformation Groups*, p. 247):
`(a₁ * a₂) · b = a₁ · (a₂ · b)`. -/
theorem symmetricAction_plethysm (a₁ : BurnsideRing (Perm (Fin r)))
    (a₂ : BurnsideRing (Perm (Fin t))) (b : LieBurnsideRing G) :
    symmetricAction b (BurnsideRing.plethysm a₂ a₁) =
      symmetricAction (symmetricAction b a₂) a₁ :=
  ext_componentHom fun H => by
    rw [componentHom_symmetricAction, componentHom_symmetricAction, componentHom_symmetricAction,
      BurnsideRing.symmetricAction_plethysm, RingEquiv.symm_apply_apply]

/-- `1 · b = 1` for `1 ∈ A(S_0)`. -/
theorem symmetricAction_one_zero (b : LieBurnsideRing G) :
    symmetricAction b (1 : BurnsideRing (Perm (Fin 0))) = 1 :=
  ext_componentHom fun H => by
    rw [componentHom_symmetricAction, BurnsideRing.symmetricAction_one_zero, map_one, map_one]

/-- `1 · b = b` for `1 ∈ A(S_1)`. -/
theorem symmetricAction_one_one (b : LieBurnsideRing G) :
    symmetricAction b (1 : BurnsideRing (Perm (Fin 1))) = b :=
  ext_componentHom fun H => by
    rw [componentHom_symmetricAction, BurnsideRing.symmetricAction_one_one,
      RingEquiv.apply_symm_apply]

/-- The free orbit `[S_r] ∈ A(S_r)` gives the `r`-th power: `[S_r] · b = b^r`. -/
theorem symmetricAction_classOf_perm (b : LieBurnsideRing G) :
    symmetricAction b (BurnsideRing.classOf (Perm (Fin r)) : BurnsideRing (Perm (Fin r))) = b ^ r :=
  ext_componentHom fun H => by
    rw [componentHom_symmetricAction, BurnsideRing.symmetricAction_classOf_perm, map_pow, map_pow,
      RingEquiv.apply_symm_apply]

/-- **The operation of the graded ring `A = ⨁ A(S_r)` on `A(G)`** (tom Dieck, *Transformation
Groups*, (2.21) (p. 247)): for `b ∈ A(G)` the map `a ↦ a · b` is a ring homomorphism. -/
def symmetricOperation (b : LieBurnsideRing G) :
    BurnsideRing.SymmetricBurnsideRing →+* LieBurnsideRing G :=
  DirectSum.toSemiring (fun _ => symmetricAction b) (symmetricAction_one_zero b)
    fun a a' => symmetricAction_juxtapose a a' b

/-- On `A(S_r)` the operation `a ↦ a · b` is the one defined by `(M × X^r)/S_r`. -/
@[simp]
theorem symmetricOperation_of (b : LieBurnsideRing G) (r : ℕ) (a : BurnsideRing (Perm (Fin r))) :
    symmetricOperation b (BurnsideRing.SymmetricBurnsideRing.of r a) = symmetricAction b a :=
  DirectSum.toSemiring_of _ _ _ _ _

/-- **`(a * c) · b = a · (c · b)`** for `a ∈ A = ⨁ A(S_r)`, `c ∈ A(S_t)` and `b ∈ A(G)` (tom Dieck,
*Transformation Groups*, (2.21) (p. 247)). -/
theorem symmetricOperation_plethysmHom (b : LieBurnsideRing G) (c : BurnsideRing (Perm (Fin t)))
    (a : BurnsideRing.SymmetricBurnsideRing) :
    symmetricOperation b (BurnsideRing.SymmetricBurnsideRing.plethysmHom c a) =
      symmetricOperation (symmetricAction b c) a := by
  refine congrFun (congrArg DFunLike.coe (DirectSum.ringHom_ext
    (f := (symmetricOperation b).comp (BurnsideRing.SymmetricBurnsideRing.plethysmHom c))
    (g := symmetricOperation _) fun r a => ?_)) a
  rw [RingHom.comp_apply]
  refine (congrArg _ (BurnsideRing.SymmetricBurnsideRing.plethysmHom_of c r a)).trans
    ((symmetricOperation_of _ _ _).trans
      ((symmetricAction_plethysm a c b).trans (symmetricOperation_of _ _ _).symm))

/-- The operation of `A = ⨁ A(S_r)` is natural for restriction: `α^*(a · b) = a · α^*(b)`. -/
theorem res_symmetricOperation {G' : Type} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    [CompactSpace G'] [T2Space G'] [Fact (TopologicalGroup.IsFiniteDimRealLieGroup G')]
    (α : G' →* G) (hα : Continuous α) (b : LieBurnsideRing G) :
    (res α hα).comp (symmetricOperation b) = symmetricOperation (res α hα b) :=
  DirectSum.ringHom_ext fun r a => by
    refine (congrArg (res α hα) (symmetricOperation_of b r a)).trans
      (Eq.trans ?_ (symmetricOperation_of _ r a).symm)
    exact res_setOperation _ α hα a b

/-! ### Powers modulo groups of permutations -/

/-- **The map `A(G) → A(G)`, `[X] ↦ [X^r/Q]`** (tom Dieck, *Transformation Groups*, (2.20)
(p. 246)), for a subgroup `Q` of the symmetric group `S_r`: the operation of `[S_r/Q] ∈ A(S_r)`. -/
def permutationPower (Q : Subgroup (Perm (Fin r))) (b : LieBurnsideRing G) : LieBurnsideRing G :=
  symmetricAction (r := r) b (BurnsideRing.classOf (Perm (Fin r) ⧸ Q))

/-- **`[X] ↦ [X^r/Q]`** (tom Dieck, *Transformation Groups*, (2.20) (p. 246)). -/
theorem permutationPower_ofGENR (Q : Subgroup (Perm (Fin r))) (X : CompactGENR G) :
    permutationPower Q (ofGENR X) = ofGENR (X.permutationPower Q) := by
  let _ : TopologicalSpace (Perm (Fin r)) := ⊥
  have : DiscreteTopology (Perm (Fin r)) := ⟨rfl⟩
  exact (setOperation_apply _ _ _).trans (powerOperation_quotient Q X)

/-- For the trivial group of permutations the map `[X] ↦ [X^r]` is `b ↦ b^r`. In particular
`[X] ↦ [X^r/Q]` is in general not additive. -/
theorem permutationPower_bot (b : LieBurnsideRing G) :
    permutationPower (⊥ : Subgroup (Perm (Fin r))) b = b ^ r := by
  rw [← symmetricAction_classOf_perm, permutationPower]
  refine congrArg _ (BurnsideRing.classOf_congr ⟨QuotientGroup.quotientBot.toEquiv, fun g s => ?_⟩)
  induction s using QuotientGroup.induction_on with | H a => rfl

end LieBurnsideRing

end TopComb
