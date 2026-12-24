module

public import TopComb.AdditiveInvariant.RetractsOver.PointClass
public import TopComb.BurnsideRing.PowerOperations.PermutationPowers
public import TopComb.BurnsideRingLie.Restriction.Powers

/-!
# The operations `(M, X) ↦ (M × X^ι)/K` on the Burnside ring of a compact Lie group

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), (2.19) and (2.20) (pp. 246–247). Let `G`
be a compact Lie group and `K` a finite group which acts on the finite set `ι` through
`ρ : K → Sym(ι)`. For a compact `K`-ENR `M` and a compact `G`-ENR `X` the quotient `(M × X^ι)/K` by
`k (m, z) = (k m, z ∘ ρ(k)⁻¹)` is a compact `G`-ENR.

* `CompactGENR.powerQuotient ρ M X`: the `G`-ENR `(M × X^ι)/K`;
* `LieBurnsideRing.powerOperation ρ b : A(K) → A(G)`: the map `a ↦ q(p^* a · w(b))` of the proof of
  (2.19), with `p : K × G → K` the projection, `w` the power operation `[X] ↦ [X^ι]` and `q` the
  homomorphism `[T] ↦ [T/K]`. It is additive, and `powerOperation ρ [X] [M] = [(M × X^ι)/K]`
  (`powerOperation_ofGENR`);
* `LieBurnsideRing.finiteEquiv_powerQuotient`: for a finite group `G` this is the operation defined
  by finite sets;
* `CompactGENR.permutationPower Q X`: the `G`-ENR `X^r/Q` for a subgroup `Q` of the symmetric group.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Equiv

namespace TopComb

open Cech

/-! ### The space `(M × X^ι)/K` -/

section Spaces

variable {K ι M X : Type*} [Group K] {ρ : K →* Perm ι} [MulAction K M] [TopologicalSpace M]
  [TopologicalSpace X]

/-- The quotient topology on `(M × X^ι)/K`. -/
instance : TopologicalSpace (PowerQuotient ρ M X) :=
  inferInstanceAs (TopologicalSpace (Quotient (powerSetoid ρ M X)))

/-- The projection `M × X^ι → (M × X^ι)/K` is a quotient map. -/
theorem PowerQuotient.isQuotientMap_mk :
    IsQuotientMap fun p : M × (ι → X) => (PowerQuotient.mk p.1 p.2 : PowerQuotient ρ M X) :=
  isQuotientMap_quotient_mk'

/-- `(M × X^ι)/K` is compact if `M` and `X` are compact. -/
instance [CompactSpace M] [CompactSpace X] : CompactSpace (PowerQuotient ρ M X) :=
  inferInstanceAs (CompactSpace (Quotient (powerSetoid ρ M X)))

/-- The quotient topology on `X^r/Q`. -/
instance {r : ℕ} {Q : Subgroup (Perm (Fin r))} : TopologicalSpace (PermutationPower Q X) :=
  inferInstanceAs (TopologicalSpace (Quotient (permutationPowerSetoid Q X)))

/-- The projection `X^r → X^r/Q` is a quotient map. -/
theorem PermutationPower.isQuotientMap_mk {r : ℕ} {Q : Subgroup (Perm (Fin r))} :
    IsQuotientMap (PermutationPower.mk : (Fin r → X) → PermutationPower Q X) :=
  isQuotientMap_quotient_mk'

/-- `X^r/Q` is compact if `X` is compact. -/
instance {r : ℕ} {Q : Subgroup (Perm (Fin r))} [CompactSpace X] :
    CompactSpace (PermutationPower Q X) :=
  inferInstanceAs (CompactSpace (Quotient (permutationPowerSetoid Q X)))

end Spaces

/-- The projection `K × G → K` is continuous. -/
theorem continuous_monoidHom_fst {K G : Type*} [Group K] [TopologicalSpace K] [Group G]
    [TopologicalSpace G] : Continuous (MonoidHom.fst K G) := continuous_fst

/-- The kernel of the projection `K × G → G` is finite for a finite group `K`. -/
instance finite_ker_snd {K G : Type*} [Group K] [Finite K] [Group G] :
    Finite (MonoidHom.snd K G).ker :=
  .of_injective (β := K) (fun p => p.1.1) fun p q h =>
    Subtype.ext (Prod.ext h (p.2.trans q.2.symm))

/-- **Finite `G`-sets as compact `G`-ENRs**, for a finite discrete group. -/
def CompactGENR.ofFinite {K : Type} [Group K] [Finite K] [TopologicalSpace K] [DiscreteTopology K]
    (M : Type) [MulAction K M] [Finite M] [TopologicalSpace M] [DiscreteTopology M] :
    CompactGENR K :=
  have : ContinuousSMul K M := ⟨continuous_of_discreteTopology⟩
  ⟨M, isGENR_of_finite_t2Space isFiniteDimRealLieGroup_of_finite M⟩

section Retracts

variable {K G ι : Type} [Group K] [Finite K] [TopologicalSpace K] [DiscreteTopology K]
  [Finite ι] (ρ : K →* Perm ι) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- The `(K × G)`-ENR `M × X^ι`. -/
def CompactGENR.powerProduct (M : CompactGENR K) (X : CompactGENR G) : CompactGENR (K × G) :=
  (M.res (MonoidHom.fst K G) continuous_monoidHom_fst).prod (isFiniteDimRealLieGroup_prod
    isFiniteDimRealLieGroup_of_finite hG.out) (X.finitePower ρ)

/-- The projection `M × X^ι → (M × X^ι)/K`. -/
def CompactGENR.powerProductMk (M : CompactGENR K) (X : CompactGENR G) :
    M.powerProduct ρ X → PowerQuotient ρ M X :=
  fun p : M × (ι → X) => PowerQuotient.mk p.1 p.2

/-- The projection `M × X^ι → (M × X^ι)/K` is compatible with the actions of `K × G` and `G`. -/
theorem CompactGENR.powerProductMk_smul (M : CompactGENR K) (X : CompactGENR G) (γ : K × G)
    (p : M.powerProduct ρ X) :
    M.powerProductMk ρ X (γ • p) = MonoidHom.snd K G γ • M.powerProductMk ρ X p := by
  obtain ⟨(m : M), (z : ι → X)⟩ := p
  change PowerQuotient.mk (γ.1 • m) (fun i => γ.2 • z ((ρ γ.1)⁻¹ i)) =
    (PowerQuotient.mk m (γ.2 • z) : PowerQuotient ρ M X)
  refine (PowerQuotient.mk_smul (M := M) γ.1 m _).trans (congrArg _ (funext fun i => ?_))
  change γ.2 • z ((ρ γ.1)⁻¹ (ρ γ.1 i)) = γ.2 • z i
  rw [Perm.inv_def, Equiv.symm_apply_apply]

/-- The fibres of the projection `M × X^ι → (M × X^ι)/K` are the orbits of `K`. -/
theorem CompactGENR.powerProductMk_eq (M : CompactGENR K) (X : CompactGENR G)
    (p p' : M.powerProduct ρ X) (h : M.powerProductMk ρ X p = M.powerProductMk ρ X p') :
    ∃ γ : K × G, MonoidHom.snd K G γ = 1 ∧ γ • p = p' := by
  obtain ⟨(m : M), (z : ι → X)⟩ := p
  obtain ⟨(m' : M), (z' : ι → X)⟩ := p'
  obtain ⟨k, hk, hz⟩ : ∃ k : K, m' = (k • m : M) ∧
      ∀ i, z' (ρ k i) = z i := (PowerQuotient.mk_eq_mk (M := M)).1 h
  refine ⟨(k, 1), rfl, Prod.ext hk.symm (funext fun i => ?_)⟩
  change (1 : G) • z ((ρ k)⁻¹ i) = z' i
  rw [one_smul, ← hz, Perm.inv_def, Equiv.apply_symm_apply]

/-- **The `G`-space `(M × X^ι)/K`** (tom Dieck, *Transformation Groups*, (2.19) (p. 246)) for a
compact `K`-ENR `M` and a compact `G`-ENR `X`. -/
def CompactGENR.powerQuotient (M : CompactGENR K) (X : CompactGENR G) : CompactGENR G where
  carrier := PowerQuotient ρ M X
  str := inferInstance
  compact := inferInstance
  isGENR := (M.powerProduct ρ X).isGENR.of_quotientMap (φ := MonoidHom.snd K G)
    (isFiniteDimRealLieGroup_prod isFiniteDimRealLieGroup_of_finite hG.out) hG.out
    continuous_snd Prod.snd_surjective (PowerQuotient.isQuotientMap_mk (M := M))
    (M.powerProductMk_smul ρ X) (M.powerProductMk_eq ρ X)

end Retracts

namespace LieBurnsideRing

variable {K G ι : Type} [Group K] [Finite K] [TopologicalSpace K] [DiscreteTopology K]
  [Finite ι] (ρ : K →* Perm ι) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-! ### The operation -/

variable (K G) in
/-- **The homomorphism `q : A(K × G) → A(G)`, `[T] ↦ [T/K]`** for a finite group `K` (tom Dieck,
*Transformation Groups*, proof of (2.19) (p. 246)). -/
def orbitSpaceHom : LieBurnsideRing (K × G) →+ LieBurnsideRing G :=
  finiteQuotient (MonoidHom.snd K G) continuous_snd Prod.snd_surjective

/-- **The operation `A(K) × A(G) → A(G)`** induced by `(M, X) ↦ (M × X^ι)/K` (tom Dieck,
*Transformation Groups*, (2.19) (p. 246)): `(a, b) ↦ q(p^* a · w(b))`, where `p : K × G → K` is the
projection, `w : A(G) → A(K × G)` is induced by `X ↦ X^ι` and `q : A(K × G) → A(G)` by `T ↦ T/K`. It
is additive in `a`. -/
def powerOperation (b : LieBurnsideRing G) : LieBurnsideRing K →+ LieBurnsideRing G :=
  (orbitSpaceHom K G).comp ((AddMonoidHom.mulRight (finitePower ρ b)).comp
    (res (MonoidHom.fst K G) continuous_monoidHom_fst).toAddMonoidHom)

/-- The definition of the operation. -/
theorem powerOperation_apply (a : LieBurnsideRing K) (b : LieBurnsideRing G) :
    powerOperation ρ b a =
      orbitSpaceHom K G
        (res (MonoidHom.fst K G) continuous_monoidHom_fst a * finitePower ρ b) := rfl

/-- **`[M] · [X] = [(M × X^ι)/K]`** (tom Dieck, *Transformation Groups*, (2.19) (p. 246)), for a
compact `K`-ENR `M` and a compact `G`-ENR `X`. -/
theorem powerOperation_ofGENR (M : CompactGENR K) (X : CompactGENR G) :
    powerOperation ρ (ofGENR X) (ofGENR M) = ofGENR (M.powerQuotient ρ X) := by
  rw [powerOperation_apply, res_ofGENR, finitePower_ofGENR, ← ofGENR_prod]
  exact finiteQuotient_of_quotientMap _ _ _ (X := M.powerProduct ρ X)
    (Z := M.powerQuotient ρ X) (q := M.powerProductMk ρ X)
    (PowerQuotient.isQuotientMap_mk (M := M))
    (M.powerProductMk_smul ρ X) (M.powerProductMk_eq ρ X)

/-! ### Finite groups -/

section Finite

/-- The isomorphism between the two Burnside rings of a finite group maps the class of a finite set
to the class of this set as a compact ENR. -/
theorem finiteEquiv_classOf (M : Type) [MulAction K M] [Finite M] [TopologicalSpace M]
    [DiscreteTopology M] :
    finiteEquiv K (BurnsideRing.classOf M) = ofGENR (CompactGENR.ofFinite M) :=
  ext_mark fun H => by
    rw [mark_finiteEquiv, BurnsideRing.mark_classOf, mark_ofGENR]
    exact (fixedEulerChar_eq_card (X := M) H.toSubgroup).symm

variable [Finite G] [DiscreteTopology G]

omit [IsTopologicalGroup G] in
/-- The power operation is polynomial for a finite group `G`. -/
theorem isPolynomialMap_finitePower : BurnsideRing.IsPolynomialMap fun x : BurnsideRing G =>
    (finiteEquiv (K × G)).symm (finitePower ρ (finiteEquiv G x)) := fun H => by
  let H' : SubgroupSpace (K × G) := .mk H (isClosed_discrete _)
  let _ := Fintype.ofFinite (orbitRel.Quotient (permImage ρ H'.toSubgroup) ι)
  have h : ∀ x : BurnsideRing G, (BurnsideRing.mark H ((finiteEquiv (K × G)).symm
      (finitePower ρ (finiteEquiv G x))) : ℚ) = ∏ ω : orbitRel.Quotient (permImage ρ H'.toSubgroup)
        ι, (BurnsideRing.mark (powerStabilizerSpace ρ H' ω.out).toSubgroup x : ℚ) := fun x => by
    have h₁ := mark_finiteEquiv H' ((finiteEquiv (K × G)).symm (finitePower ρ (finiteEquiv G x)))
    rw [RingEquiv.apply_symm_apply, mark_finitePower, finprod_eq_prod_of_fintype] at h₁
    rw [show BurnsideRing.mark H _ = _ from h₁.symm, Int.cast_prod]
    exact Finset.prod_congr rfl fun ω _ => by rw [mark_finiteEquiv]
  simp only [h]
  convert (groupPolynomialFunctions (BurnsideRing G)).prod_mem (t := Finset.univ)
    (f := fun (ω : orbitRel.Quotient (permImage ρ H'.toSubgroup) ι) (x : BurnsideRing G) =>
      (BurnsideRing.mark (powerStabilizerSpace ρ H' ω.out).toSubgroup x : ℚ))
    (fun ω _ => cast_mem_groupPolynomialFunctions
      (BurnsideRing.mark_mem_integralPolynomialFunctions _)) using 1
  funext x
  rw [Finset.prod_apply]

/-- **The operation for a finite group `G`**: it is the operation defined by finite sets. -/
theorem finiteEquiv_powerQuotient (a : BurnsideRing K) (b : BurnsideRing G) :
    finiteEquiv G (BurnsideRing.powerQuotient ρ a b) =
      powerOperation ρ (finiteEquiv G b) (finiteEquiv K a) := by
  rw [← RingEquiv.eq_symm_apply]
  refine (congrFun (congrFun (BurnsideRing.powerQuotient_unique ρ (fun a b => (finiteEquiv G).symm
    (powerOperation ρ (finiteEquiv G b) (finiteEquiv K a))) ?_ ?_ ?_) a) b).symm
  · intro a a' b
    simp only [map_add]
  · intro a
    let q : BurnsideRing (K × G) →+ BurnsideRing G :=
      ((finiteEquiv G).symm.toRingHom.toAddMonoidHom.comp (orbitSpaceHom K G)).comp
        (finiteEquiv (K × G)).toRingHom.toAddMonoidHom
    have h := (BurnsideRing.isPolynomialMap_addHom q).comp
      ((BurnsideRing.isPolynomialMap_const (G := G) ((finiteEquiv (K × G)).symm
        (res (MonoidHom.fst K G) continuous_monoidHom_fst (finiteEquiv K a)))).mul
          (isPolynomialMap_finitePower ρ))
    convert h using 1
    funext b
    change _ = (finiteEquiv G).symm (orbitSpaceHom K G (finiteEquiv (K × G) (_ * _)))
    rw [map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    rfl
  · intro c d
    let _ : TopologicalSpace (BurnsideRing.realization c) := ⊥
    let _ : TopologicalSpace (BurnsideRing.realization d) := ⊥
    have : DiscreteTopology (BurnsideRing.realization c) := ⟨rfl⟩
    have : DiscreteTopology (BurnsideRing.realization d) := ⟨rfl⟩
    have : DiscreteTopology (PowerQuotient ρ (BurnsideRing.realization c)
        (BurnsideRing.realization d)) := discreteTopology_iff_forall_isOpen.2 fun s =>
          PowerQuotient.isQuotientMap_mk.isOpen_preimage.1 (isOpen_discrete _)
    rw [RingEquiv.symm_apply_eq, finiteEquiv_classOf, finiteEquiv_classOf, finiteEquiv_classOf,
      powerOperation_ofGENR]
    rfl

end Finite

end LieBurnsideRing

/-! ### Powers modulo groups of permutations -/

/-- Two quotients of a space with the same fibre relation are homeomorphic. -/
theorem _root_.Topology.IsQuotientMap.exists_homeomorph {E A B : Type*} [TopologicalSpace E]
    [TopologicalSpace A] [TopologicalSpace B] {p : E → A} {q : E → B} (hp : IsQuotientMap p)
    (hq : IsQuotientMap q) (h : ∀ x y, p x = p y ↔ q x = q y) :
    ∃ e : A ≃ₜ B, ∀ x, e (p x) = q x := by
  have h₁ : ∀ x, q (Function.surjInv hp.surjective (p x)) = q x := fun x =>
    (h _ _).1 (Function.surjInv_eq hp.surjective _)
  have h₂ : ∀ x, p (Function.surjInv hq.surjective (q x)) = p x := fun x =>
    (h _ _).2 (Function.surjInv_eq hq.surjective _)
  refine ⟨{ toFun := fun a => q (Function.surjInv hp.surjective a)
            invFun := fun b => p (Function.surjInv hq.surjective b)
            left_inv := fun a => ?_
            right_inv := fun b => ?_
            continuous_toFun := hp.continuous_iff.2 (hq.continuous.congr fun x => (h₁ x).symm)
            continuous_invFun := hq.continuous_iff.2 (hp.continuous.congr fun x => (h₂ x).symm) },
    h₁⟩
  · obtain ⟨x, rfl⟩ := hp.surjective a
    exact (congrArg (fun b => p (Function.surjInv hq.surjective b)) (h₁ x)).trans (h₂ x)
  · obtain ⟨x, rfl⟩ := hq.surjective b
    exact (congrArg (fun a => q (Function.surjInv hp.surjective a)) (h₂ x)).trans (h₁ x)

section Permutation

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] {r : ℕ}

/-- **The `G`-homeomorphism `(S_r/Q × X^r)/S_r ≅ X^r/Q`** (tom Dieck, *Transformation Groups*,
(2.20) (p. 246)). -/
theorem exists_homeomorph_permutationPower (Q : Subgroup (Perm (Fin r)))
    [TopologicalSpace (Perm (Fin r))] [DiscreteTopology (Perm (Fin r))]
    [TopologicalSpace (Perm (Fin r) ⧸ Q)] [DiscreteTopology (Perm (Fin r) ⧸ Q)]
    (X : CompactGENR G) :
    ∃ e : (CompactGENR.ofFinite (Perm (Fin r) ⧸ Q)).powerQuotient (MonoidHom.id (Perm (Fin r)))
      X ≃ₜ PermutationPower Q X, ∀ (g : G) y, e (g • y) = g • e y := by
  let Z := (CompactGENR.ofFinite (Perm (Fin r) ⧸ Q)).powerQuotient (MonoidHom.id (Perm (Fin r))) X
  have := Z.isGENR.isENR.metrizableSpace
  let p : (Fin r → X) → Z := fun z => PowerQuotient.mk ((1 : Perm (Fin r)) : Perm (Fin r) ⧸ Q) z
  have hp : Continuous p :=
    PowerQuotient.isQuotientMap_mk.continuous.comp (continuous_const.prodMk continuous_id)
  have hps : Function.Surjective p := fun y => by
    obtain ⟨m, z, rfl⟩ := PowerQuotient.mk_surjective y
    induction m using QuotientGroup.induction_on with | H σ => ?_
    refine ⟨z ∘ σ, PowerQuotient.mk_eq_mk.2 ⟨σ, ?_, fun _ => rfl⟩⟩
    change (σ : Perm (Fin r) ⧸ Q) = ((σ * 1 : Perm (Fin r)) : Perm (Fin r) ⧸ Q)
    rw [mul_one]
  obtain ⟨e, he⟩ := (hp.isClosedMap.isQuotientMap hp hps).exists_homeomorph
    (PermutationPower.isQuotientMap_mk (Q := Q) (X := X)) fun z z' => by
      refine PowerQuotient.mk_eq_mk.trans (Iff.trans (exists_congr fun k => ?_)
        PermutationPower.mk_eq_mk.symm)
      refine and_congr ?_ Iff.rfl
      change ((1 : Perm (Fin r)) : Perm (Fin r) ⧸ Q) = ((k * 1 : Perm (Fin r)) : Perm (Fin r) ⧸ Q)
        ↔ k ∈ Q
      rw [QuotientGroup.eq, inv_one, one_mul, mul_one]
  refine ⟨e, fun g y => ?_⟩
  obtain ⟨z, rfl⟩ := hps y
  exact (he (g • z)).trans (congrArg (g • ·) (he z).symm)

/-- **The `G`-space `X^r/Q`** (tom Dieck, *Transformation Groups*, (2.20) (p. 246)) for a subgroup
`Q` of the symmetric group `S_r` and a compact `G`-ENR `X`. -/
def CompactGENR.permutationPower (Q : Subgroup (Perm (Fin r))) (X : CompactGENR G) :
    CompactGENR G where
  carrier := PermutationPower Q X
  str := inferInstance
  compact := inferInstance
  isGENR := by
    let _ : TopologicalSpace (Perm (Fin r)) := ⊥
    let _ : TopologicalSpace (Perm (Fin r) ⧸ Q) := ⊥
    have : DiscreteTopology (Perm (Fin r)) := ⟨rfl⟩
    have : DiscreteTopology (Perm (Fin r) ⧸ Q) := ⟨rfl⟩
    obtain ⟨e, he⟩ := exists_homeomorph_permutationPower Q X
    exact IsGENR.of_homeomorph (CompactGENR.isGENR _) e he

/-- **`[S_r/Q] · [X] = [X^r/Q]`** (tom Dieck, *Transformation Groups*, (2.20) (p. 246)). -/
theorem LieBurnsideRing.powerOperation_quotient [T2Space G] (Q : Subgroup (Perm (Fin r)))
    [TopologicalSpace (Perm (Fin r))] [DiscreteTopology (Perm (Fin r))] (X : CompactGENR G) :
    powerOperation (MonoidHom.id (Perm (Fin r))) (ofGENR X)
      (finiteEquiv _ (BurnsideRing.classOf (Perm (Fin r) ⧸ Q))) =
        ofGENR (X.permutationPower Q) := by
  let _ : TopologicalSpace (Perm (Fin r) ⧸ Q) := ⊥
  have : DiscreteTopology (Perm (Fin r) ⧸ Q) := ⟨rfl⟩
  rw [finiteEquiv_classOf, powerOperation_ofGENR]
  obtain ⟨e, he⟩ := exists_homeomorph_permutationPower Q X
  exact ofGENR_eq_iff.2 fun H _ => fixedEulerChar_congr H e he

end Permutation

end TopComb
