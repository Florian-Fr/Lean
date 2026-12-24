module

public import TopComb.BurnsideRingLie.Restriction.MultiplicativeDegrees
public import TopComb.BurnsideRingLie.Restriction.SymmetricOperations

/-!
# Chapter IV, Section 2: operations on the Burnside ring of a compact Lie group

T. tom Dieck, *Transformation Groups*, IV (2.18)–(2.21), pp. 245–247, and the remarks on the
isomorphisms `I_G` and the maps (2.12), (2.13) and (2.17), pp. 244–245, for a compact Lie group `G`.
The case of finite groups is in `TomDieck.ChapterIV.Section2`,
`TomDieck.ChapterIV.Section2Operations` and `TomDieck.ChapterIV.Section2StemMaps`; (2.12)–(2.14) and
(2.16) for compact Lie groups are in `TomDieck.ChapterIV.Section2LieGroups`.

* `A(G)` is `TopComb.LieBurnsideRing G`, `φ_H` is `LieBurnsideRing.mark H`, and the class `[X]` of a
  compact `G`-ENR `X` is `LieBurnsideRing.ofGENR X`. All elements of `A(G)` are of the form `[X]`,
  so that a map on `A(G)` is determined by its values on the elements `[X]`.
* `S_r` is the symmetric group `Equiv.Perm (Fin r)`, with the discrete topology. Its Burnside ring
  is `BurnsideRing S_r`, given by finite `S_r`-sets; it is isomorphic to `LieBurnsideRing S_r`,
  given by compact `S_r`-ENRs, by `LieBurnsideRing.finiteEquiv`.
* `(M × X^r)/S_r` is `M.powerQuotient (MonoidHom.id S_r) X`, and `X^r/Π` is `X.permutationPower Π`.
* `A = ⨁_{r ≥ 0} A(S_r)` is `BurnsideRing.SymmetricBurnsideRing`, with the product `∘`; `a * c` is
  `plethysmHom c a`, and `a · b` is `LieBurnsideRing.symmetricOperation b a`.
* For a pointed `G`-map `f : S^V → S^V`, `d_H[f] = deg f^H` is `sphereFixedDegree f H`. The relation
  `LieBurnsideRing.HasMarkDegrees x f` says that `V^H ≠ 0` and `d_H[f] = φ_H(x)` for all closed
  subgroups `H` of `G`. As `d_H I_G = φ_H`, it expresses `I_G(x) = [f]`.
* For a closed subgroup `K` of finite index and a representation `V` of `K`, `FiniteIndexRep K V` is
  the representation `m V = Hom_K(G, V)`, and `finiteIndexSphereMap f` is `m f : S^{m V} → S^{m V}`.
-/

@[expose] public section

open MulAction Equiv TopComb TopComb.LieBurnsideRing Topology OnePoint
open TopComb.BurnsideRing.SymmetricBurnsideRing (of plethysmHom)

namespace TomDieck

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-! ### (2.18) -/

/-- **IV(2.18), Proposition** (p. 245) for a surjective homomorphism `φ : Γ → G` of compact Lie
groups with finite kernel `L`: the assignment `X ↦ X/L` induces a map `A(Γ) → A(G)`. The `G`-space
`X/L` is any compact `G`-ENR `Z` with a quotient map `q : X → Z` which satisfies
`q(γ x) = φ(γ) q(x)` and whose fibres are the orbits of `L`; such a `Z` exists for every compact
`Γ`-ENR `X`. The map is a homomorphism of groups. -/
theorem proposition_IV_2_18_lie_hom {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ]
    [Fact (TopologicalGroup.IsFiniteDimRealLieGroup Γ)] (φ : Γ →* G) (hφ : Continuous φ)
    (hφs : Function.Surjective φ) [Finite φ.ker] :
    (∃ f : LieBurnsideRing Γ →+ LieBurnsideRing G,
      ∀ (X : CompactGENR Γ) (Z : CompactGENR G) (q : X → Z), IsQuotientMap q →
        (∀ γ x, q (γ • x) = φ γ • q x) → (∀ x y, q x = q y → ∃ γ, φ γ = 1 ∧ γ • x = y) →
        f (ofGENR X) = ofGENR Z) ∧
    ∀ X : CompactGENR Γ, ∃ (Z : CompactGENR G) (q : X → Z), IsQuotientMap q ∧
      (∀ γ x, q (γ • x) = φ γ • q x) ∧ ∀ x y, q x = q y → ∃ γ, φ γ = 1 ∧ γ • x = y := by
  refine ⟨⟨finiteQuotient φ hφ hφs, fun X Z q hq h1 h2 =>
    finiteQuotient_of_quotientMap φ hφ hφs hq h1 h2⟩, fun X => ?_⟩
  let _ := kernelQuotientAction hφs X
  refine ⟨X.kernelQuotient Fact.out hG.out φ hφ hφs, Quotient.mk (orbitRel φ.ker X),
    isQuotientMap_quotient_mk', fun γ x => (kernelQuotientAction_smul hφs X γ x).symm,
    fun x y hxy => ?_⟩
  obtain ⟨n, hn⟩ := Quotient.exact hxy.symm
  exact ⟨n, n.2, hn⟩

/-- **IV(2.18), Proposition** (p. 245) for a finite normal subgroup `L` of a compact Lie group `G`:
the assignment `X ↦ X/L` induces a homomorphism `A(G) → A(G/L)`. -/
theorem proposition_IV_2_18_lie (L : Subgroup G) [L.Normal] [Finite L] :
    haveI : IsClosed (L : Set G) := (Set.toFinite (L : Set G)).isClosed
    haveI : Fact (TopologicalGroup.IsFiniteDimRealLieGroup (G ⧸ L)) :=
      ⟨isFiniteDimRealLieGroup_quotient hG.out this⟩
    ∃ f : LieBurnsideRing G →+ LieBurnsideRing (G ⧸ L),
      ∀ (X : CompactGENR G) (Z : CompactGENR (G ⧸ L)) (q : X → Z), IsQuotientMap q →
        (∀ (g : G) x, q (g • x) = (g : G ⧸ L) • q x) →
        (∀ x y, q x = q y → ∃ l ∈ L, l • x = y) → f (ofGENR X) = ofGENR Z := by
  have h : IsClosed (L : Set G) := (Set.toFinite (L : Set G)).isClosed
  have : Fact (TopologicalGroup.IsFiniteDimRealLieGroup (G ⧸ L)) :=
    ⟨isFiniteDimRealLieGroup_quotient hG.out h⟩
  have : Finite (QuotientGroup.mk' L).ker := by rw [QuotientGroup.ker_mk']; infer_instance
  obtain ⟨⟨f, hf⟩, -⟩ := proposition_IV_2_18_lie_hom (QuotientGroup.mk' L)
    QuotientGroup.continuous_mk QuotientGroup.mk_surjective
  refine ⟨f, fun X Z q hq h1 h2 => hf X Z q hq h1 fun x y hxy => ?_⟩
  obtain ⟨l, hl, h⟩ := h2 x y hxy
  exact ⟨l, (QuotientGroup.eq_one_iff l).2 hl, h⟩

/-- **The condition in (2.18)** that `L` is finite: for an infinite compact Lie group `G` and
`L = G` the assignment `X ↦ X/G` does not induce a map `A(G) → A(1) = ℤ`, `[X] ↦ χ(X/G)`. The class
of the `G`-space `G` is `0`, and `χ(G/G) = 1`. -/
theorem remark_IV_2_18_lie [Infinite G] : ¬ ∃ f : LieBurnsideRing G → ℤ, ∀ X : CompactGENR G,
    f (ofGENR X) = Cech.eulerChar (orbitRel.Quotient G X) ∅ := by
  rintro ⟨f, hf⟩
  have hcl : IsClosed (((⊥ : Subgroup G) : Set G)) := by simp
  have hinf : Infinite (NormalizerQuotient (⊥ : Subgroup G)) := by
    have hn : Subgroup.normalizer ((⊥ : Subgroup G) : Set G) = ⊤ := Subgroup.normalizer_eq_top _
    have h : Nat.card (NormalizerQuotient (⊥ : Subgroup G)) = Nat.card G := by
      change ((⊥ : Subgroup G).subgroupOf
        (Subgroup.normalizer ((⊥ : Subgroup G) : Set G))).index = _
      rw [Subgroup.bot_subgroupOf, Subgroup.index_bot, hn]
      exact Nat.card_congr Subgroup.topEquiv.toEquiv
    rw [Nat.card_eq_zero_of_infinite (α := G), Nat.card_eq_zero] at h
    exact h.resolve_left (not_isEmpty_of_nonempty _)
  let _ : MulAction G PEmpty :=
    { smul := fun _ x => x, one_smul := fun x => x.elim, mul_smul := fun _ _ x => x.elim }
  let X : CompactGENR G := .orbit hG.out ⊥ hcl
  let Y : CompactGENR G := ⟨PEmpty, Or.inl inferInstance⟩
  have hXY : ofGENR X = ofGENR Y := ofGENR_eq_iff.2 fun H _ =>
    (eulerChar_fixedSubMulAction_quotient_eq_zero hG.out hcl H).trans
      (Cech.eulerChar_of_isEmpty _ _).symm
  have h1 := hf X
  have h2 := hf Y
  have hE : IsEmpty (orbitRel.Quotient G Y) := ⟨Quotient.ind fun x : PEmpty => x.elim⟩
  rw [hXY, h2, Cech.eulerChar_of_isEmpty] at h1
  have : Subsingleton (orbitRel.Quotient G X) :=
    (pretransitive_iff_subsingleton_quotient G (G ⧸ (⊥ : Subgroup G))).1 inferInstance
  have : Nonempty (orbitRel.Quotient G X) := ⟨Quotient.mk _ ((1 : G) : G ⧸ (⊥ : Subgroup G))⟩
  rw [(Cech.eulerChar_of_finite (orbitRel.Quotient G X)).2, Nat.card_unique] at h1
  exact zero_ne_one h1

/-! ### (2.19) and (2.20) -/

/-- **IV(2.19), Proposition** (p. 245): the assignment `(M, X) ↦ (M × X^r)/S_r` induces a map
`A(S_r) × A(G) → A(G)`, for compact `S_r`-ENRs `M` and compact `G`-ENRs `X`. It is additive in the
first variable. -/
theorem proposition_IV_2_19_lie (r : ℕ) [TopologicalSpace (Perm (Fin r))]
    [DiscreteTopology (Perm (Fin r))] :
    ∃ f : LieBurnsideRing (Perm (Fin r)) → LieBurnsideRing G → LieBurnsideRing G,
      (∀ (M : CompactGENR (Perm (Fin r))) (X : CompactGENR G),
        f (ofGENR M) (ofGENR X) = ofGENR (M.powerQuotient (MonoidHom.id (Perm (Fin r))) X)) ∧
      (∀ a a' b, f (a + a') b = f a b + f a' b) ∧
      ∀ f' : LieBurnsideRing (Perm (Fin r)) → LieBurnsideRing G → LieBurnsideRing G,
        (∀ (M : CompactGENR (Perm (Fin r))) (X : CompactGENR G), f' (ofGENR M) (ofGENR X) =
          ofGENR (M.powerQuotient (MonoidHom.id (Perm (Fin r))) X)) → f' = f := by
  refine ⟨fun a b => powerOperation (MonoidHom.id _) b a, fun M X => powerOperation_ofGENR _ M X,
    fun a a' b => map_add _ a a', fun f' h => funext fun a => funext fun b => ?_⟩
  obtain ⟨M, rfl⟩ := ofGENR_surjective a
  obtain ⟨X, rfl⟩ := ofGENR_surjective b
  rw [h, powerOperation_ofGENR]

/-- **IV(2.19)**, the construction of the proof (pp. 245–246): the map is the composite
`q ∘ m ∘ (p × w)`, where `p : A(S_r) → A(S_r × G)` is the restriction along the projection,
`w : A(G) → A(S_r × G)` sends `[X]` to `[X^r]`, `m` is the product, and
`q : A(S_r × G) → A(G)` is the map `[T] ↦ [T/S_r]` of (2.18). The map `w` preserves products. -/
theorem proposition_IV_2_19_lie_composition (r : ℕ) [TopologicalSpace (Perm (Fin r))]
    [DiscreteTopology (Perm (Fin r))] :
    ∃ (w : LieBurnsideRing G →* LieBurnsideRing (Perm (Fin r) × G))
      (q : LieBurnsideRing (Perm (Fin r) × G) →+ LieBurnsideRing G),
      (∀ X : CompactGENR G,
        w (ofGENR X) = ofGENR (X.finitePower (MonoidHom.id (Perm (Fin r))))) ∧
      (∀ (T : CompactGENR (Perm (Fin r) × G)) (Z : CompactGENR G) (p : T → Z), IsQuotientMap p →
        (∀ (γ : Perm (Fin r) × G) x, p (γ • x) = γ.2 • p x) →
        (∀ x y, p x = p y → ∃ s : Perm (Fin r), (s, (1 : G)) • x = y) →
        q (ofGENR T) = ofGENR Z) ∧
      ∀ (M : CompactGENR (Perm (Fin r))) (X : CompactGENR G),
        ofGENR (M.powerQuotient (MonoidHom.id (Perm (Fin r))) X) =
          q (res (MonoidHom.fst (Perm (Fin r)) G) continuous_monoidHom_fst (ofGENR M) *
            w (ofGENR X)) := by
  refine ⟨{ toFun := finitePower (MonoidHom.id (Perm (Fin r)))
            map_one' := finitePower_one _
            map_mul' := finitePower_mul _ }, orbitSpaceHom (Perm (Fin r)) G,
    finitePower_ofGENR _, fun T Z p hp h1 h2 => ?_, fun M X => ?_⟩
  · refine finiteQuotient_of_quotientMap (MonoidHom.snd (Perm (Fin r)) G) continuous_snd
      Prod.snd_surjective hp h1 fun x y hxy => ?_
    obtain ⟨s, hs⟩ := h2 x y hxy
    exact ⟨(s, 1), rfl, hs⟩
  · exact (powerOperation_ofGENR (MonoidHom.id _) M X).symm

/-- **IV(2.20), Proposition** (p. 246): for a subgroup `Π ≤ S_r` the assignment `X ↦ X^r/Π` induces
a map `A(G) → A(G)`. It is `b ↦ [S_r/Π] · b`. -/
theorem proposition_IV_2_20_lie {r : ℕ} (Q : Subgroup (Perm (Fin r))) :
    ∃ f : LieBurnsideRing G → LieBurnsideRing G,
      (∀ X : CompactGENR G, f (ofGENR X) = ofGENR (X.permutationPower Q)) ∧
      (∀ b, f b = symmetricAction (r := r) b (BurnsideRing.classOf (Perm (Fin r) ⧸ Q))) ∧
      ∀ f' : LieBurnsideRing G → LieBurnsideRing G,
        (∀ X : CompactGENR G, f' (ofGENR X) = ofGENR (X.permutationPower Q)) → f' = f := by
  refine ⟨permutationPower Q, permutationPower_ofGENR Q, fun _ => rfl,
    fun f' h => funext fun b => ?_⟩
  obtain ⟨X, rfl⟩ := ofGENR_surjective b
  rw [h, permutationPower_ofGENR]

/-! ### (2.21) -/

/-- **IV(2.21), Proposition** (pp. 246–247), the operations on `A(G)`. For `b ∈ A(G)` there is a
homomorphism of rings `A → A(G)`, `a ↦ a · b`, with `[M] · [X] = [(M × X^r)/S_r]` for finite
`S_r`-sets `M` and compact `G`-ENRs `X`. Moreover `(a₁ ∘ a₂) · b = (a₁ · b)(a₂ · b)` and
`(a₁ * a₂) · b = a₁ · (a₂ · b)`, for `a₁ ∈ A` and, in the second identity, `a₂ ∈ A(S_s)`. The
ring `A`, given by the finite groups `S_r`, is described in
`TomDieck.proposition_IV_2_21_ring`. -/
theorem proposition_IV_2_21_lie :
    (∀ (r : ℕ) [TopologicalSpace (Perm (Fin r))] [DiscreteTopology (Perm (Fin r))] (M : Type)
      [MulAction (Perm (Fin r)) M] [Finite M] [TopologicalSpace M] [DiscreteTopology M]
      (X : CompactGENR G), symmetricOperation (ofGENR X) (of r (BurnsideRing.classOf M)) =
        ofGENR ((CompactGENR.ofFinite M).powerQuotient (MonoidHom.id (Perm (Fin r))) X)) ∧
    (∀ (b : LieBurnsideRing G) (a₁ a₂ : BurnsideRing.SymmetricBurnsideRing),
      symmetricOperation b (a₁ * a₂) = symmetricOperation b a₁ * symmetricOperation b a₂) ∧
    ∀ (b : LieBurnsideRing G) (a₁ : BurnsideRing.SymmetricBurnsideRing) {s : ℕ}
      (a₂ : BurnsideRing (Perm (Fin s))), symmetricOperation b (plethysmHom a₂ a₁) =
        symmetricOperation (symmetricOperation b (of s a₂)) a₁ :=
  ⟨fun _ _ _ M _ _ _ _ X => (symmetricOperation_of _ _ _).trans (setOperation_classOf _ M X),
    fun b => map_mul (symmetricOperation b), fun b a₁ s a₂ => by
      rw [symmetricOperation_plethysmHom, symmetricOperation_of]⟩

/-- **IV(2.21)**, the units: `1 · b = 1` for `1 ∈ A(S_0)`, `1 · b = b` for `1 ∈ A(S_1)`, and
`[S_r] · b = b^r`. -/
theorem remark_IV_2_21_lie (b : LieBurnsideRing G) :
    symmetricOperation b (of 0 1) = 1 ∧ symmetricOperation b (of 1 1) = b ∧
      ∀ r : ℕ, symmetricOperation b (of r (BurnsideRing.classOf (Perm (Fin r)))) = b ^ r :=
  ⟨(symmetricOperation_of _ _ _).trans (symmetricAction_one_zero b),
    (symmetricOperation_of _ _ _).trans (symmetricAction_one_one b),
    fun _ => (symmetricOperation_of _ _ _).trans (symmetricAction_classOf_perm b)⟩

/-! ### The isomorphisms `I_G` and the maps (2.12), (2.13) -/

section Index

attribute [local instance] realSMulCommClass_of_complex

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [DistribMulAction G V] [SMulCommClass G ℂ V]

/-- **The relation `d_H[f] = φ_H(x)` for all `H`** (p. 244), for a pointed `G`-map `f : S^V → S^V`
and `x ∈ A(G)`: `f` determines `x`, and for a finite group `G` the relation means that
`I_G(x) = [f]`. -/
theorem index_IV_2_lie :
    (∀ (f : SphereSelfMap G V) (x y : LieBurnsideRing G), HasMarkDegrees x f →
      HasMarkDegrees y f → x = y) ∧
    ∀ [Finite G] [DiscreteTopology G] (f : SphereSelfMap G V) (x : BurnsideRing G),
      (∀ H : Subgroup G, 0 < Module.finrank ℝ (repFixed V H)) →
        (HasMarkDegrees (finiteEquiv G x) f ↔ burnsideStemEquiv G x = stemClass f) :=
  ⟨fun _ _ _ h1 h2 => h1.unique h2, fun f x hV => hasMarkDegrees_finiteEquiv_iff x f hV⟩

/-- **`I_G` and the restriction (2.12)** (p. 244), for a continuous homomorphism `α : K → G` of
compact Lie groups: if the degrees of the pointed `G`-map `f : S^V → S^V` are the numbers `φ_H(x)`,
`x ∈ A(G)`, then the degrees of `f`, considered as a `K`-map of the sphere of `α^*V`, are the
numbers `φ_L(α^*(x))`. -/
theorem restriction_index_IV_2_lie {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] [Fact (TopologicalGroup.IsFiniteDimRealLieGroup K)] (α : K →* G)
    (hα : Continuous α) (x : LieBurnsideRing G) (f : SphereSelfMap G V) (h : HasMarkDegrees x f) :
    HasMarkDegrees (res α hα x) (SphereSelfMap.pullback α f) := h.res α hα

/-- **`I_G` and the fixed points (2.13)** (p. 244), for a closed subgroup `H` of `G`. Let the linear
map `ι : U → V` identify the representation `U` of `WH = NH/H` with `V^H`, and let
`f₀ : S^U → S^U` be the map which `f` induces on `(S^V)^H`. If the degrees of `f` are the numbers
`φ_K(x)`, `x ∈ A(G)`, then the degrees of `f₀` are the numbers `φ_L` of the image of `x` in
`A(WH)`. -/
theorem fixedPoints_index_IV_2_lie (H : SubgroupSpace G) {U : Type} [NormedAddCommGroup U]
    [NormedSpace ℂ U] [FiniteDimensional ℂ U] [DistribMulAction (NormalizerQuotient H.toSubgroup) U]
    [SMulCommClass (NormalizerQuotient H.toSubgroup) ℂ U] (ι : U →ₗ[ℂ] V)
    (hι : IsFixedRep H.toSubgroup.normalizerQuotientMk ι) (x : LieBurnsideRing G)
    (f : SphereSelfMap G V) (f₀ : SphereSelfMap (NormalizerQuotient H.toSubgroup) U)
    (hf : ∀ u, OnePoint.map ι (f₀.1 u) = f.1 (OnePoint.map ι u)) (h : HasMarkDegrees x f) :
    HasMarkDegrees (weylFixed H x) f₀ := h.weylFixed H hι hf

/-- **IV(2.17)** (p. 245), `I_G` and the multiplicative induction (2.16), for a closed subgroup `K`
of finite index in a compact Lie group `G`. A pointed `K`-map `f : S^V → S^V` induces the pointed
`G`-map `m f : S^{m V} → S^{m V}`, which on functions `y : G → S^V` is `y ↦ f ∘ y`. If the degrees
of `f` are the numbers `φ_L(x)`, `x ∈ A(K)`, then the degrees of `m f` are the numbers
`φ_H(m_K^G(x))`. -/
theorem display_IV_2_17_lie (K : SubgroupSpace G) [K.toSubgroup.FiniteIndex] {U : Type}
    [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
    [DistribMulAction K.toSubgroup U] [SMulCommClass K.toSubgroup ℂ U]
    (f : SphereSelfMap K.toSubgroup U) :
    (∀ (y : Coinduced K.toSubgroup (OnePoint U)),
      (finiteIndexSphereMap f).1 (finiteIndexProj y) =
        finiteIndexProj (SmashInduced.post f.1 f.1.map_smul y)) ∧
    ∀ x : LieBurnsideRing K.toSubgroup, HasMarkDegrees x f →
      HasMarkDegrees (mulInd K x) (finiteIndexSphereMap f) :=
  ⟨finiteIndexSphereMap_proj f, fun _ hx => hx.mulInd K⟩

end Index

end TomDieck
