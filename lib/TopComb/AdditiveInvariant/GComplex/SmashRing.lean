module

public import TopComb.AdditiveInvariant.GComplex.Free
public import TopComb.AdditiveInvariant.GComplex.ProductComplex
public import TopComb.BurnsideRing.Primes

/-!
# The ring structure of `U(G)` for a finite group

T. tom Dieck, *Transformation Groups*, Section IV.1. Let `G` be a finite group. For pointed finite
`G`-complexes `X`, `Y` the smash product `X ∧ Y = (X × Y)/(X ∨ Y)` is a pointed finite `G`-complex
(`TopComb.PointedFiniteGComplex.smash`).

* `TopComb.UniversalAdditiveGroup.burnsideEquiv : U(G) ≃+ A(G)`, the isomorphism onto the Burnside
  ring of finite `G`-sets with `u(G/H⁺) ↦ [G/H]`; it sends `u(X)` to the sum of `(-1)ⁿ [G/H]` over
  the cells `G/H × Dⁿ` of `X` outside the base point (`burnsideEquiv_of`).
* The smash product induces the structure of a commutative ring with unit on `U(G)` (IV(1.10)):
  the instance `CommRing (UniversalAdditiveGroup G)`, with `u(X) u(Y) = u(X ∧ Y)`
  (`UniversalAdditiveGroup.of_mul_of`) and unit `u(S⁰)` (`UniversalAdditiveGroup.one_eq`); the
  product is the only biadditive map with this property (`UniversalAdditiveGroup.eq_mul`).
* The homomorphisms `χ_H` are in general not multiplicative (IV(1.11)): for `x = u(G/1⁺)` and
  `H = 1` one has `χ_1(x) = 1` and `χ_1(x²) = |G|` (`orbitEulerHom_bot_sq`).
* `burnsideEquiv` is an isomorphism of rings (IV(2.4) for finite `G`;
  `UniversalAdditiveGroup.burnsideRingEquiv`), and its composition with the mark `φ_H` is
  `χ(X^H) - 1` on `u(X)` (`UniversalAdditiveGroup.mark_burnsideEquiv_of`).

The book obtains the product from the universal property, since `Y ↦ X ∧ Y` preserves homotopy types
and cofibre sequences. Here the additive isomorphism with `A(G)` comes from the basis IV(1.8), and
the class of `X ∧ Y` is computed by counting cells.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory
open scoped Pointwise

namespace TopComb

universe u v

/-! ### From pointed to unpointed invariants -/

section Unpointed

variable {G : Type u} [Group G] [TopologicalSpace G]

namespace FiniteGComplex

/-- The cell sum of a subcomplex, as a sum over the cells contained in it. -/
theorem cellSum_sub_eq_finsum_mem {Z : FiniteGComplex G} {E : Set Z.space}
    (hE : Z.complex.IsSubcomplex E ∅) {M : Type*} [AddCommGroup M] (w : OrbitType G → M) :
    (sub hE).cellSum w =
      ∑ᶠ p ∈ {p : Z.complex.Cells | p.openCell ⊆ E}, (-1 : ℤ) ^ p.dim • w p.type := by
  obtain ⟨e, he⟩ := hE.exists_cellsEquiv
  rw [cellSum_sub, ← finsum_set_coe_eq_finsum_mem]
  exact finsum_eq_of_bijective e e.bijective fun p ↦ by rw [(he p).1, (he p).2.1]

/-- Cell sums are additive for unions and intersections of subcomplexes. -/
theorem cellSum_sub_add_sub {Z : FiniteGComplex G} {A B : Set Z.space}
    (hA : Z.complex.IsSubcomplex A ∅) (hB : Z.complex.IsSubcomplex B ∅) {M : Type*}
    [AddCommGroup M] (w : OrbitType G → M) :
    (sub hA).cellSum w + (sub hB).cellSum w =
      (sub (hA.inter hB)).cellSum w + (sub (hA.union hB)).cellSum w := by
  simp only [cellSum_sub_eq_finsum_mem]
  rw [← finsum_mem_union_inter (Set.toFinite _) (Set.toFinite _), add_comm]
  congr 1
  · refine finsum_mem_congr ?_ fun _ _ ↦ rfl
    ext p
    exact subset_inter_iff.symm
  · refine finsum_mem_congr ?_ fun _ _ ↦ rfl
    ext p
    refine ⟨fun h ↦ h.elim (fun h ↦ h.trans subset_union_left) fun h ↦ h.trans subset_union_right,
      fun h ↦ ?_⟩
    obtain ⟨x, hx⟩ := p.openCell_nonempty
    exact (h hx).imp (fun hxA ↦ hA.openCell_subset ⟨x, hx, hxA⟩)
      fun hxB ↦ hB.openCell_subset ⟨x, hx, hxB⟩

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [FiniteFixedOrbits G]

/-- `G`-homotopy equivalent finite `G`-complexes have the same class `u(X⁺)` in `U(G)`, as they have
the same numbers `χ(X^H/NH)`. -/
theorem of_plus_congr {X Y : FiniteGComplex G} (f : X.space ⟶ Y.space)
    (hf : GSpaceCat.IsGHomotopyEquiv f) :
    UniversalAdditiveGroup.of G X.plus = UniversalAdditiveGroup.of G Y.plus := by
  refine UniversalAdditiveGroup.orbitEulerPi_injective G (funext fun p ↦ ?_)
  change orbitEulerHom p.2 (UniversalAdditiveGroup.of G X.plus) =
    orbitEulerHom p.2 (UniversalAdditiveGroup.of G Y.plus)
  have h1 := X.finiteCWType_fixedOrbitSpace p.2
  have h2 := Y.finiteCWType_fixedOrbitSpace p.2
  obtain ⟨e⟩ := nonempty_fixedOrbitSpace_homotopyEquiv p.1.out hf
  rw [orbitEulerHom_of, orbitEulerHom_of, PointedFiniteGComplex.orbitEuler_eq_cellSum,
    PointedFiniteGComplex.orbitEuler_eq_cellSum, cellSum_plus, cellSum_plus,
    ← X.eulerChar_fixedOrbitSpace p.2, ← Y.eulerChar_fixedOrbitSpace p.2]
  exact e.eulerChar_eq

end FiniteGComplex

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [FiniteFixedOrbits G]

/-- The additive invariant `X ↦ b(X⁺)` of finite `G`-complexes defined by an additive invariant `b`
of pointed finite `G`-complexes. -/
@[simps]
def PointedAdditiveInvariant.unpointed {M : Type v} [AddCommGroup M]
    (b : PointedAdditiveInvariant G M) : FiniteAdditiveInvariant G M where
  toFun X := b X.plus
  congr' f hf := by
    rw [← UniversalAdditiveGroup.lift_of b, ← UniversalAdditiveGroup.lift_of b,
      FiniteGComplex.of_plus_congr f hf]
  union' hX hY := by
    simp only [b.eq_cellSum, FiniteGComplex.cellSum_plus]
    exact FiniteGComplex.cellSum_sub_add_sub hX hY _
  empty' X hX := by
    rw [b.eq_cellSum, FiniteGComplex.cellSum_plus]
    have : IsEmpty X.complex.Cells := ⟨fun p ↦ by
      obtain ⟨x, -⟩ := p.openCell_nonempty
      exact hX.false x⟩
    exact finsum_of_isEmpty _

end Unpointed

/-! ### The isomorphism with the Burnside ring, additively -/

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]

namespace UniversalAdditiveGroup

variable (G) in
/-- In a finite group all subgroups are closed. -/
def closedOrbitTypeEquiv : ClosedOrbitType G ≃ OrbitType G :=
  Equiv.subtypeUnivEquiv fun _ ↦ isClosed_discrete _

variable (G) in
/-- The isomorphism `U(G) ≅ A(G)` onto the Burnside ring of the finite group `G`, with
`u(G/H⁺) ↦ [G/H]`. -/
def burnsideEquiv : UniversalAdditiveGroup G ≃+ BurnsideRing G :=
  ((basis G).equiv BurnsideRing.basis (closedOrbitTypeEquiv G)).toAddEquiv

theorem burnsideEquiv_orbitClass (o : ClosedOrbitType G) :
    burnsideEquiv G (orbitClass o) = BurnsideRing.orbitClass o.1 := by
  rw [← basis_apply]
  exact ((basis G).equiv_apply o BurnsideRing.basis (closedOrbitTypeEquiv G)).trans
    (BurnsideRing.basis_apply _)

/-- The class of `X` in the Burnside ring is the sum of `(-1)ⁿ [G/H]` over the cells `G/H × Dⁿ`
outside the base point. -/
theorem burnsideEquiv_of (X : PointedFiniteGComplex G) :
    burnsideEquiv G (of G X) = X.cellSum BurnsideRing.orbitClass := by
  have h := ((of G).map (burnsideEquiv G).toAddMonoidHom).eq_cellSum X
  have h1 : ((of G).map (burnsideEquiv G).toAddMonoidHom).orbitValue =
      BurnsideRing.orbitClass (G := G) := funext fun o ↦
    (dite_eq_left (isClosed_discrete _)).trans
      (burnsideEquiv_orbitClass ⟨o, isClosed_discrete _⟩)
  rwa [h1] at h

/-- `u(G/H⁺) ↦ [G/H]`. -/
theorem burnsideEquiv_orbit (H : Subgroup G) :
    burnsideEquiv G (of G (FiniteGComplex.orbit H (isClosed_discrete _)).plus) =
      BurnsideRing.classOf (G ⧸ H) := by
  rw [of_orbit, burnsideEquiv_orbitClass, BurnsideRing.classOf_quotient]
  rfl

end UniversalAdditiveGroup

/-! ### Smash products -/

namespace FiniteGComplex

/-- `G`-homotopy equivalent complexes have the same class in the Burnside ring. -/
theorem cellSum_orbitClass_congr {X Y : FiniteGComplex G}
    (h : ∃ f : X.space ⟶ Y.space, GSpaceCat.IsGHomotopyEquiv f) :
    X.cellSum BurnsideRing.orbitClass = Y.cellSum (BurnsideRing.orbitClass (G := G)) := by
  obtain ⟨f, hf⟩ := h
  have := congrArg (UniversalAdditiveGroup.burnsideEquiv G) (of_plus_congr f hf)
  rwa [UniversalAdditiveGroup.burnsideEquiv_of, UniversalAdditiveGroup.burnsideEquiv_of,
    cellSum_plus, cellSum_plus] at this

theorem cellSum_orbitClass_point {P : FiniteGComplex G} {p : P.space} (hP : ∀ z, z = p) :
    P.cellSum BurnsideRing.orbitClass = (1 : BurnsideRing G) := by
  have h := ((UniversalAdditiveGroup.of G).unpointed).eq_pointValue hP
  have h' := congrArg (UniversalAdditiveGroup.burnsideEquiv G) h
  have : Unique (G ⧸ (⊤ : Subgroup G)) :=
    ⟨⟨((1 : G) : G ⧸ (⊤ : Subgroup G))⟩, fun z ↦ QuotientGroup.subsingleton_quotient_top.elim _ _⟩
  rw [FiniteAdditiveInvariant.pointValue, PointedAdditiveInvariant.unpointed_toFun,
    PointedAdditiveInvariant.unpointed_toFun, UniversalAdditiveGroup.burnsideEquiv_orbit,
    UniversalAdditiveGroup.burnsideEquiv_of, cellSum_plus, BurnsideRing.classOf_unique] at h'
  exact h'

end FiniteGComplex

namespace PointedFiniteGComplex

variable (X Y : PointedFiniteGComplex G)

omit [DiscreteTopology G] [Finite G] in
theorem isSubcomplex_pt : X.forget.complex.IsSubcomplex {X.pt} ∅ :=
  isSubcomplex_forget X.complex.isSubcomplex_base

/-- The subset `X ∨ Y = X × {y₀} ∪ {x₀} × Y` of `X × Y`. -/
def wedge : Set (X.forget.prod Y.forget).space :=
  (univ : Set X.space) ×ˢ {Y.pt} ∪ {X.pt} ×ˢ (univ : Set Y.space)

theorem isSubcomplex_wedge :
    (X.forget.prod Y.forget).complex.IsSubcomplex (X.wedge Y) ∅ :=
  (FiniteGComplex.isSubcomplex_setProd X.forget.isSubcomplex_univ Y.isSubcomplex_pt).union
    (FiniteGComplex.isSubcomplex_setProd X.isSubcomplex_pt Y.forget.isSubcomplex_univ)

/-- The **smash product** `X ∧ Y = (X × Y)/(X ∨ Y)` of pointed finite `G`-complexes of a finite
group, with the diagonal action. -/
def smash : PointedFiniteGComplex G := FiniteGComplex.collapse (X.isSubcomplex_wedge Y)

theorem cellSum_smash : (X.smash Y).cellSum BurnsideRing.orbitClass =
    X.cellSum BurnsideRing.orbitClass * Y.cellSum (BurnsideRing.orbitClass (G := G)) := by
  have hA := FiniteGComplex.isSubcomplex_setProd X.forget.isSubcomplex_univ Y.isSubcomplex_pt
  have hB := FiniteGComplex.isSubcomplex_setProd X.isSubcomplex_pt Y.forget.isSubcomplex_univ
  have h1 := FiniteGComplex.cellSum_eq_add_collapse (X.isSubcomplex_wedge Y)
    (BurnsideRing.orbitClass (G := G))
  have h2 := FiniteGComplex.cellSum_sub_add_sub hA hB (BurnsideRing.orbitClass (G := G))
  have hXA : (FiniteGComplex.sub hA).cellSum BurnsideRing.orbitClass =
      X.forget.cellSum (BurnsideRing.orbitClass (G := G)) := by
    refine FiniteGComplex.cellSum_orbitClass_congr
      (GSpaceCat.exists_isGHomotopyEquiv_of_homeomorph (X := (FiniteGComplex.sub hA).space)
        (Y := X.forget.space) ⟨⟨fun z ↦ z.1.1, fun x ↦ ⟨(x, Y.pt), trivial, rfl⟩, ?_, fun _ ↦ rfl⟩,
          ?_, ?_⟩ fun _ _ ↦ rfl)
    · exact fun z ↦ Subtype.ext (Prod.ext rfl z.2.2.symm)
    · exact continuous_fst.comp continuous_subtype_val
    · exact (continuous_id.prodMk continuous_const).subtype_mk _
  have hYB : (FiniteGComplex.sub hB).cellSum BurnsideRing.orbitClass =
      Y.forget.cellSum (BurnsideRing.orbitClass (G := G)) := by
    refine FiniteGComplex.cellSum_orbitClass_congr
      (GSpaceCat.exists_isGHomotopyEquiv_of_homeomorph (X := (FiniteGComplex.sub hB).space)
        (Y := Y.forget.space) ⟨⟨fun z ↦ z.1.2, fun y ↦ ⟨(X.pt, y), rfl, trivial⟩, ?_, fun _ ↦ rfl⟩,
          ?_, ?_⟩ fun _ _ ↦ rfl)
    · exact fun z ↦ Subtype.ext (Prod.ext z.2.1.symm rfl)
    · exact continuous_snd.comp continuous_subtype_val
    · exact (continuous_const.prodMk continuous_id).subtype_mk _
  have hpt : (FiniteGComplex.sub (hA.inter hB)).cellSum BurnsideRing.orbitClass =
      (1 : BurnsideRing G) :=
    FiniteGComplex.cellSum_orbitClass_point (p := ⟨(X.pt, Y.pt), ⟨trivial, rfl⟩, rfl, trivial⟩)
      fun z ↦ Subtype.ext (Prod.ext z.2.2.1 z.2.1.2)
  rw [hXA, hYB, hpt] at h2
  rw [FiniteGComplex.cellSum_prod] at h1
  simp only [cellSum_forget, BurnsideRing.orbitClass_top] at h1 h2
  change _ = _ + (X.smash Y).cellSum _ at h1
  change _ = _ + (FiniteGComplex.sub (X.isSubcomplex_wedge Y)).cellSum _ at h2
  linear_combination h2 - h1

end PointedFiniteGComplex

/-! ### The ring structure -/

namespace UniversalAdditiveGroup

/-- The product on `U(G)` for a finite group, defined through the isomorphism with the Burnside
ring; by `of_mul_of` it is the product induced by `(X, Y) ↦ X ∧ Y`. -/
instance : Mul (UniversalAdditiveGroup G) :=
  ⟨fun x y ↦ (burnsideEquiv G).symm (burnsideEquiv G x * burnsideEquiv G y)⟩

instance : One (UniversalAdditiveGroup G) := ⟨(burnsideEquiv G).symm 1⟩
instance : Pow (UniversalAdditiveGroup G) ℕ := ⟨fun x n ↦ npowRec n x⟩
instance : NatCast (UniversalAdditiveGroup G) := ⟨fun n ↦ n • (1 : UniversalAdditiveGroup G)⟩
instance : IntCast (UniversalAdditiveGroup G) := ⟨fun n ↦ n • (1 : UniversalAdditiveGroup G)⟩

theorem burnsideEquiv_mul (x y : UniversalAdditiveGroup G) :
    burnsideEquiv G (x * y) = burnsideEquiv G x * burnsideEquiv G y :=
  (burnsideEquiv G).apply_symm_apply _

theorem burnsideEquiv_one : burnsideEquiv G 1 = 1 := (burnsideEquiv G).apply_symm_apply _

/-- **The commutative ring `U(G)`** of a finite group (tom Dieck IV(1.10)). -/
instance : CommRing (UniversalAdditiveGroup G) :=
  (burnsideEquiv G).injective.commRing (burnsideEquiv G) (map_zero _) burnsideEquiv_one
    (map_add _) burnsideEquiv_mul (map_neg _) (map_sub _) (fun _ _ ↦ map_nsmul _ _ _)
    (fun _ _ ↦ map_zsmul _ _ _) (fun x n ↦ by
      induction n with
      | zero => exact burnsideEquiv_one.trans (pow_zero _).symm
      | succ n ih => exact (burnsideEquiv_mul (x ^ n) x).trans ((congrArg (· * _) ih).trans
          (pow_succ _ _).symm))
    (fun n ↦ (map_nsmul (burnsideEquiv G) n 1).trans (by rw [burnsideEquiv_one, nsmul_one]))
    fun n ↦ (map_zsmul (burnsideEquiv G) n 1).trans (by rw [burnsideEquiv_one, zsmul_one])

/-- **`u(X) u(Y) = u(X ∧ Y)`** (tom Dieck IV(1.10)). -/
theorem of_mul_of (X Y : PointedFiniteGComplex G) : of G X * of G Y = of G (X.smash Y) :=
  (burnsideEquiv G).injective (by
    rw [burnsideEquiv_mul, burnsideEquiv_of, burnsideEquiv_of, burnsideEquiv_of,
      PointedFiniteGComplex.cellSum_smash])

/-- The unit of `U(G)` is the class of `S⁰ = (G/G)⁺`. -/
theorem one_eq : (1 : UniversalAdditiveGroup G) =
    of G (FiniteGComplex.orbit (⊤ : Subgroup G) (isClosed_discrete _)).plus :=
  (burnsideEquiv G).injective (by
    rw [burnsideEquiv_one, burnsideEquiv_orbit, BurnsideRing.classOf_quotient,
      BurnsideRing.orbitClass_top])

/-- The product of `U(G)` is the only biadditive map `μ` with `μ(u(X), u(Y)) = u(X ∧ Y)`. -/
theorem eq_mul (μ : UniversalAdditiveGroup G →+ UniversalAdditiveGroup G →+
      UniversalAdditiveGroup G)
    (h : ∀ X Y : PointedFiniteGComplex G, μ (of G X) (of G Y) = of G (X.smash Y))
    (x y : UniversalAdditiveGroup G) : μ x y = x * y := by
  have h1 : μ = AddMonoidHom.mul := hom_ext fun X ↦ hom_ext fun Y ↦
    (h X Y).trans (of_mul_of X Y).symm
  rw [h1]
  rfl

variable (G) in
/-- **The isomorphism of rings `U(G) ≅ A(G)`** for a finite group (tom Dieck IV(2.4)). -/
def burnsideRingEquiv : UniversalAdditiveGroup G ≃+* BurnsideRing G :=
  { burnsideEquiv G with map_mul' := burnsideEquiv_mul }

theorem burnsideRingEquiv_apply (x : UniversalAdditiveGroup G) :
    burnsideRingEquiv G x = burnsideEquiv G x := rfl

/-! ### The homomorphisms `χ_H` are not multiplicative -/

/-- For `x = u(G/1⁺)` one has `x² = |G| x`. -/
theorem of_orbit_bot_sq :
    of G (FiniteGComplex.orbit (⊥ : Subgroup G) (isClosed_discrete _)).plus ^ 2 =
      Nat.card G • of G (FiniteGComplex.orbit (⊥ : Subgroup G) (isClosed_discrete _)).plus := by
  refine (burnsideRingEquiv G).injective ?_
  rw [map_pow, map_nsmul, burnsideRingEquiv_apply, burnsideEquiv_orbit]
  refine BurnsideRing.ext_mark fun H ↦ ?_
  rw [map_pow, map_nsmul, BurnsideRing.mark_classOf, sq, nsmul_eq_mul]
  by_cases hH : H = ⊥
  · subst hH
    congr 2
    refine Nat.card_congr ((Equiv.subtypeUnivEquiv fun x g hg ↦ ?_).trans
      QuotientGroup.quotientBot.toEquiv)
    rw [Subgroup.mem_bot.1 hg, one_smul]
  · obtain ⟨⟨h, hh⟩, hne⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hH
    have : IsEmpty (MulAction.fixedPointsSet H (G ⧸ (⊥ : Subgroup G))) := ⟨fun ⟨q, hq⟩ ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      have h1 : ((h * g : G) : G ⧸ (⊥ : Subgroup G)) = g := hq h hh
      have h2 := Subgroup.mem_bot.1 (QuotientGroup.eq.1 h1)
      exact hne (Subtype.ext (mul_right_cancel ((inv_mul_eq_one.1 h2).trans (one_mul g).symm)))⟩
    simp

/-- **tom Dieck IV(1.11).** For `H = 1` and `x = u(G/1⁺)` one has `χ_1(x) = 1` and
`χ_1(x²) = |G|`; so `χ_1` is not multiplicative if `G` is not trivial. -/
theorem orbitEulerHom_bot_sq :
    let x := of G (FiniteGComplex.orbit (⊥ : Subgroup G) (isClosed_discrete _)).plus
    orbitEulerHom (isClosed_discrete ((⊥ : Subgroup G) : Set G)) x = 1 ∧
      orbitEulerHom (isClosed_discrete ((⊥ : Subgroup G) : Set G)) (x * x) = Nat.card G := by
  have h : orbitEulerHom (isClosed_discrete ((⊥ : Subgroup G) : Set G))
      (of G (FiniteGComplex.orbit (⊥ : Subgroup G) (isClosed_discrete _)).plus) = 1 := by
    rw [orbitEulerHom_of, orbitEuler_orbit, fixedOrbitNumber_self _ fun g _ ↦ ?_, Nat.cast_one]
    rw [Subgroup.normalizer_eq_top]
    trivial
  refine ⟨h, ?_⟩
  rw [← sq, of_orbit_bot_sq, map_nsmul, h, nsmul_one]

/-! ### The marks of the class of a complex -/

theorem finiteCWType_fixed (H : Subgroup G) (X : PointedFiniteGComplex G) :
    TauCeti.FiniteCWType (fixedSubMulAction H X.space) :=
  (X.forget.finiteCWType_fixed_and_eulerChar H).choose

/-- The mark `φ_H` of the class of `X` in the Burnside ring is `χ(X^H) - 1`. -/
theorem mark_burnsideEquiv_of (H : Subgroup G) (X : PointedFiniteGComplex G)
    [TauCeti.FiniteCWType (fixedSubMulAction H X.space)] :
    BurnsideRing.mark H (burnsideEquiv G (of G X)) =
      TauCeti.eulerChar (fixedSubMulAction H X.space) - 1 := by
  have : TauCeti.FiniteCWType (fixedSubMulAction H X.forget.space) := ‹_›
  have h : TauCeti.eulerChar (fixedSubMulAction H X.forget.space) = _ :=
    X.forget.eulerChar_fixed H
  rw [X.cellSum_forget, BurnsideRing.orbitClass_top, map_add, map_one] at h
  rw [burnsideEquiv_of]
  exact eq_sub_iff_add_eq'.2 h.symm

end UniversalAdditiveGroup

end TopComb
