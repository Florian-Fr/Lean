module

public import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.DegreeInvariant
public import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.IsotropyInduction
public import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.LargeSpheres
public import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.ModelMaps

/-!
# The homomorphism `D : v^∞(G) → Pic(G)` is injective for compact Lie groups

Let `G` be a compact Lie group, and let `A` be a monoid of `G`-homotopy types of spaces with cell
models which contains the unit spheres of the representations of `G`. The homomorphism
`D : v^∞(G) → Pic(G)` given by the degree functions modulo the Burnside ring is injective
(T. tom Dieck, *Transformation Groups*, II (10.27), pp. 175–176).

Let `D([X] - [Y]) = 1`. There are a `G`-map `f : X → Y`, an element `a` of the Burnside ring and a
continuous function `ε : φ(G) → {1, -1}` such that `a d(f) ≡ ε mod o(G)`. After joining with the
unit sphere of a representation, `ε(K)` depends only on the largest group `K̂ ≥ K` with
`dim X^K̂ = dim X^K`. Then a `G`-map `u : X → Y` with the degrees `d(u^K) = ε(K)` is constructed by
induction over the isotropy groups. If this equation holds for the groups larger than `K`, the
congruences for the self-map `g u`, where `g` is inverse to `f` modulo `o(G)`, and for
`ε d(g) ≡ a` give `d(u^K) ≡ ε(K) mod |WK|`. A map with these degrees is a `G`-homotopy equivalence.

* `TopComb.HomotopyRep.CellModel.exists_degreeFunction_eq_unit`: the construction of `u`;
* `TopComb.HomotopyRep.CellModel.gHomotopyEquivalent_of_modEq`: the resulting homotopy equivalence;
* `TopComb.HomotopyRep.HasLieDegrees.exists_linear_join`: `T * S(V) ≃ T' * S(V)` for a
  representation `V`;
* `TopComb.HomotopyRep.lieDegreeInvariant_injective`: the theorem.
-/

@[expose] public section

noncomputable section

open Set MulAction
open TopComb.HomotopySphere TopComb.ConeCohomology

namespace TopComb.HomotopyRep

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

section Models

variable {T T' : Type} [TopologicalSpace T] [MulAction G T] [TopologicalSpace T'] [MulAction G T']
  {d : Subgroup G → ℕ}

omit [T2Space G] hG in
/-- The degree function of a `G`-map satisfies `d(f^K) = d(f^L)` if `K ≤ L` and the dimensions of
the fixed sets are equal. -/
theorem isDimInvariant_degreeLocallyConstant [ContinuousConstSMul G T] [ContinuousConstSMul G T']
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hT : SphericalSpace T d)
    (hT' : SphericalSpace T' d) {oT : RepOrientation T d} {oT' : RepOrientation T' d}
    (ho : Coherent oT oT') (f : GMap G T T') :
    IsDimInvariant d (hT.degreeLocallyConstant hG hT' ho f) := fun _ _ _ _ hle hd =>
  hT.degreeFunction_eq_of_le hG hT' oT oT' f hle hd

/-- **Realization of signs.** Let `f : T → T'` be a `G`-map, `a` an element of the Burnside ring and
`ε` a unit of `C(G)` with `a d(f) ≡ ε mod o(G)`. If `ε(K) = ε(L)` for `K ≤ L` with
`dim T^K = dim T^L`, and `T^G` has dimension at least one, then there is a `G`-map `u : T → T'` with
`d(u^K) = ε(K)`. -/
theorem CellModel.exists_degreeFunction_eq_unit [ContinuousConstSMul G T]
    [ContinuousConstSMul G T'] (M : CellModel G T d) (M' : CellModel G T' d)
    {oT : RepOrientation T d} {oT' : RepOrientation T' d} (ho : Coherent oT oT')
    (h2 : ∀ H, 2 ≤ d H) (f : GMap G T T') (a : LieBurnsideRing G) (ε : (ClassFunctionRing G)ˣ)
    (hε : ∀ (K : SubgroupSpace G) (hK : SubgroupClassSpace.mk K ∈ finiteWeylClasses G),
      LieBurnsideRing.ghost G a ⟨.mk K, hK⟩ * degreeFunction oT oT' f K.toSubgroup ≡
        ε.1 ⟨.mk K, hK⟩ [ZMOD LieBurnsideRing.weylExponent G]) (hd : IsDimInvariant d ε.1) :
    ∃ u : GMap G T T', ∀ (K : SubgroupSpace G)
      (hK : SubgroupClassSpace.mk K ∈ finiteWeylClasses G),
        degreeFunction oT oT' u K.toSubgroup = ε.1 ⟨.mk K, hK⟩ := by
  have hT := M.spherical
  have hT' := M'.spherical
  -- the inverse `g` of `f`
  have hcop (K : SubgroupSpace G) (hK : SubgroupClassSpace.mk K ∈ finiteWeylClasses G) :
      IsCoprime (degreeFunction oT oT' f K.toSubgroup) (LieBurnsideRing.weylExponent G : ℤ) := by
    obtain ⟨k, hk⟩ := (hε K hK).dvd
    have h1 : ε.1 ⟨.mk K, hK⟩ * (ε⁻¹).1 ⟨.mk K, hK⟩ = 1 :=
      congrArg (fun z : ClassFunctionRing G => z ⟨.mk K, hK⟩) ε.mul_inv
    refine ⟨(ε⁻¹).1 ⟨.mk K, hK⟩ * LieBurnsideRing.ghost G a ⟨.mk K, hK⟩,
      (ε⁻¹).1 ⟨.mk K, hK⟩ * k, ?_⟩
    linear_combination h1 - (ε⁻¹).1 ⟨.mk K, hK⟩ * hk
  obtain ⟨g, hg⟩ := M.exists_inverse_modEq hG.out M' oT oT'
    (LieBurnsideRing.weylExponent_ne_zero G) f fun K hK hW => hcop ⟨K, hK⟩ hW
  let D := hT'.degreeLocallyConstant hG.out hT
    (fun g H K hK n hH hK' => (ho g H K hK n hH hK').symm) g
  -- `ε d(g)` belongs to the Burnside ring
  have hD : LieCongruences (ε.1 * D) := by
    obtain ⟨b, hb⟩ := exists_ghost_eq_of_mem_lieWeylIdeal
      (f := ε.1 * D - LieBurnsideRing.ghost G a) (mem_lieWeylIdeal_iff.mpr fun ⟨x, hx⟩ => by
        induction x using SubgroupClassSpace.ind with | h K =>
        have h1 := (hε K hx).mul_right (degreeFunction oT' oT g K.toSubgroup)
        have h3 := (hg _ K.isClosed hx).mul_left (LieBurnsideRing.ghost G a ⟨.mk K, hx⟩)
        rw [← mul_assoc, mul_one] at h3
        exact (h3.symm.trans h1).dvd)
    refine (LieBurnsideRing.mem_range_ghost_iff _).mp ⟨b + a, ?_⟩
    rw [map_add]
    exact (congrArg (· + LieBurnsideRing.ghost G a) hb).trans (sub_add_cancel _ _)
  let Q (K : Subgroup G) (k : ℤ) : Prop := ∀ (hK : IsClosed (K : Set G))
    (hW : SubgroupClassSpace.mk ⟨K, hK⟩ ∈ finiteWeylClasses G), k = ε.1 ⟨.mk ⟨K, hK⟩, hW⟩
  have hconj (g : G) (K : Subgroup G) (k : ℤ) (hQ : Q K k) : Q (mapConjSubgroup g K) k := by
    intro hK' hW'
    let L : SubgroupSpace G := ⟨_, hK'⟩
    have hKL : (g⁻¹ • L).toSubgroup = K := mapConjSubgroup_inv_mapConjSubgroup g K
    have hK : IsClosed (K : Set G) := hKL ▸ (g⁻¹ • L).isClosed
    have h1 : SubgroupClassSpace.mk ⟨K, hK⟩ = .mk L :=
      (congrArg SubgroupClassSpace.mk (SubgroupSpace.toSubgroup_injective
        (a₁ := ⟨K, hK⟩) (a₂ := g⁻¹ • L) hKL.symm)).trans
        (SubgroupClassSpace.mk_smul g⁻¹ L)
    exact (hQ hK (h1 ▸ hW')).trans (congrArg ε.1 (Subtype.ext h1))
  have hhull (K : Subgroup G) (hK : IsClosed (K : Set G)) (hW : Finite (NormalizerQuotient K))
      (k : ℤ) (hQ : Q (dimHull d K) k) : Q K k := by
    intro _ hW'
    have hle := (hT.isGreatest_dimHull hG.out K).1
    have hc := hT.isClosed_dimHull hG.out K
    have hW₁ := finite_normalizerQuotient_mono hG.out hK hc hW hle.1
    exact (hQ hc hW₁).trans (hd ⟨K, hK⟩ ⟨_, hc⟩ hW' hW₁ hle.1 hle.2.symm).symm
  have hstep (K : Subgroup G) (hK : IsClosed (K : Set G)) (hW : Finite (NormalizerQuotient K))
      (u : GMap G T T') (hu : ∀ L : Subgroup G, IsClosed (L : Set G) → K < L →
        Q L (degreeFunction oT oT' u L)) : ε.1 ⟨.mk ⟨K, hK⟩, hW⟩ ≡ degreeFunction oT oT' u K
          [ZMOD Nat.card (NormalizerQuotient K)] := by
    let K' : SubgroupSpace G := ⟨K, hK⟩
    have hm := card_dvd_weylExponent hK hW
    have hself := M.lieCongruences_degreeLocallyConstant hG.out oT (g.comp u)
    have hc (L : Subgroup G) : degreeFunction oT oT (g.comp u) L =
        degreeFunction oT' oT g L * degreeFunction oT oT' u L := degreeFunction_comp oT oT' oT g u L
    have h1 := LieCongruences.modEq hG.out hself hD K' hW dvd_rfl fun w hw => by
      have hlt : K < (K'.weylSpan w).toSubgroup := lt_of_le_of_ne (K'.le_weylSpan w) fun h =>
        K'.weylSpan_ne hw (SubgroupSpace.toSubgroup_injective h.symm)
      have hWL := finite_normalizerQuotient_mono hG.out hK (K'.weylSpan w).isClosed hW hlt.le
      have h3 := hu _ (K'.weylSpan w).isClosed hlt (K'.weylSpan w).isClosed hWL
      refine congrArg (· % (Nat.card (NormalizerQuotient K) : ℤ)) ?_
      refine (hc (K'.weylSpan w).toSubgroup).trans ((congrArg _ h3).trans (mul_comm _ _))
    have h2 : degreeFunction oT' oT g K * degreeFunction oT oT' u K ≡
        ε.1 ⟨.mk K', hW⟩ * degreeFunction oT' oT g K [ZMOD Nat.card (NormalizerQuotient K)] :=
      (congrArg (· % (Nat.card (NormalizerQuotient K) : ℤ)) (hc K).symm).trans h1
    have h3 := (hg K hK hW).of_dvd (Int.natCast_dvd_natCast.mpr hm)
    have h4 := h2.mul_left (degreeFunction oT oT' f K)
    have h5 := h3.mul_right (degreeFunction oT oT' u K)
    have h6 := h3.mul_right (ε.1 ⟨.mk K', hW⟩)
    rw [one_mul] at h5 h6
    refine h6.symm.trans (Int.ModEq.trans ?_ (h4.symm.trans (Int.ModEq.trans ?_ h5)))
    · exact congrArg (· % (Nat.card (NormalizerQuotient K) : ℤ)) (by ring)
    · exact congrArg (· % (Nat.card (NormalizerQuotient K) : ℤ)) (by ring)
  obtain ⟨u, -, hu⟩ := M.exists_gmap_of_condition hG.out M' oT oT' ho (Q := Q) hconj hhull
    (fun K h => absurd (h2 K) (by omega)) (fun K h => absurd (h2 K) (by omega))
    (fun K hK hW _ _ u hu => ⟨ε.1 ⟨.mk ⟨K, hK⟩, hW⟩, hstep K hK hW u hu, fun _ _ => rfl⟩)
    isUpperSet_empty f fun _ h => h.elim
  exact ⟨u, fun K hK => hu _ K.isClosed hK K.isClosed hK⟩

/-- **The homotopy equivalence.** Let `T` and `T'` have cell models with the same dimension function
`d ≥ 2`, and let `f : T → T'` be a `G`-map with the degrees `c`, up to signs. If there are `a` in
the Burnside ring and a unit `ε` of `C(G)` with `a c ≡ ε mod o(G)`, and if `c(K) = c(L)` and
`ε(K) = ε(L)` for `K ≤ L` with `d(K) = d(L)`, then `T` and `T'` are `G`-homotopy equivalent. -/
theorem CellModel.gHomotopyEquivalent_of_modEq (M : CellModel G T d) (M' : CellModel G T' d)
    (h2 : ∀ H, 2 ≤ d H) {f : GMap G T T'} {c : ClassFunctionRing G} (hf : HasLieDegrees d f c)
    (a : LieBurnsideRing G) (ε : (ClassFunctionRing G)ˣ)
    (hε : ∀ x, LieBurnsideRing.ghost G a x * c x ≡ ε.1 x [ZMOD LieBurnsideRing.weylExponent G])
    (hdc : IsDimInvariant d c) (hd : IsDimInvariant d ε.1) : GHomotopyEquivalent G T T' := by
  have hT := M.spherical
  have hT' := M'.spherical
  have := hT.continuous
  have := hT'.continuous
  obtain ⟨oT, oT', ho⟩ := hT.exists_coherentOrientations hG.out hT'
  let D := hT.degreeLocallyConstant hG.out hT' ho f
  have hD : IsDimInvariant d D := isDimInvariant_degreeLocallyConstant hG.out hT hT' ho f
  obtain ⟨s, hs, hs'⟩ := exists_unit_mul_eq (c := c) (c' := D) fun ⟨x, hx⟩ => by
    induction x using SubgroupClassSpace.ind with | h K => exact hf oT oT' K hx
  obtain ⟨u, hu⟩ := M.exists_degreeFunction_eq_unit M' ho h2 f a (s * ε) (fun K hK => by
    have h1 : degreeFunction oT oT' f K.toSubgroup = s.1 ⟨.mk K, hK⟩ * c ⟨.mk K, hK⟩ :=
      congrArg (fun z : ClassFunctionRing G => z ⟨.mk K, hK⟩) hs
    rw [h1, mul_left_comm]
    exact (hε _).mul_left _) fun K L hK hL hle he =>
      congrArg₂ (· * ·) (hs' _ _ (hdc K L hK hL hle he) (hD K L hK hL hle he))
        (hd K L hK hL hle he)
  refine M.gHomotopyEquivalent_of_isUnit hG.out M' oT oT' u fun H hH hW => ?_
  exact (congrArg IsUnit (hu ⟨H, hH⟩ hW)).mpr ((s * ε).isUnit.map (LocallyConstant.evalRingHom _))

end Models

/-! ### The theorem -/

section Injective

/-- **The proof of II (10.27)** (T. tom Dieck, *Transformation Groups*, pp. 175–176): let `T` and
`T'` have cell models with the same dimension function, and let the degree function of a `G`-map
`f : T → T'` with degrees prime to `o(G)` represent `1` in `Pic(G)`. There is a representation `V`
of `G` such that `T * S(V)` and `T' * S(V)` are `G`-homotopy equivalent. -/
theorem HasLieDegrees.exists_linear_join {T T' : GSpaceCat.{0} G} {d : Subgroup G → ℕ}
    (M : CellModel G T d) (M' : CellModel G T' d) {f : GMap G T T'} {c : ClassFunctionRing G}
    (hf : HasLieDegrees d f c) (hc : ∀ x, IsCoprime (c x) (LieBurnsideRing.weylExponent G : ℤ))
    (h1 : liePicardClass c hc = 1) : ∃ W : GSpaceCat.{0} G, GHType.mk (G := G) W ∈ linearTypes G ∧
      GHomotopyEquivalent G (PairJoin T W) (PairJoin T' W) := by
  obtain ⟨ε, a, hε⟩ := (liePicardClass_eq_iff hc fun _ => isCoprime_one_left).mp
    (h1.trans liePicardClass_one.symm)
  -- the unit sphere `W` of a large representation
  let φ : LocallyConstant (finiteWeylClasses G) (ℤ × ℤ) :=
    ⟨fun x => (ε.1 x, c x), ε.1.isLocallyConstant.prodMk c.isLocallyConstant⟩
  obtain ⟨W, e, hW, he, h2, hφ⟩ := exists_isDimInvariant hG.out φ
  obtain ⟨Z, e', hZ, ⟨N⟩⟩ := exists_cellModel_of_mem (A := cellModelTypes hG.out) le_rfl
    (linearTypes_le_cellModelTypes hG.out hW)
  have hZW : GHomotopyEquivalent G Z W := GHType.mk_eq_mk.mp hZ
  have hee (H : SubgroupSpace G) : e' H.toSubgroup = e H.toSubgroup :=
    ((hZW.hasDimensions he).unique N.spherical.hasDimensions _ H.isClosed).symm
  have hφ' : IsDimInvariant (d + e') φ := by
    rw [add_comm]
    exact IsDimInvariant.add (fun K L hK hL hle h => hφ K L hK hL hle
      ((hee K).symm.trans (h.trans (hee L)))) (fun _ _ hle => N.spherical.antitone hle)
      fun _ _ hle => M.spherical.antitone hle
  -- the joins of `T` and `T'` with `W`
  obtain ⟨P, _, _, eP, ⟨U⟩⟩ := M.join hG.out N
  obtain ⟨Q, _, _, eQ, ⟨V⟩⟩ := M'.join hG.out N
  obtain ⟨F, hF⟩ := hf.join M.spherical M'.spherical N.spheres rfl U.spherical V.spherical eP.symm
    eQ.symm
  have h2' (H : Subgroup G) : 2 ≤ (d + e') H := by
    rw [← U.spherical.dim_topologicalClosure]
    exact ((h2 (.mk _ H.isClosed_topologicalClosure)).trans (hee _).ge).trans
      (Nat.le_add_left _ _)
  have hPQ := U.gHomotopyEquivalent_of_modEq V h2' hF a ε (fun x => by
    have h3 : ε.1 x * ε.1 x = 1 := by
      rcases Int.isUnit_iff.mp (ε.isUnit.map (LocallyConstant.evalRingHom x)) with h | h
      · exact (congrArg₂ (· * ·) h h).trans (one_mul 1)
      · exact (congrArg₂ (· * ·) h h).trans (neg_one_mul (-1))
    have h4 := ((hε x).mul_left (ε.1 x)).symm
    rw [mul_assoc, ← mul_assoc (ε.1 x), h3, one_mul] at h4
    exact h4.trans (congrArg (· % (LieBurnsideRing.weylExponent G : ℤ)) (mul_one (ε.1 x))))
    (fun K L hK hL hle h => congrArg Prod.snd (hφ' K L hK hL hle h))
    fun K L hK hL hle h => congrArg Prod.fst (hφ' K L hK hL hle h)
  exact ⟨W, hW, (PairJoin.gHomotopyEquivalent (.refl _ _) hZW.symm).trans (eP.trans (hPQ.trans
    (eQ.symm.trans (PairJoin.gHomotopyEquivalent (.refl _ _) hZW))))⟩

variable {A : AddSubmonoid (GHType.{0} G)} (hA : A ≤ cellModelTypes hG.out)

/-- An element of `v^∞(G)` with trivial class in `Pic(G)` is zero, if `A` contains the unit spheres
of the representations. -/
theorem IsLieDegreeClass.eq_zero (hL : linearTypes G ≤ A) {x : RepGroup A}
    (h : IsLieDegreeClass A x 1) : x = 0 := by
  obtain ⟨T, T', d, ⟨M⟩, ⟨M'⟩, hT, hT', f, c, hc, rfl, hf, h1⟩ := h
  obtain ⟨W, hW, e⟩ := hf.exists_linear_join M M' hc h1
  have h5 : (⟨_, hT⟩ : A) + ⟨_, hL hW⟩ = ⟨_, hT'⟩ + ⟨_, hL hW⟩ :=
    Subtype.ext (GHType.mk_eq_mk.mpr e)
  have h6 := congrArg RepGroup.of h5
  rw [map_add, map_add] at h6
  exact sub_eq_zero.mpr (add_right_cancel h6)

/-- **The homomorphism `D : v^∞(G) → Pic(G)` is injective** for a compact Lie group `G` (T. tom
Dieck, *Transformation Groups*, II (10.27)). Here `v^∞(G)` is the kernel of the dimension
homomorphism on the group of a monoid `A` of types of spaces with cell models which contains the
types of the unit spheres of the representations of `G`. -/
theorem lieDegreeInvariant_injective (hL : linearTypes G ≤ A) :
    Function.Injective (lieDegreeInvariant hA) :=
  (injective_iff_map_eq_zero _).mpr fun x hx => Subtype.ext
    (((lieDegreeInvariant_eq_iff hA x 1).mp (congrArg Additive.toMul hx)).eq_zero hL)

omit [T2Space G] in
/-- The monoid generated by the types of the homotopy representations of `G` and of the unit spheres
of the representations of `G` satisfies the hypotheses of the theorem. -/
theorem geometricRepTypes_sup_linearTypes_le : geometricRepTypes G ⊔ linearTypes G ≤
    cellModelTypes hG.out :=
  sup_le (geometricRepTypes_le_cellModelTypes hG.out) (linearTypes_le_cellModelTypes hG.out)

variable (G) in
/-- **The theorem for homotopy representations**: the homomorphism `D : v^∞(G) → Pic(G)` for the
category of the homotopy representations and the unit spheres of representations of a compact Lie
group is injective (T. tom Dieck, *Transformation Groups*, II (10.27)). -/
theorem lieDegreeInvariant_geometric_injective :
    Function.Injective (lieDegreeInvariant (geometricRepTypes_sup_linearTypes_le (G := G))) :=
  lieDegreeInvariant_injective _ le_sup_right

end Injective

end TopComb.HomotopyRep
