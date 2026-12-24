module

public import TopComb.EquivariantHomotopy.FamilyHomology.FamilyPair
public import TopComb.EquivariantHomotopy.FamilyHomology.FixedPointHomology
public import TopComb.EquivariantHomotopy.RationalFamiliesLie.OrbitTransfers

/-!
# The compatibility of the actions of the Burnside rings

Let `h` be an equivariant homology theory for the compact Lie group `G`. The structure
`GHomologyTheory.OrbitTransfers` contains the conditions for theories with transfers which are
displayed in T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), pp. 285–286: natural actions
of `A(G)` on `h(X, A)` and of `A(U)` on `h^U(X, A) = h(G/U × (X, A))`, natural restrictions, (10.1)
and (10.2). The proof of Proposition (10.3) also uses the condition that `y ∈ A(G)` acts on
`h(G/U × (X, A)) = h^U(X, A)` as its restriction `s(y) ∈ A(U)`
(`OrbitTransfers.IsRestrictionCompatible`). The example in this file shows that it is a further
condition.

* `GHomologyTheory.OrbitTransfers.ofTopMark h`: every homology theory `h` has a structure
  `OrbitTransfers` for which `x ∈ A(U)` acts by multiplication by the integer `φ_U(x)` and for which
  the restriction `h^U → h^K` is zero for `K ≠ U`.
* `GHomologyTheory.OrbitTransfers.isRestrictionCompatible_ofTopMark`: for the homology
  `H_*(X^G, A^G; M)` of the fixed point sets this structure satisfies the compatibility.
* `GHomologyTheory.exists_orbitTransfers_not_isIsoOn`: let `G` be a finite group with more than one
  element, and let `p` be `0` or a prime number which does not divide the order of `G`. For the
  singular homology `h` with this structure and `H = 1`, `𝔉₁ = {1}`, `𝔉₂ = ∅` the element
  `y = [G/1]` does not lie in `q(H, p)`, but multiplication by `y` is not an automorphism of
  `h[𝔉₁, 𝔉₂]_(p)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Function

namespace TopComb

open GTopPair LieBurnsideRing

/-- `(G/L)^G` is empty for a proper subgroup `L` of `G`. -/
theorem isEmpty_fixedPoints_top_quotient {G : Type*} [Group G] {L : Subgroup G} (hL : L ≠ ⊤) :
    IsEmpty (MulAction.fixedPoints (⊤ : Subgroup G) (G ⧸ L)) := by
  refine ⟨fun ⟨x, hx⟩ => hL (eq_top_iff.2 fun l _ => ?_)⟩
  induction x using QuotientGroup.induction_on with
  | H g =>
    have h1 : (((g * l * g⁻¹) * g : G) : G ⧸ L) = (g : G ⧸ L) := hx ⟨g * l * g⁻¹, trivial⟩
    rw [inv_mul_cancel_right] at h1
    simpa using QuotientGroup.eq.1 h1.symm

/-- `χ(X^H) = 0` if `X^H` is empty. -/
theorem fixedEulerChar_eq_zero_of_isEmpty {G X : Type} [Group G] [TopologicalSpace X]
    [MulAction G X] (H : Subgroup G) (h : IsEmpty (fixedSubMulAction H X)) :
    fixedEulerChar H X = 0 :=
  Cech.eulerChar_of_isEmpty _ _

universe v

section Lie

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

attribute [local instance] finiteFixedOrbits_of_fact

/-- `φ_G([G/L]) = 0` for a proper closed subgroup `L` of `G`. -/
theorem LieBurnsideRing.mark_top_orbit_of_ne {L : SubgroupSpace G} (hL : L ≠ ⊤) :
    mark ⊤ (orbit L) = 0 := by
  have h1 := isEmpty_fixedPoints_top_quotient (L := L.toSubgroup) fun h =>
    hL (SubgroupSpace.toSubgroup_injective h)
  have : IsEmpty (fixedSubMulAction (⊤ : Subgroup G) (G ⧸ L.toSubgroup)) :=
    ⟨fun x => h1.elim ⟨x.1, fun k => x.2 k k.2⟩⟩
  exact fixedEulerChar_eq_zero_of_isEmpty (X := G ⧸ L.toSubgroup) ⊤ this

/-- `φ_U([U/K]) = 0` for closed subgroups `K ⊆ U` with `K ≠ U`. -/
theorem LieBurnsideRing.mark_top_orbitIn_of_ne {K U : SubgroupSpace G}
    (hKU : K.toSubgroup ≤ U.toSubgroup) (h : K ≠ U) :
    mark (⊤ : SubgroupSpace U.toSubgroup) (orbitIn K U) = 0 := by
  refine mark_top_orbit_of_ne fun h1 => h (SubgroupSpace.toSubgroup_injective
    (le_antisymm hKU fun g hg => ?_))
  have h2 : (⟨g, hg⟩ : U.toSubgroup) ∈ (U.restrict K).toSubgroup := by
    rw [h1]
    trivial
  exact h2

/-- `[U/U] = 1` in `A(U)`. -/
theorem LieBurnsideRing.orbitIn_self (U : SubgroupSpace G) : orbitIn U U = 1 := by
  rw [← orbit_top]
  refine congrArg orbit (SubgroupSpace.toSubgroup_injective ?_)
  exact Subgroup.subgroupOf_self _

/-- The restriction `A(U) → A(U)` is the identity. -/
theorem LieBurnsideRing.resOfLE_refl (U : SubgroupSpace G) (x : LieBurnsideRing U.toSubgroup) :
    resOfLE (le_refl U.toSubgroup) x = x :=
  DFunLike.congr_fun (res_id (G := U.toSubgroup)) x

namespace GHomologyTheory

/-- The ring homomorphism `A(G) → End(A)`, `x ↦ φ_G(x)`, for an abelian group `A`. -/
def topMarkAct (A : Type*) [AddCommGroup A] : LieBurnsideRing G →+* AddMonoid.End A :=
  (Int.castRingHom _).comp (mark ⊤)

/-- The element `y ∈ A(G)` acts as `φ_G(y)`. -/
theorem topMarkAct_apply {A : Type*} [AddCommGroup A] (y : LieBurnsideRing G) (x : A) :
    topMarkAct A y x = mark ⊤ y • x := rfl

/-- **Every homology theory has the displayed structure**: let `x ∈ A(U)` act on
`h^U(X, A) = h(G/U × (X, A))` by multiplication by `φ_U(x)`, let `x ∈ A(G)` act on `h(X, A)` by
multiplication by `φ_G(x)`, and let the restriction `h^U → h^K` be the identity for `K = U` and zero
for `K ≠ U`. Then (10.1) holds, and (10.2) holds since `φ_U([U/K]) = 0` for `K ≠ U`. -/
def OrbitTransfers.ofTopMark (h : GHomologyTheory.{v} G) : h.OrbitTransfers where
  act _ _ := topMarkAct _
  map_act q P Q f y x := map_zsmul (h.map q f) _ x
  d_act q P y x := map_zsmul (h.d q P) _ x
  orbitAct _ _ _ := topMarkAct _
  map_orbitAct U q P Q f y x := map_zsmul (h.map q (prodMap (𝟙 _) f)) _ x
  res {K U} _ q P := by
    classical
    exact if hU : U = K then hU ▸ AddMonoidHom.id _ else 0
  map_res {K U} hKU q P Q f x := by
    by_cases hU : U = K
    · subst hU
      rw [dite_eq_left rfl, dite_eq_left rfl]
      rfl
    · rw [dite_eq_right hU, dite_eq_right hU]
      exact map_zero _
  res_orbitAct {K U} hKU q P y x := by
    by_cases hU : U = K
    · subst hU
      rw [dite_eq_left rfl, resOfLE_refl]
      rfl
    · rw [dite_eq_right hU]
      exact (map_zero _).symm
  map_orbitProdMap_res {K U} hKU q P x := by
    by_cases hU : U = K
    · subst hU
      rw [dite_eq_left rfl, topMarkAct_apply, orbitIn_self, map_one, one_smul]
      have h1 : orbitProdMap hKU P = 𝟙 (orbitProd U P) := hom_ext fun p => Prod.ext (by
          obtain ⟨a, b⟩ := p
          induction a using QuotientGroup.induction_on with
          | H g => rfl) rfl
      rw [h1]
      exact h.map_id q _ x
    · rw [dite_eq_right hU, topMarkAct_apply, mark_top_orbitIn_of_ne hKU fun h => hU h.symm,
        zero_smul]
      exact map_zero _

/-- For the structure `ofTopMark h` the actions of `A(G)` on `h(G/G × (X, A))` agree. -/
theorem OrbitTransfers.ofTopMark_act_orbitProd_top (h : GHomologyTheory.{v} G) (q : ℤ)
    (P : GTopPair G) (y : LieBurnsideRing G) (x : (h.h q).obj (orbitProd ⊤ P)) :
    (OrbitTransfers.ofTopMark h).act q (orbitProd ⊤ P) y x =
      (OrbitTransfers.ofTopMark h).orbitAct ⊤ q P (resSubgroup ⊤ y) x := by
  change mark ⊤ y • x = mark ⊤ (resSubgroup ⊤ y) • x
  rw [mark_top_resSubgroup]

/-- The theory `(X, A) ↦ H_*(X^G, A^G; M)` with the structure `ofTopMark` satisfies the
compatibility: for `U ≠ G` the groups `h(G/U × (X, A))` are zero. So this is an example of an
additive theory with all conditions of Proposition IV.(10.3). -/
theorem OrbitTransfers.isRestrictionCompatible_ofTopMark (M : AddCommGrpCat.{0}) :
    (OrbitTransfers.ofTopMark (G := G) (fixedPointHomology ⊤ M)).IsRestrictionCompatible := by
  intro U q P y x
  by_cases hU : U = ⊤
  · subst hU
    exact ofTopMark_act_orbitProd_top _ q P y x
  · have h1 := isEmpty_fixedPoints_top_quotient (L := U.toSubgroup) fun h =>
      hU (SubgroupSpace.toSubgroup_injective h)
    have h2 : ∀ (Y : Type) [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y],
        EquivariantMap G Y (G ⧸ U.toSubgroup) → ∀ r,
          Subsingleton (((fixedPointHomology ⊤ M).h r).obj (ofSpace Y)) := fun Y _ _ _ f r => by
      have : IsEmpty (MulAction.fixedPoints (⊤ : Subgroup G) Y) :=
        ⟨fun z => IsEmpty.elim h1 (FixedPointHomology.fixedMap ⊤ f z)⟩
      exact subsingleton_fixedPointHomology (⊤ : Subgroup G) M r Y
    let f : EquivariantMap G ((G ⧸ U.toSubgroup) × P.carrier) (G ⧸ U.toSubgroup) :=
      ⟨⟨Prod.fst, continuous_fst⟩, fun _ _ => rfl⟩
    have h3 : ∀ r (z : ((fixedPointHomology ⊤ M).h r).obj (orbitProd U P)), z = 0 := fun r z => by
      obtain ⟨r, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, (sub_add_cancel r 1).symm⟩
      obtain ⟨w, rfl⟩ := ((fixedPointHomology ⊤ M).exact_map_d r (orbitProd U P) z).1
        ((h2 _ (f.comp (inclMap _)) r).elim _ _)
      rw [(h2 _ f (r + 1)).elim w 0, map_zero]
    exact (h3 q _).trans (h3 q _).symm

/-- If `y ∈ A(G)` acts as zero on `h_q(E × P)` and there are a homomorphism `f : h_q(E × P) → ℤ` and
an element `x` with `f(x) = 1`, then multiplication by `y` is not an automorphism of
`h_q(E × P)_(p)`. -/
theorem OrbitTransfers.not_isIsoOn_of_act_eq_zero {h : GHomologyTheory.{v} G} (T : h.OrbitTransfers)
    {p : ℕ} (hp : p.Prime ∨ p = 0) {E P : GTopPair G} (hE : IsGHaloRetract E.sub)
    {y : LieBurnsideRing G} {q : ℤ} (hy : ∀ x, T.act q (prodPair E P) y x = 0)
    (f : (h.h q).obj (prodPair E P) →+ ℤ) {x : (h.h q).obj (prodPair E P)} (hx : f x = 1) :
    ¬ (((T.smulHom y).relative E hE).localize (notDvdSubmonoid p hp)).IsIsoOn P := by
  intro h1
  have h2 : Injective (localizeHom (notDvdSubmonoid p hp) (T.act q (prodPair E P) y)) := (h1 q).1
  have h3 : (LocalizedModule.mk x 1 : LocalizedModule (notDvdSubmonoid p hp)
      ((h.h q).obj (prodPair E P))) = 0 := by
    refine h2 ((localizeHom_mk _ _ x 1).trans (Eq.trans ?_ (map_zero _).symm))
    exact (congrArg (LocalizedModule.mk · 1) (hy x)).trans (LocalizedModule.zero_mk _)
  rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at h3
  obtain ⟨c, hc⟩ := h3
  rw [one_smul, smul_zero, smul_zero] at hc
  have h4 : (c : ℤ) • x = 0 := hc
  have h5 := congrArg f h4
  rw [map_zsmul, hx, map_zero, smul_eq_mul, mul_one] at h5
  exact c.2 (h5 ▸ dvd_zero _)

end GHomologyTheory

end Lie

/-! ### The singular homology of a free contractible space -/

/-- If the `G`-space `X` has a `K`-fixed point, then `H_0(X^K; M) → H_0(pt; M)` is surjective. -/
theorem surjective_map_fixedPointHomology_zero {G : Type} [Group G] [TopologicalSpace G]
    (K : Subgroup G) (M : AddCommGrpCat.{0}) {X Y : Type} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] [Unique Y]
    (x : MulAction.fixedPoints K X) (f : EquivariantMap G X Y) :
    Surjective ((fixedPointHomology K M).map 0 (ofMap f)) := by
  let P := FixedPointHomology.fixedPair K (ofSpace X : GTopPair G)
  let Q := FixedPointHomology.fixedPair K (ofSpace Y : GTopPair G)
  let s : Q ⟶ P := TopPair.ofHom (TopCat.ofHom (ContinuousMap.const _ x))
    (TopCat.ofHom ⟨fun y => (y.2 : False).elim, continuous_of_const fun y => (y.2 : False).elim⟩)
    (by ext y; exact (y.2 : False).elim)
  have h1 : s ≫ FixedPointHomology.fixedPairMap K (ofMap f) = 𝟙 Q := by
    have h0 : Subsingleton Q.fst := inferInstanceAs (Subsingleton (MulAction.fixedPoints K Y))
    have h2 : IsEmpty Q.snd := FixedPointHomology.isEmpty_snd K Y
    ext y
    · exact h2.elim y
    · exact Subsingleton.elim (α := Q.fst) _ _
  intro z
  refine ⟨TopPair.singularHomologyMap s M 0 z, ?_⟩
  have h2 := (TopPair.singularHomologyMap_comp s M
    (FixedPointHomology.fixedPairMap K (ofMap f)) 0).symm
  rw [h1, TopPair.singularHomologyMap_id] at h2
  exact ConcreteCategory.congr_hom h2 z

namespace GHomologyTheory

open MulAction in
/-- **The compatibility is a further condition.** Let `G` be a finite group with more than one
element, `H = 1`, and `p = 0` or a prime number which does not divide the order of `G`. There are an
additive homology theory `h` and a structure `OrbitTransfers` on `h` such that for all pairs
`E = (E₁, E₂)` of classifying spaces for `𝔉₁ = {1}`, `𝔉₂ = ∅` the following holds: there is
`y ∈ A(G)`, `y ∉ q(H, p)`, for which multiplication by `y` is not an automorphism of
`h[𝔉₁, 𝔉₂]_(p)`. -/
theorem exists_orbitTransfers_not_isIsoOn {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [DiscreteTopology G] [Finite G] [Nontrivial G]
    [Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] {p : ℕ} (hp : p.Prime ∨ p = 0)
    (hpG : ¬ p ∣ Nat.card G) :
    ∃ (h : GHomologyTheory.{0} G) (T : h.OrbitTransfers), h.IsAdditive ∧
      ∀ (E : GTopPair G) (hE : IsFamilyPair {⊥} ∅ E),
        ∃ y ∉ primeIdeal (.mk ⊥ (isClosed_discrete _) : SubgroupSpace G) p,
          ¬ (((T.smulHom y).relative E hE.halo).localize (notDvdSubmonoid p hp)).IsIsoOn
            (ofSpace PUnit) := by
  let H : SubgroupSpace G := .mk ⊥ (isClosed_discrete _)
  let M := AddCommGrpCat.of ℤ
  let h : GHomologyTheory.{0} G := fixedPointHomology ⊥ M
  refine ⟨h, .ofTopMark h, isAdditive_fixedPointHomology _ _, fun E hE => ⟨orbit H, ?_, ?_⟩⟩
  · -- `φ_1([G/1])` is the order of `G`
    rw [mem_primeIdeal, mark_orbit, fixedEulerChar_eq_card, Int.natCast_dvd_natCast]
    refine fun h1 => hpG (h1.trans (dvd_of_eq (Nat.card_congr ?_)))
    exact (Equiv.subtypeUnivEquiv (α := G ⧸ (⊥ : Subgroup G)) fun x k hk =>
      (congrArg (· • x) (Subgroup.mem_bot.1 hk)).trans (one_smul G x)).trans
        (QuotientGroup.quotientBot (G := G)).toEquiv
  · intro h1
    -- `E₁` is not empty
    obtain ⟨f⟩ := hE.space.nonempty_map (isFamilyNumerable_quotient (G := G) (mem_singleton ⊥))
    have h2 : IsEmpty E.sub := ⟨fun x => by
      obtain ⟨K, hK, -⟩ := hE.sub.isFamilyNumerable.exists_stabilizer_le x
      exact hK⟩
    let x₀ : E.carrier := f ((1 : G) : G ⧸ (⊥ : Subgroup G))
    let X : GTopPair G := prodPair E (ofSpace PUnit)
    let g : X ⟶ ofSpace PUnit := ⟨⟨⟨fun _ => PUnit.unit, continuous_const⟩, fun _ _ => rfl⟩,
      fun p hp => hp.elim (fun h => h2.elim ⟨_, h⟩) id⟩
    have hg : Surjective (h.map 0 g) := fun z => by
      obtain ⟨w, hw⟩ := surjective_map_fixedPointHomology_zero ⊥ M (X := X.carrier)
        ⟨(x₀, PUnit.unit), fun k => (congrArg (· • (x₀, PUnit.unit))
          (Subgroup.mem_bot.1 k.2)).trans (one_smul G _)⟩ g.toMap z
      exact ⟨h.map 0 (toPair X) w, (h.map_map 0 (toPair X) g w).trans hw⟩
    obtain ⟨e⟩ := nonempty_fixedPointHomology_point (⊥ : Subgroup G) M PUnit
    obtain ⟨x, hx⟩ := hg (e.symm (1 : ℤ))
    refine OrbitTransfers.not_isIsoOn_of_act_eq_zero (.ofTopMark h) hp hE.halo (fun x => ?_)
      (e.toAddMonoidHom.comp (h.map 0 g)) (x := x) ((congrArg e hx).trans (e.apply_symm_apply _)) h1
    rw [show (OrbitTransfers.ofTopMark h).act 0 X (orbit H) x = mark ⊤ (orbit H) • x from rfl,
      mark_top_orbit_of_ne fun h => bot_ne_top (congrArg SubgroupSpace.toSubgroup h), zero_smul]

end GHomologyTheory

end TopComb
