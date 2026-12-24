module

public import TopComb.AdditiveInvariant.GComplex.ProductComplex
public import TopComb.Cohomology.BorelEulerClass
public import TopComb.Cohomology.BorelEulerUniversal
public import TopComb.EquivariantHomotopy.HomotopyRepDegree.CoherentOrientation
public import TopComb.EquivariantHomotopy.HomotopyRepDegree.ModPDegree
public import TopComb.GCW.BorelFixedCells
public import TopComb.GCW.HopfTheorem.WeylPair

/-!
# Degrees at subgroups of prime index

Let `K` be a normal subgroup of prime index `p` in `L`. The cyclic group `L/K` acts on the
homotopy sphere `X^K` with fixed set `X^L`. The localization theorem for the Borel cohomology of
the cyclic group of order `p` shows that for a `G`-map `f` between homotopy representations with
the same dimension function the degree of `f^K` is prime to `p` if and only if the degree of `f^L`
is prime to `p` (T. tom Dieck, *Transformation Groups*, III(4.29), pp. 207–208). This is used in
the proofs of II(10.16) and II(10.20).

* `TopComb.HomotopyRep.exists_pullbackComplex`: the restriction of a complex along a homomorphism;
* `TopComb.HomotopyRep.dvd_coneDegree_fixed_iff`: the statement for the cyclic group of order `p`;
* `TopComb.HomotopyRep.dvd_degreeFunction_iff`: the statement for homotopy representations.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Pointwise
open ContinuousMap (HomotopyEquiv)

namespace TopComb.HomotopyRep

open HomotopySphere ConeCohomology BorelEuler
open Volovikov.Periodicity (Cg Fp)
open CyclicCohomologyRing (Coh)
open BorelCyclicDegrees (onFixed)

/-- **Restriction along a homomorphism.** A `W`-complex is a `Q`-complex with the same skeleta, for
the action of `Q` through a homomorphism `Q → W` of discrete groups. -/
theorem exists_pullbackComplex {W Q U : Type} [Group W] [Group Q] [TopologicalSpace W]
    [DiscreteTopology W] [TopologicalSpace Q] [DiscreteTopology Q] [TopologicalSpace U] [T2Space U]
    [MulAction W U] [ContinuousSMul W U] [MulAction Q U] [ContinuousSMul Q U] (φ : Q →* W)
    (hφ : ∀ (q : Q) (u : U), q • u = φ q • u) (K : GCWComplex.{0, 0} W (univ : Set U)) :
    ∃ L : GCWComplex.{0, 0} Q (univ : Set U), ∀ n, L.skeletonLT n = K.skeletonLT n := by
  have hK := K.isCellularAction
  have hs := fun n => K.coe_skeletonLT_toRelCWComplex n
  let _ := K.toCWComplex
  have hq (q : Q) (S : Set U) : q • S = φ q • S :=
    Set.image_congr fun u _ => hφ q u
  have h : IsCellularAction Q (univ : Set U) :=
    ⟨fun q n i => by rw [hq]; exact hK.smul_openCell _ n i,
      fun q n i hi x hx => by rw [hφ]; exact hK.eq_of_smul_openCell _ n i (hq q _ ▸ hi) x hx⟩
  exact ⟨h.toGCWComplex, hs⟩

/-- A space with an equivariant map to a space of finite type is of finite type. -/
theorem isFiniteSType_of_map {Q k U V : Type} [Group Q] [CommRing k] [TopologicalSpace U]
    [TopologicalSpace V] [MulAction Q U] [MulAction Q V] {S : Set (BorelClass Q k)}
    (h : IsFiniteSType k S V) (f : EquivariantMap Q U V) : IsFiniteSType k S U := by
  obtain ⟨r, W, H, ho, hc, hH, hm⟩ := h
  refine ⟨r, fun j => ⟨f ⁻¹' W j, fun q x hx => ?_⟩, H,
    fun j => (ho j).preimage f.continuous_toFun, fun x => hc (f x), hH, fun j => ?_⟩
  · change f (q • x) ∈ W j
    rw [show f (q • x) = q • f x from f.map_smul' q x]
    exact (W j).smul_mem q hx
  · obtain ⟨g⟩ := hm j
    exact ⟨g.comp
      { toFun := fun x => ⟨f x.1, x.2⟩
        continuous_toFun := (f.continuous_toFun.comp continuous_subtype_val).subtype_mk _
        map_smul' := fun q x => Subtype.ext (f.map_smul' q x.1) }⟩

section Cyclic

variable {p : ℕ} [Fact p.Prime]

/-- The group `H^2(Bℤ/p; ℤ/p)` contains an element different from zero. -/
theorem exists_ne_zero_coh_two : ∃ t : Coh p 2, t ≠ 0 := by
  have : Nontrivial (Coh p 2) := (Module.finrank_pos_iff (R := ZMod p)).mp
    (by rw [CyclicCohomologyRing.finrank_coh]; omega)
  exact exists_ne 0

/-- The isotropy groups of an action of the group of order `p` are trivial or the whole group. -/
theorem stabilizer_eq_bot_or_top (U : Type) [MulAction (Cg p) U] (u : U) :
    stabilizer (Cg p) u = ⊥ ∨ stabilizer (Cg p) u = ⊤ := by
  have : Fact (Nat.card (Cg p)).Prime := ⟨by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    exact Fact.out⟩
  exact (stabilizer (Cg p) u).eq_bot_or_eq_top_of_prime_card

variable [TopologicalSpace (Cg p)] [DiscreteTopology (Cg p)] {U V : Type} [TopologicalSpace U]
  [T2Space U] [MulAction (Cg p) U] [ContinuousSMul (Cg p) U] [TopologicalSpace V] [T2Space V]
  [MulAction (Cg p) V] [ContinuousSMul (Cg p) V]

omit [T2Space U] in
/-- For a finite dimensional complex over the cyclic group of order `p`, the fixed set is taut, and
its complement is of finite type. -/
theorem taut_and_finiteType (K : GCWComplex.{0, 0} (Cg p) (univ : Set U)) {d : ℕ}
    (hd : K.skeletonLT d = univ) {t : Coh p 2} (ht : t ≠ 0) :
    IsBorelTaut (Fp p) (fixedSetSubMulAction (Cg p) U) ∧
      IsFiniteSType (ZMod p) {a | BorelClass.Powers ⟨2, t⟩ a}
        (subMulActionCompl (fixedSetSubMulAction (Cg p) U)) := by
  have hs : K.IsSubcomplex (fixedSetSubMulAction (Cg p) U : Set U) ∅ := by
    have h := ElementaryLocalization.fixed_subcomplex K ⊤
    have he : (ElementaryLocalization.fixed (⊤ : Subgroup (Cg p)) U : Set U) =
        fixedSetSubMulAction (Cg p) U := by
      ext x
      rw [SetLike.mem_coe, ElementaryLocalization.mem_fixed]
      exact ⟨fun h g => h (Subgroup.mem_top g), fun h g _ => h g⟩
    rwa [he] at h
  let L := hs.rel
  have hL : L.skeletonLT d = univ := by
    change _ ∪ K.skeletonLT d = univ
    rw [hd, union_univ]
  refine ⟨isBorelTaut_of_cofibration _ _ L.isGCofibration,
    OrbitCover.finiteType_cells L hL (Set.toFinite _) fun n j => ?_⟩
  rw [borelFamily_powers_zmod p ht, ← L.stabilizer_charMap_center]
  refine (stabilizer_eq_bot_or_top U _).resolve_right fun h => ?_
  exact (L.charMap_center_mem n j).2 (L.base_subset_skeletonLT n
    fun g => mem_stabilizer_iff.mp (h ▸ Subgroup.mem_top g))

/-- **Degrees modulo `p` and fixed sets.** Let `U` and `V` be finite dimensional complexes over the
cyclic group of order `p` which are homotopy spheres of the same dimension, with fixed sets which
are homotopy spheres of the same dimension. The degree of an equivariant map is divisible by `p`
if and only if the degree on the fixed sets is divisible by `p`. -/
theorem dvd_coneDegree_fixed_iff (K : GCWComplex.{0, 0} (Cg p) (univ : Set U)) {d : ℕ}
    (hd : K.skeletonLT d = univ) (L : GCWComplex.{0, 0} (Cg p) (univ : Set V)) {e : ℕ}
    (he : L.skeletonLT e = univ) {n r : ℕ} (hU : HasIndex U (n + 1)) (hV : HasIndex V (n + 1))
    (hU' : HasIndex (Fixed p U) (r + 1)) (hV' : HasIndex (Fixed p V) (r + 1))
    (a : ConeOrientation U (n + 1)) (b : ConeOrientation V (n + 1))
    (a' : ConeOrientation (Fixed p U) (r + 1)) (b' : ConeOrientation (Fixed p V) (r + 1))
    (f : EquivariantMap (Cg p) U V) :
    (p : ℤ) ∣ coneDegree a b ⟨f, f.continuous_toFun⟩ ↔
      (p : ℤ) ∣ coneDegree a' b' ⟨onFixed p f, (onFixed p f).continuous_toFun⟩ := by
  obtain ⟨t, ht⟩ := exists_ne_zero_coh_two (p := p)
  have hK := taut_and_finiteType K hd ht
  have hL := taut_and_finiteType L he ht
  have hSU : SphereAction p U n r := ⟨hU.isSphere p, hU'.isSphere p, hK.1, t, ht, hK.2⟩
  have hSV : SphereAction p V n r := ⟨hV.isSphere p, hV'.isSphere p, hL.1, t, ht, hL.2⟩
  obtain ⟨x, hx⟩ := (hU.isSphere p).exists_orientation
  obtain ⟨y, hy⟩ := (hV.isSphere p).exists_orientation
  obtain ⟨u, hu⟩ := (hU'.isSphere p).exists_orientation
  obtain ⟨v, hv⟩ := (hV'.isSphere p).exists_orientation
  rw [← not_iff_not, ← degree_ne_zero_iff_not_dvd hU hV a b hSU.sphere hx hy f,
    ← degree_ne_zero_iff_not_dvd hU' hV' a' b' hSU.fixed hu hv (onFixed p f)]
  exact (BorelEuler.degree_ne_zero_iff hSU hSV hx hy hu hv f).symm

omit [T2Space U] [T2Space V] in
/-- **Degrees modulo `p` of maps to free complexes.** If `V` has no fixed points, all degrees are
prime to `p`. -/
theorem not_dvd_coneDegree_of_isEmpty (L : GCWComplex.{0, 0} (Cg p) (univ : Set V)) {e : ℕ}
    (he : L.skeletonLT e = univ) {n : ℕ} (hU : HasIndex U (n + 1)) (hV : HasIndex V (n + 1))
    (hV' : IsEmpty (Fixed p V)) (a : ConeOrientation U (n + 1)) (b : ConeOrientation V (n + 1))
    (f : EquivariantMap (Cg p) U V) : ¬ (p : ℤ) ∣ coneDegree a b ⟨f, f.continuous_toFun⟩ := by
  obtain ⟨t, ht⟩ := exists_ne_zero_coh_two (p := p)
  have hfin : IsFiniteSType (ZMod p) {a | BorelClass.Powers ⟨2, t⟩ a} V :=
    isFiniteSType_of_map (taut_and_finiteType L he ht).2
      { toFun := fun v => ⟨v, fun hv => hV'.false ⟨v, hv⟩⟩
        continuous_toFun := continuous_id.subtype_mk _
        map_smul' := fun _ _ => rfl }
  obtain ⟨x, hx⟩ := (hU.isSphere p).exists_orientation
  obtain ⟨y, hy⟩ := (hV.isSphere p).exists_orientation
  rw [← degree_ne_zero_iff_not_dvd hU hV a b (hU.isSphere p) hx hy f]
  exact degree_ne_zero_free _ (hV.isSphere p) ht hfin hx hy f

end Cyclic

section Weyl

variable {G X Y : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y] [MulAction G Y] {d : Subgroup G → ℕ}
  {p : ℕ} [Fact p.Prime] {K L : Subgroup G}

omit [Finite G] [TopologicalSpace G] [DiscreteTopology G] in
/-- If `K` is normal of prime index `p` in `L`, the group `L/K` is the image of a homomorphism from
the cyclic group of order `p` to `WK`. -/
theorem exists_cyclic_hom (hN : L ≤ Subgroup.normalizer (K : Set G)) (hi : K.relIndex L = p) :
    ∃ φ : Cg p →* NormalizerQuotient K, ∀ w : NormalizerQuotient K, w ∈ φ.range ↔
      ∃ l : L, (⟨l, hN l.2⟩ : Subgroup.normalizer (K : Set G)) = w := by
  let N := Subgroup.normalizer (K : Set G)
  let Q : Subgroup (NormalizerQuotient K) :=
    (L.subgroupOf N).map (QuotientGroup.mk' (K.subgroupOf N))
  have hQ : Nat.card Q = p := by
    have h1 := Subgroup.relIndex_ker (L.subgroupOf N) (QuotientGroup.mk' (K.subgroupOf N))
    rw [QuotientGroup.ker_mk', Subgroup.relIndex_subgroupOf hN, hi] at h1
    exact h1.symm
  let e : Cg p ≃* Q := mulEquivOfPrimeCardEq (p := p)
    (by rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]) hQ
  refine ⟨Q.subtype.comp e.toMonoidHom, fun w => ?_⟩
  have h2 : w ∈ (Q.subtype.comp e.toMonoidHom).range ↔ w ∈ Q := by
    constructor
    · rintro ⟨z, rfl⟩
      exact (e z).2
    · exact fun h => ⟨e.symm ⟨w, h⟩, congrArg Subtype.val (e.apply_symm_apply ⟨w, h⟩)⟩
  rw [h2]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨⟨n, hn⟩, rfl⟩
  · rintro ⟨l, rfl⟩
    exact ⟨_, l.2, rfl⟩

/-- **The degrees at `K` and at `L`** for a normal subgroup `K` of prime index `p` in `L`. For a
`G`-map between homotopy representations with the same dimension function, `p` divides the degree
of `f^K` if and only if `X^L` is not empty and `p` divides the degree of `f^L`
(tom Dieck, III(4.29)). -/
theorem dvd_coneDegree_iff_of_prime_index (hX : Geometric X d) (hY : Geometric Y d)
    (f : GMap G X Y) (hle : K ≤ L) (hN : L ≤ Subgroup.normalizer (K : Set G))
    (hi : K.relIndex L = p) {n : ℕ} (hK : d K = n + 1)
    (a : ConeOrientation (fixedPoints K X) (n + 1))
    (b : ConeOrientation (fixedPoints K Y) (n + 1)) :
    (d L = 0 → ¬ (p : ℤ) ∣ coneDegree a b (fixedPointsMap f.1 f.2 K)) ∧
    ∀ (r : ℕ) (_ : d L = r + 1) (a' : ConeOrientation (fixedPoints L X) (r + 1))
      (b' : ConeOrientation (fixedPoints L Y) (r + 1)),
      ((p : ℤ) ∣ coneDegree a b (fixedPointsMap f.1 f.2 K) ↔
        (p : ℤ) ∣ coneDegree a' b' (fixedPointsMap f.1 f.2 L)) := by
  have := hX.continuous
  have := hY.continuous
  have := hX.toGeneralized.t2Space
  have := hY.toGeneralized.t2Space
  obtain ⟨φ, hφ⟩ := exists_cyclic_hom hN hi
  let _ : MulAction (Cg p) (fixedPoints K X) := MulAction.compHom _ φ
  let _ : MulAction (Cg p) (fixedPoints K Y) := MulAction.compHom _ φ
  let _ : TopologicalSpace (Cg p) := ⊥
  have : DiscreteTopology (Cg p) := ⟨rfl⟩
  have : ContinuousSMul (Cg p) (fixedPoints K X) :=
    ⟨(continuous_smul (M := NormalizerQuotient K) (X := fixedPoints K X)).comp
      ((continuous_of_discreteTopology (f := φ)).prodMap continuous_id)⟩
  have : ContinuousSMul (Cg p) (fixedPoints K Y) :=
    ⟨(continuous_smul (M := NormalizerQuotient K) (X := fixedPoints K Y)).comp
      ((continuous_of_discreteTopology (f := φ)).prodMap continuous_id)⟩
  have hc (Z : Type) [TopologicalSpace Z] [T2Space Z] [MulAction G Z] [ContinuousSMul G Z]
      (hZ : ∃ (C : GCWComplex.{0, 0} G (univ : Set Z)) (m : ℕ), C.skeleton m = univ) :
      ∃ (C : GCWComplex.{0, 0} (NormalizerQuotient K) (univ : Set (fixedPoints K Z))) (m : ℕ),
        C.skeletonLT m = univ := by
    obtain ⟨C, m, hm⟩ := hZ
    refine ⟨(C.weylPair K).copy preimage_univ.symm preimage_empty.symm, m + 1, ?_⟩
    exact eq_univ_of_forall fun x => (C.mem_weylPair_skeletonLT K (m + 1) x).mpr
      (by rw [show C.skeletonLT (m + 1) = univ from hm]; trivial)
  obtain ⟨C, m, hm⟩ := hc X hX.bounded
  obtain ⟨D, k, hk⟩ := hc Y hY.bounded
  obtain ⟨C', hC'⟩ := exists_pullbackComplex φ (fun _ _ => rfl) C
  obtain ⟨D', hD'⟩ := exists_pullbackComplex φ (fun _ _ => rfl) D
  have hfix (Z : Type) [MulAction G Z] (z : fixedPoints K Z) :
      (∀ c : Cg p, φ c • z = z) ↔ (z : Z) ∈ fixedPoints L Z := by
    constructor
    · intro h l
      obtain ⟨c, hc⟩ := (hφ _).mpr ⟨l, rfl⟩
      have h1 := h c
      rw [show φ c = _ from hc] at h1
      exact congrArg Subtype.val h1
    · intro h c
      obtain ⟨l, hl⟩ := (hφ (φ c)).mp ⟨c, rfl⟩
      rw [← hl]
      exact Subtype.ext (h l)
  let F : EquivariantMap (Cg p) (fixedPoints K X) (fixedPoints K Y) :=
    { toFun := fixedPointsMap f.1 f.2 K
      continuous_toFun := (fixedPointsMap f.1 f.2 K).continuous
      map_smul' := fun c x => by
        obtain ⟨n, hn⟩ := QuotientGroup.mk_surjective (φ c)
        change fixedPointsMap f.1 f.2 K (φ c • x) = φ c • fixedPointsMap f.1 f.2 K x
        rw [← hn]
        exact Subtype.ext (f.2 n x) }
  have hsX := hX.spheres K (isClosed_discrete _)
  have hsY := hY.spheres K (isClosed_discrete _)
  have htX := hX.spheres L (isClosed_discrete _)
  have htY := hY.spheres L (isClosed_discrete _)
  rw [hK] at hsX hsY
  refine ⟨fun h0 => ?_, fun r hr a' b' => ?_⟩
  · rw [h0] at htY
    refine not_dvd_coneDegree_of_isEmpty D' ((hD' k).trans hk) hsX hsY ⟨fun y => ?_⟩ a b F
    exact empty_model.false (htY.some ⟨y.1, (hfix Y y.1).mp y.2⟩)
  · rw [hr] at htX htY
    let eX : fixedPoints L X ≃ₜ Fixed p (fixedPoints K X) :=
      { toFun := fun x => ⟨⟨x, fun k => x.2 ⟨k, hle k.2⟩⟩, (hfix X _).mpr x.2⟩
        invFun := fun x => ⟨x.1, (hfix X x.1).mp x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    let eY : fixedPoints L Y ≃ₜ Fixed p (fixedPoints K Y) :=
      { toFun := fun x => ⟨⟨x, fun k => x.2 ⟨k, hle k.2⟩⟩, (hfix Y _).mpr x.2⟩
        invFun := fun x => ⟨x.1, (hfix Y x.1).mp x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    let a'' := a'.push eX.toHomotopyEquiv
    let b'' := b'.push eY.toHomotopyEquiv
    have h1 := dvd_coneDegree_fixed_iff C' ((hC' m).trans hm) D' ((hD' k).trans hk) hsX hsY
      ⟨eX.symm.toHomotopyEquiv.trans htX.some⟩ ⟨eY.symm.toHomotopyEquiv.trans htY.some⟩
      a b a'' b'' F
    refine h1.trans ?_
    have h2 : (⟨onFixed p F, (onFixed p F).continuous_toFun⟩ : C(_, _)).comp
        eX.toHomotopyEquiv.toFun =
        eY.toHomotopyEquiv.toFun.comp (fixedPointsMap f.1 f.2 L) := rfl
    have h3 := congrArg (coneDegree a' b'') h2
    rw [coneDegree_comp a' a'' b'', coneDegree_comp a' b' b'', a'.coneDegree_push,
      b'.coneDegree_push, mul_one, one_mul] at h3
    rw [h3]

/-- The statement for the degree functions. -/
theorem dvd_degreeFunction_iff (hX : Geometric X d) (hY : Geometric Y d) (oX : RepOrientation X d)
    (oY : RepOrientation Y d) (f : GMap G X Y) (hle : K ≤ L)
    (hN : L ≤ Subgroup.normalizer (K : Set G)) (hi : K.relIndex L = p) :
    (p : ℤ) ∣ degreeFunction oX oY f K ↔ (p : ℤ) ∣ degreeFunction oX oY f L := by
  have := hX.continuous
  have h1 : ¬ (p : ℤ) ∣ 1 := fun h =>
    (Nat.prime_iff_prime_int.mp Fact.out).not_isUnit (isUnit_of_dvd_one h)
  rcases Nat.eq_zero_or_eq_succ_pred (d K) with h | h
  · have h' : d L = 0 := Nat.le_zero.mp ((hX.antitone hle).trans h.le)
    rw [degreeFunction_of_eq_zero _ _ _ h, degreeFunction_of_eq_zero _ _ _ h']
  · have h2 := dvd_coneDegree_iff_of_prime_index hX hY f hle hN hi h (oX.gen K _ h)
      (oY.gen K _ h)
    rw [degreeFunction_eq _ _ _ h]
    rcases Nat.eq_zero_or_eq_succ_pred (d L) with h' | h'
    · rw [degreeFunction_of_eq_zero _ _ _ h']
      exact iff_of_false (h2.1 h') h1
    · rw [degreeFunction_eq _ _ _ h']
      exact h2.2 _ h' _ _

end Weyl

end TopComb.HomotopyRep
