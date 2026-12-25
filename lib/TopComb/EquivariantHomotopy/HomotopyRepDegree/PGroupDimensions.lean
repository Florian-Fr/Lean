module

public import TopComb.EquivariantHomotopy.HomotopyRepDegree.PrimeIndex
public import TopComb.FixedPointSpheres.FixedSpheres
import Mathlib.GroupTheory.Sylow

/-!
# Maps of degree prime to `p` and the dimensions of fixed sets

Let `X` and `Y` be homotopy representations of a finite group `G` and let `f : X → Y` be a
`G`-map between homotopy spheres of the same dimension whose degree is prime to `p`. For every
`p`-subgroup `H` of `G` the fixed sets `X^H` and `Y^H` are homotopy spheres of the same dimension,
and the degree of `f^H` is prime to `p`.

For the cyclic group of order `p` the Euler classes of the localization theorem have degrees which
depend on the dimensions of the fixed sets. If these dimensions differ, naturality of the
orientation classes in Borel cohomology gives degree zero modulo `p`. The general case follows by
induction along a chain of normal subgroups of index `p`.

* `TopComb.HomotopyRep.eq_of_not_dvd_coneDegree`: the dimensions for the cyclic group;
* `TopComb.HomotopyRep.dim_eq_and_not_dvd_of_prime_index`: one step for a normal subgroup of
  index `p`;
* `TopComb.HomotopyRep.dim_eq_and_not_dvd_of_isPGroup`: the statement for `p`-subgroups.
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

section Cyclic

variable {p : ℕ} [Fact p.Prime] [TopologicalSpace (Cg p)] [DiscreteTopology (Cg p)] {U V : Type}
  [TopologicalSpace U] [T2Space U] [MulAction (Cg p) U] [ContinuousSMul (Cg p) U]
  [TopologicalSpace V] [T2Space V] [MulAction (Cg p) V] [ContinuousSMul (Cg p) V]

omit [TopologicalSpace (Cg p)] [DiscreteTopology (Cg p)] [ContinuousSMul (Cg p) U]
  [ContinuousSMul (Cg p) V] in
/-- For cohomology spheres of the same dimension whose fixed sets are cohomology spheres of
different dimensions, every equivariant map has degree zero modulo `p`. -/
theorem degree_eq_zero_of_ne [ContinuousConstSMul (Cg p) U] [ContinuousConstSMul (Cg p) V]
    {n r s : ℕ} (hU : SphereAction p U n r) (hV : SphereAction p V n s) (hrs : r ≠ s)
    {x : Reduced p U n} (hx : x ≠ 0) (y : Reduced p V n) (f : EquivariantMap (Cg p) U V) :
    BorelEuler.degree p hU.sphere hx y f = 0 := by
  obtain ⟨u, hu⟩ := hU.fixed.exists_orientation
  obtain ⟨v, hv⟩ := hV.fixed.exists_orientation
  have e := restriction_natural f n (hV.thom y)
  have h0 : reducedPull p (onFixed p f) s v = 0 := by
    obtain ⟨w, hw⟩ := (constants p (Fixed p U) s).mkQ_surjective
      (reducedPull p (onFixed p f) s v)
    rw [← hw]
    exact hU.fixed.reduce_eq_zero_of_ne hrs.symm w
  rw [euler_spec hV y hv, external_natural p _ (fixed_trivial p U), h0, map_zero,
    thom_natural hU hV, degree_spec p hU.sphere hx, map_smul, map_smul] at e
  refine (smul_eq_zero.mp e.symm).resolve_right fun h => hx ?_
  exact hU.thom.injective ((hU.reducedRestriction_bijective.1 (h.trans (map_zero _).symm)).trans
    (map_zero _).symm)

/-- **Dimensions of fixed sets.** Let `U` and `V` be finite dimensional complexes over the cyclic
group of order `p` which are homotopy spheres of the same dimension, with fixed sets which are
homotopy spheres. If the degree of an equivariant map is prime to `p`, the fixed sets have the
same dimension. The index `0` stands for the empty sphere. -/
theorem eq_of_not_dvd_coneDegree (K : GCWComplex.{0, 0} (Cg p) (univ : Set U)) {d : ℕ}
    (hd : K.skeletonLT d = univ) (L : GCWComplex.{0, 0} (Cg p) (univ : Set V)) {e : ℕ}
    (he : L.skeletonLT e = univ) {n r s : ℕ} (hU : HasIndex U (n + 1)) (hV : HasIndex V (n + 1))
    (hU' : HasIndex (Fixed p U) r)
    (hV' : HasIndex (Fixed p V) s)
    (a : ConeOrientation U (n + 1)) (b : ConeOrientation V (n + 1)) (f : EquivariantMap (Cg p) U V)
    (h : ¬ (p : ℤ) ∣ coneDegree a b ⟨f, f.continuous_toFun⟩) : r = s := by
  obtain ⟨t, ht⟩ := exists_ne_zero_coh_two (p := p)
  have hK := taut_and_finiteType K hd ht
  have hL := taut_and_finiteType L he ht
  obtain ⟨x, hx⟩ := (hU.isSphere p).exists_orientation
  obtain ⟨y, hy⟩ := (hV.isSphere p).exists_orientation
  rw [← degree_ne_zero_iff_not_dvd hU hV a b (hU.isSphere p) hx hy f] at h
  rcases Nat.eq_zero_or_eq_succ_pred s with hs | hs
  · -- a fixed point of `U` would be sent to a fixed point of `V`
    have hF : IsEmpty (Fixed p V) := hV'.zero_iff.mp hs
    rw [hs]
    exact hU'.zero_iff.mpr ⟨fun z => hF.false (onFixed p f z)⟩
  rw [hs] at hV'
  have hFV : Nonempty (Fixed p V) := by
    by_contra hF
    exact Nat.succ_ne_zero _ (hV'.zero_iff.mpr (not_nonempty_iff.mp hF))
  rcases Nat.eq_zero_or_eq_succ_pred r with hr | hr
  · -- the Euler class of `U` is different from zero, the one of `V` is zero
    have hF : IsEmpty (Fixed p U) := hU'.zero_iff.mp hr
    have hfin : IsFiniteSType (ZMod p) {a | BorelClass.Powers ⟨2, t⟩ a} U :=
      isFiniteSType_of_map hK.2
        { toFun := fun v => ⟨v, fun hv => hF.false ⟨v, hv⟩⟩
          continuous_toFun := continuous_id.subtype_mk _
          map_smul' := fun _ _ => rfl }
    have h1 := freeEuler_degree_formula (hU.isSphere p) (hV.isSphere p) hx y f
    rw [freeEuler, transgression_eq_zero (hV.isSphere p) hFV y, zero_smul] at h1
    exact (smul_ne_zero h (freeEuler_ne_zero (hU.isSphere p) hx ht hfin) h1.symm).elim
  rw [hr] at hU'
  rw [hr, hs]
  by_contra hne
  have hSU : SphereAction p U n _ := ⟨hU.isSphere p, hU'.isSphere p, hK.1, t, ht, hK.2⟩
  have hSV : SphereAction p V n _ := ⟨hV.isSphere p, hV'.isSphere p, hL.1, t, ht, hL.2⟩
  exact h (degree_eq_zero_of_ne hSU hSV (fun h' => hne (congrArg _ h')) hx y f)

end Cyclic

section Weyl

variable {G X Y : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y] [MulAction G Y]
  {d d' : Subgroup G → ℕ} {p : ℕ} [Fact p.Prime] {K L : Subgroup G}

/-- **One step for a normal subgroup `K` of prime index `p` in `L`.** Let the fixed sets of `K` in
two homotopy representations have the same dimension and let the degree of `f^K` be prime to `p`.
The fixed sets of `L` have the same dimension, and the degree of `f^L` is prime to `p`. -/
theorem dim_eq_and_not_dvd_of_prime_index (hX : Geometric X d) (hY : Geometric Y d')
    (f : GMap G X Y) (hle : K ≤ L) (hN : L ≤ Subgroup.normalizer (K : Set G))
    (hi : K.relIndex L = p) {n : ℕ} (hK : d K = n + 1) (hK' : d' K = n + 1)
    (a : ConeOrientation (fixedPoints K X) (n + 1))
    (b : ConeOrientation (fixedPoints K Y) (n + 1))
    (h : ¬ (p : ℤ) ∣ coneDegree a b (fixedPointsMap f.1 f.2 K)) :
    d L = d' L ∧ ∀ (r : ℕ) (_ : d L = r + 1) (a' : ConeOrientation (fixedPoints L X) (r + 1))
      (b' : ConeOrientation (fixedPoints L Y) (r + 1)),
      ¬ (p : ℤ) ∣ coneDegree a' b' (fixedPointsMap f.1 f.2 L) := by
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
  -- the fixed sets are finite dimensional complexes over the Weyl group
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
  -- the points fixed by the cyclic group are the points fixed by `L`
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
  rw [hK] at hsX
  rw [hK'] at hsY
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
  have hd := eq_of_not_dvd_coneDegree C' ((hC' m).trans hm) D' ((hD' k).trans hk) hsX hsY
    ⟨eX.symm.toHomotopyEquiv.trans htX.some⟩ ⟨eY.symm.toHomotopyEquiv.trans htY.some⟩ a b F h
  refine ⟨hd, fun r hr a' b' => ?_⟩
  rw [hr] at htX
  rw [← hd, hr] at htY
  let a'' := a'.push eX.toHomotopyEquiv
  let b'' := b'.push eY.toHomotopyEquiv
  have h1 := dvd_coneDegree_fixed_iff C' ((hC' m).trans hm) D' ((hD' k).trans hk) hsX hsY
    ⟨eX.symm.toHomotopyEquiv.trans htX.some⟩ ⟨eY.symm.toHomotopyEquiv.trans htY.some⟩
    a b a'' b'' F
  have h2 : (⟨onFixed p F, (onFixed p F).continuous_toFun⟩ : C(_, _)).comp
      eX.toHomotopyEquiv.toFun =
      eY.toHomotopyEquiv.toFun.comp (fixedPointsMap f.1 f.2 L) := rfl
  have h3 := congrArg (coneDegree a' b'') h2
  rw [coneDegree_comp a' a'' b'', coneDegree_comp a' b' b'', a'.coneDegree_push,
    b'.coneDegree_push, mul_one, one_mul] at h3
  rw [← h3]
  exact fun h4 => h (h1.mpr h4)

/-- **Maps of degree prime to `p` preserve the dimensions of the fixed sets of `p`-groups.** Let `X`
and `Y` be homotopy representations of a finite group `G` of the same dimension, and let `f` be a
`G`-map of degree prime to `p`. For every `p`-subgroup `H` the fixed sets `X^H` and `Y^H` have the
same dimension, and the degree of `f^H` is prime to `p`. -/
theorem dim_eq_and_not_dvd_of_isPGroup (hX : Geometric X d) (hY : Geometric Y d')
    (f : GMap G X Y) {n : ℕ} (hd : d ⊥ = n + 1) (hd' : d' ⊥ = n + 1)
    (a : ConeOrientation (fixedPoints (⊥ : Subgroup G) X) (n + 1))
    (b : ConeOrientation (fixedPoints (⊥ : Subgroup G) Y) (n + 1))
    (h : ¬ (p : ℤ) ∣ coneDegree a b (fixedPointsMap f.1 f.2 ⊥)) {H : Subgroup G}
    (hH : IsPGroup p H) :
    d H = d' H ∧ ∀ (r : ℕ) (_ : d H = r + 1) (a' : ConeOrientation (fixedPoints H X) (r + 1))
      (b' : ConeOrientation (fixedPoints H Y) (r + 1)),
      ¬ (p : ℤ) ∣ coneDegree a' b' (fixedPointsMap f.1 f.2 H) := by
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hH
  clear hH
  induction k generalizing H with
  | zero =>
    obtain rfl : H = ⊥ := Subgroup.card_eq_one.mp (hk.trans (pow_zero p))
    refine ⟨hd.trans hd'.symm, fun r hr a' b' h1 => h ?_⟩
    obtain rfl : r = n := by omega
    have h2 := coneDegree_comp a a' b (fixedPointsMap f.1 f.2 ⊥) (.id _)
    have h3 := coneDegree_comp a' b' b (.id _) (fixedPointsMap f.1 f.2 ⊥)
    rw [ContinuousMap.comp_id] at h2
    rw [ContinuousMap.id_comp] at h3
    rw [h2, h3]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _
  | succ k ih =>
    -- a subgroup of index `p` of a `p`-group is normal
    obtain ⟨K', hK'⟩ := Sylow.exists_subgroup_card_pow_prime (G := H) p
      (n := k) (hk ▸ pow_dvd_pow p k.le_succ)
    have hcard : Nat.card (K'.map H.subtype) = p ^ k :=
      (Subgroup.card_map_of_injective H.subtype_injective).trans hK'
    have hle : K'.map H.subtype ≤ H := Subgroup.map_subtype_le K'
    have hidx : K'.index = p := by
      have h1 := K'.card_mul_index
      rw [hK', hk, pow_succ] at h1
      exact Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos k) h1
    have hnormal : K'.Normal := Subgroup.normal_of_index_eq_minFac_card (by
      rw [hidx, hk, (Fact.out : p.Prime).pow_minFac k.succ_ne_zero])
    have hsub : (K'.map H.subtype).subgroupOf H = K' :=
      Subgroup.comap_map_eq_self_of_injective H.subtype_injective K'
    have hN : H ≤ Subgroup.normalizer (K'.map H.subtype : Set G) :=
      (Subgroup.normal_subgroupOf_iff_le_normalizer hle).mp (by rw [hsub]; exact hnormal)
    have hi : (K'.map H.subtype).relIndex H = p := by rw [Subgroup.relIndex, hsub, hidx]
    obtain ⟨h1, h2⟩ := ih hcard
    rcases Nat.eq_zero_or_eq_succ_pred (d (K'.map H.subtype)) with h0 | h0
    · have h3 : d H = 0 := Nat.le_zero.mp ((hX.antitone hle).trans h0.le)
      have h4 : d' H = 0 := Nat.le_zero.mp ((hY.antitone hle).trans (h1.symm.trans h0).le)
      exact ⟨h3.trans h4.symm, fun r hr => absurd (h3.symm.trans hr) (Nat.succ_ne_zero r).symm⟩
    · have hsX := hX.spheres (K'.map H.subtype) (isClosed_discrete _)
      have hsY := hY.spheres (K'.map H.subtype) (isClosed_discrete _)
      rw [h0] at hsX
      rw [← h1, h0] at hsY
      obtain ⟨a₁⟩ := nonempty_equiv_int hsX
      obtain ⟨b₁⟩ := nonempty_equiv_int hsY
      exact dim_eq_and_not_dvd_of_prime_index hX hY f hle hN hi h0 (h1.symm.trans h0) a₁ b₁
        (h2 _ h0 a₁ b₁)

end Weyl

end TopComb.HomotopyRep
