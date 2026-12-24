module

public import TopComb.EquivariantHomotopy.HomotopyRepDegree.PrimeDegrees
public import TopComb.EquivariantHomotopy.HomotopyRepPicard.LinearDegrees

/-!
# Degree functions of joins

Joining a `G`-map `f : X → Y` between homotopy representations with the identity of a homotopy
representation `W` does not change the degrees, up to the signs given by the orientations (compare
T. tom Dieck, *Transformation Groups*, II §10, p. 175).

* `TopComb.HomotopyRep.associated_degreeFunction_coneDegree`: degrees for arbitrary generators;
* `TopComb.HomotopyRep.exists_join_map`: the map `f * id` between spaces of the `G`-homotopy type of
  the joins `X * W` and `Y * W`;
* `TopComb.HomotopyRep.exists_join_selfMap`: the join of two self-maps.
-/

@[expose] public section

noncomputable section

open Set MulAction
open ContinuousMap (HomotopyEquiv)

namespace TopComb

open HomotopySphere ConeCohomology

/-- The degree of a map between homotopy spheres agrees up to sign with the degree of a self-map
obtained by composition with a homotopy equivalence. -/
theorem ConeCohomology.associated_coneDegree {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
    {n : ℕ} (hU : HasIndex U n) (a : ConeOrientation U n) (b : ConeOrientation V n)
    (e : HomotopyEquiv U V) (φ : C(U, V)) :
    Associated (coneDegree a b φ) (degree n (e.invFun.comp φ)) := by
  have h1 : (e.toFun.comp (e.invFun.comp φ)).Homotopic φ :=
    e.right_inv.comp (ContinuousMap.Homotopic.refl φ)
  rw [← coneDegree_homotopic a b h1, coneDegree_comp a a b, coneDegree_self hU]
  exact (associated_unit_mul_left _ _ (isUnit_coneDegree a b e))

namespace HomotopyRep

variable {G X Y W A B : Type} [Group G] [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y]
  [MulAction G Y] [TopologicalSpace W] [MulAction G W] [TopologicalSpace A] [MulAction G A]
  [TopologicalSpace B] [MulAction G B] {d d' : Subgroup G → ℕ}

/-- The values of the degree function are, up to sign, the degrees for arbitrary generators; this
includes the groups with empty fixed sets. -/
theorem associated_degreeFunction_coneDegree (oX : RepOrientation X d) (oY : RepOrientation Y d)
    (f : GMap G X Y) {H : Subgroup G} (hX : HasIndex (fixedPoints H X) (d H))
    (hY : HasIndex (fixedPoints H Y) (d H)) (a : ConeOrientation (fixedPoints H X) (d H))
    (b : ConeOrientation (fixedPoints H Y) (d H)) :
    Associated (degreeFunction oX oY f H) (coneDegree a b (fixedPointsMap f.1 f.2 H)) := by
  obtain ⟨e⟩ := hX
  obtain ⟨e'⟩ := hY
  let ε := e.trans e'.symm
  rcases Nat.eq_zero_or_eq_succ_pred (d H) with h | h
  · have he := (HasIndex.zero_iff ⟨h ▸ e⟩).mp rfl
    have h1 : fixedPointsMap f.1 f.2 H = ε.toFun := ContinuousMap.ext fun x => (he.false x).elim
    rw [degreeFunction_of_eq_zero _ _ _ h, h1]
    exact (associated_one_iff_isUnit.mpr (isUnit_coneDegree a b ε)).symm
  · rw [degreeFunction_eq _ _ _ h]
    have key (n : ℕ) (hn : d H = n) (a' : ConeOrientation (fixedPoints H X) n)
        (b' : ConeOrientation (fixedPoints H Y) n) :
        Associated (coneDegree a' b' (fixedPointsMap f.1 f.2 H))
          (coneDegree a b (fixedPointsMap f.1 f.2 H)) := by
      subst hn
      exact (associated_coneDegree ⟨e⟩ a' b' ε _).trans (associated_coneDegree ⟨e⟩ a b ε _).symm
    exact key _ h _ _

/-- **Joining with an identity** does not change the degrees up to sign: for spaces `A` and `B` of
the `G`-homotopy type of `X * W` and `Y * W` there is a map `F : A → B`, corresponding to `f * id`,
with the degrees of `f`. -/
theorem exists_join_map (hX : ∀ H : Subgroup G, HasIndex (fixedPoints H X) (d H))
    (hY : ∀ H : Subgroup G, HasIndex (fixedPoints H Y) (d H))
    (hW : ∀ H : Subgroup G, HasIndex (fixedPoints H W) (d' H))
    (hA : GHomotopyEquivalent G A (PairJoin X W)) (hB : GHomotopyEquivalent G B (PairJoin Y W))
    (oX : RepOrientation X d) (oY : RepOrientation Y d) (oA : RepOrientation A (d + d'))
    (oB : RepOrientation B (d + d')) (f : GMap G X Y) :
    ∃ F : GMap G A B, ∀ H, Associated (degreeFunction oA oB F H) (degreeFunction oX oY f H) := by
  obtain ⟨α, α', hα, hα'⟩ := hA
  obtain ⟨β, β', hβ, hβ'⟩ := hB
  refine ⟨β'.comp ((PairJoin.gmap f GMap.id).comp α), fun H => ?_⟩
  have iX := hX H
  have iY := hY H
  have iXW : HasIndex (PairJoin (fixedPoints H X) (fixedPoints H W)) (d H + d' H) := iX.join (hW H)
  have iYW : HasIndex (PairJoin (fixedPoints H Y) (fixedPoints H W)) (d H + d' H) := iY.join (hW H)
  let eA : HomotopyEquiv (fixedPoints H A) (PairJoin (fixedPoints H X) (fixedPoints H W)) :=
    (fixedHomotopyEquiv α α' hα hα' H).trans (PairJoin.fixed H).toHomotopyEquiv
  let eB : HomotopyEquiv (fixedPoints H B) (PairJoin (fixedPoints H Y) (fixedPoints H W)) :=
    (fixedHomotopyEquiv β β' hβ hβ' H).trans (PairJoin.fixed H).toHomotopyEquiv
  have iA : HasIndex (fixedPoints H A) (d H + d' H) := ⟨eA.trans iXW.some⟩
  have iB : HasIndex (fixedPoints H B) (d H + d' H) := ⟨eB.trans iYW.some⟩
  obtain ⟨a⟩ := nonempty_equiv_int iA
  obtain ⟨b⟩ := nonempty_equiv_int iB
  obtain ⟨p⟩ := nonempty_equiv_int iXW
  obtain ⟨q⟩ := nonempty_equiv_int iYW
  obtain ⟨x⟩ := nonempty_equiv_int iX
  obtain ⟨y⟩ := nonempty_equiv_int iY
  let e : HomotopyEquiv (fixedPoints H X) (fixedPoints H Y) := iX.some.trans iY.some.symm
  let φ := fixedPointsMap f.1 f.2 H
  have h1 : fixedPointsMap (β'.comp ((PairJoin.gmap f GMap.id).comp α)).1
      (β'.comp ((PairJoin.gmap f GMap.id).comp α)).2 H =
      eB.invFun.comp ((PairJoin.map φ (.id (fixedPoints H W))).comp eA.toFun) := rfl
  refine (associated_degreeFunction_coneDegree oA oB _ iA iB a b).trans ?_
  refine Associated.trans ?_ (associated_degreeFunction_coneDegree oX oY f iX iY x y).symm
  rw [h1, coneDegree_comp a q b, coneDegree_comp a p q]
  refine (associated_unit_mul_left _ _ (isUnit_coneDegree q b eB.symm)).trans ?_
  refine (associated_mul_unit_left _ _ (isUnit_coneDegree a p eA)).trans ?_
  refine (associated_coneDegree iXW p q (PairJoin.homotopyEquiv e (.refl _)) _).trans ?_
  have h2 : (PairJoin.homotopyEquiv e (.refl (fixedPoints H W))).invFun.comp
      (PairJoin.map φ (.id (fixedPoints H W))) =
      PairJoin.map (e.invFun.comp φ) (.id (fixedPoints H W)) := rfl
  rw [h2, degree_map_id (hW H)]
  exact (associated_coneDegree iX x y e φ).symm

/-- **The join of two self-maps** has the product of the degree functions. -/
theorem exists_join_selfMap (hX : ∀ H : Subgroup G, HasIndex (fixedPoints H X) (d H))
    (hW : ∀ H : Subgroup G, HasIndex (fixedPoints H W) (d' H))
    (hA : GHomotopyEquivalent G A (PairJoin X W)) (f : GMap G X X) (g : GMap G W W) :
    ∃ F : GMap G A A, ∀ H,
      selfDegree (d + d') F H = selfDegree d f H * selfDegree d' g H := by
  obtain ⟨α, α', hα, hα'⟩ := hA
  refine ⟨α'.comp ((PairJoin.gmap f g).comp α), fun H => ?_⟩
  let eA : HomotopyEquiv (fixedPoints H A) (PairJoin (fixedPoints H X) (fixedPoints H W)) :=
    (fixedHomotopyEquiv α α' hα hα' H).trans (PairJoin.fixed H).toHomotopyEquiv
  rw [selfDegree, selfDegree, selfDegree, ← degree_map (hX H) (hW H)]
  refine degree_conj _ eA _ _ ?_
  have h1 : eA.toFun.comp (fixedPointsMap (α'.comp ((PairJoin.gmap f g).comp α)).1
      (α'.comp ((PairJoin.gmap f g).comp α)).2 H) = (eA.toFun.comp eA.invFun).comp
        ((PairJoin.map (fixedPointsMap f.1 f.2 H) (fixedPointsMap g.1 g.2 H)).comp eA.toFun) := rfl
  rw [h1]
  exact eA.right_inv.comp (ContinuousMap.Homotopic.refl _)

end HomotopyRep

end TopComb
