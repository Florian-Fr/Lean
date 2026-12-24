module

public import TopComb.EquivariantHomotopy.HomotopyRepDegree.PrimeDegrees
public import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.ModelMaps
public import TopComb.GCW.HopfTheoremLie.WeylRestriction

/-!
# Degrees of a map and of the corresponding maps for the finite Weyl groups

Let `G` be a compact Lie group, `K` a closed subgroup with finite `WK`, and `f : T → T'` a `G`-map
between spaces with cell models with the same dimension function. The `WK`-spaces `T^K` and `T'^K`
are `WK`-homotopy equivalent to homotopy representations `Z` and `Z'` of the finite group `WK`. This
file compares the degrees of `f` at the groups `H` with `K ≤ H ≤ NK` with the degrees of the
corresponding map `Z → Z'` at the subgroups of `WK`.

* `TopComb.HomotopyRep.weylDegree`: the degree of `φ^L` for a `WK`-map `φ : T^K → Z` and `L ≤ WK`.
* `TopComb.HomotopyRep.degreeFunction_mul_weylDegree`: the degrees in a square which commutes up to
  `WK`-homotopy.
* `TopComb.HomotopyRep.CellModel.exists_weylMap_associated`: the degrees of `f^K` and of `Z → Z'`
  agree up to sign.
* `TopComb.HomotopyRep.CellModel.exists_weylMap_self`: for a self-map of `T` the degrees agree.
* `TopComb.HomotopyRep.CellModel.exists_dvd_degreeFunction_iff`: if a prime `p` divides `|WK|`,
  there is a closed subgroup `L` larger than `K` such that `p` divides the degree of `f` at `K` if
  and only if it divides the degree at `L`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction
open ContinuousMap (HomotopyEquiv)

namespace TopComb.HomotopyRep

open HomotopySphere ConeCohomology

variable {G T T' : Type} [Group G] [TopologicalSpace T] [MulAction G T] [TopologicalSpace T']
  [MulAction G T'] {d : Subgroup G → ℕ} {K : Subgroup G} {Z Z' : Type} [TopologicalSpace Z]
  [MulAction (NormalizerQuotient K) Z] [TopologicalSpace Z'] [MulAction (NormalizerQuotient K) Z']

/-- The degree of `φ^L` for a `WK`-map `φ : T^K → Z` and a subgroup `L` of `WK`. The space `(T^K)^L`
is identified with `T^H` for the preimage `H` of `L` in `NK`. The value is one if the dimension
function is zero at `L`. -/
def weylDegree (oT : RepOrientation T d) (oZ : RepOrientation Z (weylDimFunction d K))
    (φ : GMap (NormalizerQuotient K) (fixedPoints K T) Z) (L : Subgroup (NormalizerQuotient K)) :
    ℤ :=
  if h : d (weylPreimage K L) = 0 then 1 else
    coneDegree (oT.gen (weylPreimage K L) (d (weylPreimage K L) - 1) (by omega))
      (oZ.gen L (d (weylPreimage K L) - 1) (show d (weylPreimage K L) = _ by omega))
      ((fixedPointsMap φ.1 φ.2 L).comp ((isWeylModel_subtype K T).fixedHomeomorph L).symm)

variable (oT : RepOrientation T d) (oT' : RepOrientation T' d)
  (oZ : RepOrientation Z (weylDimFunction d K)) (oZ' : RepOrientation Z' (weylDimFunction d K))

/-- The value of `weylDegree` if the dimension function is not zero. -/
theorem weylDegree_eq (φ : GMap (NormalizerQuotient K) (fixedPoints K T) Z)
    {L : Subgroup (NormalizerQuotient K)} {n : ℕ} (h : d (weylPreimage K L) = n + 1) :
    weylDegree oT oZ φ L = coneDegree (oT.gen (weylPreimage K L) n h) (oZ.gen L n h)
      ((fixedPointsMap φ.1 φ.2 L).comp ((isWeylModel_subtype K T).fixedHomeomorph L).symm) := by
  obtain rfl : n = d (weylPreimage K L) - 1 := by omega
  exact dite_eq_right (by omega)

/-- **Degrees in a homotopy commutative square** with sides `f^K`, `F : Z → Z'`, `φ : T^K → Z` and
`φ' : T'^K → Z'`. -/
theorem degreeFunction_mul_weylDegree (f : GMap G T T') (F : GMap (NormalizerQuotient K) Z Z')
    (φ : GMap (NormalizerQuotient K) (fixedPoints K T) Z)
    (φ' : GMap (NormalizerQuotient K) (fixedPoints K T') Z')
    (h : IsGHomotopic (NormalizerQuotient K) (F.comp φ).1 (φ'.comp (f.weyl K)).1)
    (L : Subgroup (NormalizerQuotient K)) :
    degreeFunction oZ oZ' F L * weylDegree oT oZ φ L =
      weylDegree oT' oZ' φ' L * degreeFunction oT oT' f (weylPreimage K L) := by
  rcases Nat.eq_zero_or_eq_succ_pred (d (weylPreimage K L)) with h0 | h0
  · rw [weylDegree, weylDegree, dite_eq_left h0, dite_eq_left h0,
      degreeFunction_of_eq_zero _ _ _ h0, degreeFunction_of_eq_zero (H := L) _ _ _ h0]
  · rw [weylDegree_eq _ _ _ h0, weylDegree_eq _ _ _ h0, degreeFunction_eq _ _ _ h0,
      degreeFunction_eq (H := L) _ _ _ h0, ← coneDegree_comp, ← coneDegree_comp]
    have h1 := (h.fixed L).comp (ContinuousMap.Homotopic.refl
      ⟨_, ((isWeylModel_subtype K T).fixedHomeomorph L).symm.continuous⟩)
    refine (coneDegree_homotopic _ _ h1).trans (congrArg _ (ContinuousMap.ext fun x => ?_))
    obtain ⟨y, rfl⟩ := ((isWeylModel_subtype K T).fixedHomeomorph L).surjective x
    have h2 : ((isWeylModel_subtype K T').fixedHomeomorph L).symm (fixedPointsMap f.1 f.2
        (weylPreimage K L) ((isWeylModel_subtype K T).fixedHomeomorph L y)) =
        fixedPointsMap (f.weyl K).1 (f.weyl K).2 L y :=
      (Homeomorph.symm_apply_eq _).mpr (Subtype.ext rfl)
    refine Eq.trans ?_ (congrArg (fixedPointsMap φ'.1 φ'.2 L) h2.symm)
    exact congrArg (fixedPointsMap (φ'.comp (f.weyl K)).1 (φ'.comp (f.weyl K)).2 L)
      (((isWeylModel_subtype K T).fixedHomeomorph L).symm_apply_apply y)

/-- `WK`-homotopy equivalences `T^K → Z` have degrees one and minus one. -/
theorem isUnit_weylDegree (φ : GMap (NormalizerQuotient K) (fixedPoints K T) Z)
    (ψ : GMap (NormalizerQuotient K) Z (fixedPoints K T))
    (h : IsGHomotopic (NormalizerQuotient K) (ψ.comp φ).1
      (GMap.id : GMap (NormalizerQuotient K) (fixedPoints K T) (fixedPoints K T)).1)
    (h' : IsGHomotopic (NormalizerQuotient K) (φ.comp ψ).1
      (GMap.id : GMap (NormalizerQuotient K) Z Z).1)
    (L : Subgroup (NormalizerQuotient K)) : IsUnit (weylDegree oT oZ φ L) := by
  rcases Nat.eq_zero_or_eq_succ_pred (d (weylPreimage K L)) with h0 | h0
  · rw [weylDegree, dite_eq_left h0]
    exact isUnit_one
  · rw [weylDegree_eq _ _ _ h0]
    let e : HomotopyEquiv (fixedPoints L (fixedPoints K T)) (fixedPoints L Z) :=
      ⟨fixedPointsMap φ.1 φ.2 L, fixedPointsMap ψ.1 ψ.2 L, h.fixed L, h'.fixed L⟩
    exact isUnit_coneDegree _ _
      (((isWeylModel_subtype K T).fixedHomeomorph L).symm.toHomotopyEquiv.trans e)

section Models

variable [TopologicalSpace G] [IsTopologicalGroup G] (M : CellModel G T d) (M' : CellModel G T' d)
  (hK : IsClosed (K : Set G)) (hW : Finite (NormalizerQuotient K))

include M hK hW

/-- **The degrees of a self-map and the finite Weyl group.** For a `G`-map `f : T → T` there are a
homotopy representation `Z` of the finite group `WK` and a `WK`-map `F : Z → Z` such that the degree
of `F^L`, for `L ≤ WK`, is the degree of `f` at the preimage of `L` in `NK`. -/
theorem CellModel.exists_weylMap_self (f : GMap G T T) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : MulAction (NormalizerQuotient K) Z)
      (_ : Geometric Z (weylDimFunction d K)) (oZ : RepOrientation Z (weylDimFunction d K))
      (F : GMap (NormalizerQuotient K) Z Z), ∀ L,
        degreeFunction oZ oZ F L = degreeFunction oT oT f (weylPreimage K L) := by
  have := discreteTopology_normalizerQuotient hK
  obtain ⟨Z, i1, i2, hZ, φ, ψ, h1, h2⟩ := M.weyl K hK hW
  obtain ⟨oZ⟩ := exists_repOrientation' hZ
  refine ⟨Z, i1, i2, hZ, oZ, φ.comp ((f.weyl K).comp ψ), fun L => ?_⟩
  have h3 := degreeFunction_mul_weylDegree oT oT oZ oZ f (φ.comp ((f.weyl K).comp ψ)) φ φ
    ((h1.comp_left (f.weyl K)).comp_left φ) L
  rw [mul_comm] at h3
  exact mul_left_cancel₀ (isUnit_weylDegree oT oZ φ ψ h1 h2 L).ne_zero h3

include M'

/-- **The degrees of a map and the finite Weyl group.** For a `G`-map `f : T → T'` there are
homotopy representations `Z` and `Z'` of the finite group `WK` and a `WK`-map `F : Z → Z'` such that
the degree of `F^L`, for `L ≤ WK`, agrees up to sign with the degree of `f` at the preimage of `L`
in `NK`. -/
theorem CellModel.exists_weylMap_associated (f : GMap G T T') :
    ∃ (Z Z' : Type) (_ : TopologicalSpace Z) (_ : TopologicalSpace Z')
      (_ : MulAction (NormalizerQuotient K) Z) (_ : MulAction (NormalizerQuotient K) Z')
      (_ : Geometric Z (weylDimFunction d K)) (_ : Geometric Z' (weylDimFunction d K))
      (oZ : RepOrientation Z (weylDimFunction d K)) (oZ' : RepOrientation Z' (weylDimFunction d K))
      (F : GMap (NormalizerQuotient K) Z Z'), ∀ L, Associated (degreeFunction oZ oZ' F L)
        (degreeFunction oT oT' f (weylPreimage K L)) := by
  have := discreteTopology_normalizerQuotient hK
  obtain ⟨Z, i1, i2, hZ, φ, ψ, h1, h2⟩ := M.weyl K hK hW
  obtain ⟨Z', i1', i2', hZ', φ', ψ', h1', h2'⟩ := M'.weyl K hK hW
  obtain ⟨oZ⟩ := exists_repOrientation' hZ
  obtain ⟨oZ'⟩ := exists_repOrientation' hZ'
  refine ⟨Z, Z', i1, i1', i2, i2', hZ, hZ', oZ, oZ', φ'.comp ((f.weyl K).comp ψ), fun L => ?_⟩
  have h3 := degreeFunction_mul_weylDegree oT oT' oZ oZ' f (φ'.comp ((f.weyl K).comp ψ)) φ φ'
    ((h1.comp_left (f.weyl K)).comp_left φ') L
  exact (associated_mul_unit_right _ _ (isUnit_weylDegree oT oZ φ ψ h1 h2 L)).trans
    ((Associated.of_eq h3).trans (associated_unit_mul_left _ _
      (isUnit_weylDegree oT' oZ' φ' ψ' h1' h2' L)))

/-- **Divisibility by a prime dividing `|WK|`** (compare T. tom Dieck, *Transformation Groups*,
II (10.19)). Let `f : T → T'` be a `G`-map between spaces with cell models and let the prime `p`
divide `|WK|`. There is a closed subgroup `L` larger than `K` such that `p` divides the degree of
`f` at `K` if and only if `p` divides the degree at `L`. -/
theorem CellModel.exists_dvd_degreeFunction_iff (f : GMap G T T') {p : ℕ}
    [Fact p.Prime] (hp : p ∣ Nat.card (NormalizerQuotient K)) :
    ∃ L : Subgroup G, IsClosed (L : Set G) ∧ K < L ∧
      ((p : ℤ) ∣ degreeFunction oT oT' f K ↔ (p : ℤ) ∣ degreeFunction oT oT' f L) := by
  obtain ⟨Z, Z', i1, i1', i2, i2', hZ, hZ', oZ, oZ', F, hF⟩ :=
    M.exists_weylMap_associated oT oT' M' hK hW f
  obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' p hp
  have := discreteTopology_normalizerQuotient hK
  have h1 : Subgroup.normalizer ((⊥ : Subgroup (NormalizerQuotient K)) :
    Set (NormalizerQuotient K)) = ⊤ := Subgroup.normalizer_eq_top _
  have h2 := dvd_degreeFunction_iff (p := p) hZ hZ' oZ oZ' F (K := ⊥) (L := .zpowers w) bot_le
    (h1 ▸ le_top) (by rw [Subgroup.relIndex_bot_left, Nat.card_zpowers, hw])
  rw [(hF _).dvd_iff_dvd_right, (hF _).dvd_iff_dvd_right, weylPreimage_trivial] at h2
  refine ⟨weylPreimage K (.zpowers w), isClosed_weylPreimage hK _,
    lt_of_le_of_ne (le_weylPreimage K _) fun h => ?_, h2⟩
  have h3 := weylPreimage_injective K ((weylPreimage_trivial K).trans h)
  rw [eq_comm, Subgroup.zpowers_eq_bot] at h3
  rw [h3, orderOf_one] at hw
  exact (Fact.out : p.Prime).one_lt.ne hw

end Models

end TopComb.HomotopyRep
