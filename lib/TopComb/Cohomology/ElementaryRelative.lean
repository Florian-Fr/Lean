module

public import TopComb.Cohomology.PairComparison
public import TopComb.Cohomology.ElementaryFixed

/-!
# Relative Borel localization on invariant subspaces

Restrict the entries of a pair `(X,A)` to invariant subspaces `D ⊆ X` and
`B ⊆ A` with `B ⊆ D`. In the fixed-point case these are `X^H` and `A^H`.
The Borel map of pairs is over `BG`, so the two absolute localizations
imply the relative assertion in tom Dieck III.(4.36).
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology Topology

namespace TopComb

namespace PairLocalization

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  {k : Type} [CommRing k] {S : Set (BorelClass G k)} {M : ModuleCat.{0} k}

theorem local_borel {Y : Type} [TopologicalSpace Y] [MulAction G Y]
    {f : EquivariantMap G Y X} (hf : IsBorelLocalIso M S f) :
    Local M S (TopCat.ofHom (borelBaseProj G X)) (TopCat.ofHom (borelMap f)) := by
  unfold Local
  rw [← TopCat.ofHom_comp, borelBaseProj_comp_borelMap]
  exact hf

variable (A D : SubMulAction G X) (B : SubMulAction G A)
  (h : ∀ x : A, x ∈ B → x.val ∈ D)

/-- Inclusion from the smaller subspace to the smaller ambient space. -/
def nested : EquivariantMap G B D where
  toFun x := ⟨x.val, h x.val x.property⟩
  continuous_toFun := by fun_prop
  map_smul' _ _ := rfl

theorem square :
    (borelMap (Volovikov.subMulActionIncl D)).comp (borelMap (nested A D B h)) =
      (borelMap (Volovikov.subMulActionIncl A)).comp
        (borelMap (Volovikov.subMulActionIncl B)) := by
  rw [← borelMap_comp, ← borelMap_comp]
  rfl

variable [ContinuousConstSMul G X]

/-- Borel construction of the smaller pair with its given subtype coordinates. -/
def subpair : TopPair.{0} :=
  TopPair.of (A := TopCat.of (borelSpace G B)) (X := TopCat.of (borelSpace G D))
    (TopCat.ofHom (borelMap (nested A D B h))) (by
      apply (IsEmbedding.of_comp_iff (isEmbedding_borelMap_subMulActionIncl D)).mp
      change IsEmbedding ((borelMap (Volovikov.subMulActionIncl D)).comp
        (borelMap (nested A D B h)))
      rw [square]
      exact (isEmbedding_borelMap_subMulActionIncl A).comp (isEmbedding_borelMap_subMulActionIncl B))

/-- The inclusion of the smaller pair into `(X,A)`, after the Borel construction. -/
def incl : subpair A D B h ⟶ borelPair A :=
  TopPair.ofHom (TopCat.ofHom (borelMap (Volovikov.subMulActionIncl D)))
    (TopCat.ofHom (borelMap (Volovikov.subMulActionIncl B))) (by
      exact congrArg TopCat.ofHom (square A D B h).symm)

/-- Localization of a pair from localization of both entries. -/
theorem of_absolute (hS : IsMultiplicative S)
    (hX : IsBorelLocalIso M S (Volovikov.subMulActionIncl D))
    (hA : IsBorelLocalIso M S (Volovikov.subMulActionIncl B)) :
    Relative M S (TopCat.ofHom (borelBaseProj G X)) (incl A D B h) := by
  apply comparison hS
  · exact local_borel hX
  · change Local M S (TopCat.ofHom (borelMap (Volovikov.subMulActionIncl A)) ≫
      TopCat.ofHom (borelBaseProj G X)) (TopCat.ofHom (borelMap (Volovikov.subMulActionIncl B)))
    rw [← TopCat.ofHom_comp, borelBaseProj_comp_borelMap]
    exact local_borel hA

end PairLocalization

namespace ElementaryLocalization

variable {G X : Type} [CommGroup G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] (H : Subgroup G) (A : SubMulAction G X)

/-- The inclusion of `(X^H, A^H)` into `(X,A)` on Borel spaces. -/
abbrev fixedIncl :=
  PairLocalization.incl A (fixed H X) (fixed H A)
    (fun _ hx g => congrArg Subtype.val (hx g))

/-- Relative localization for a finite elementary abelian group acting on a
finitistic paracompact Hausdorff pair, with both fixed sets taut. -/
theorem relative [Finite G] [T2Space X] [ParacompactSpace X]
    {p : ℕ} [Fact p.Prime] (hexp : ∀ g : G, g ^ p = 1) (hX : Cech.Finitistic X)
    (M : ModuleCat.{0} (ZMod p)) (hA : IsClosed (A : Set X))
    (hx : IsBorelTaut M (fixed H X)) (ha : IsBorelTaut M (fixed H A)) :
    PairLocalization.Relative M (denominators p H)
      (TopCat.ofHom (borelBaseProj G X)) (fixedIncl H A) := by
  have : ParacompactSpace A := hA.isClosedEmbedding_subtypeVal.paracompactSpace
  exact PairLocalization.of_absolute _ _ _ _ (multiplicative p H)
    (localization hexp hX M H hx) (localization hexp (hX.subtype_of_isClosed hA) M H ha)

end ElementaryLocalization

end TopComb
