module

public import TopComb.LoopHomology.LoopChains
public import TopComb.LoopHomology.CupSquares
public import TopComb.Hedetniemi.Interfaces
public import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence

/-!
# Squaring in double loop spaces from chains of Moore loops

Let `B` be a topological monoid.  The Moore paths of `B` from `1` form a monoid under the
pointwise product, and the paths that end at `1` form a submonoid, which is homeomorphic to the
space of Moore loops of `B` at `1`.  This module shows: if there is a weak homotopy equivalence
from this loop space to `Ω² S^{k+1}`, `k ≥ 2`, and if the cycles of positive degree of the
submonoid are generated modulo boundaries by the products `zₛ b` with cycles `zₛ` of degree
`k 2ˢ - 1`, then the squaring map of `Ω² S^{k+1}` is zero in mod-two cohomology of positive degree.

## Main results

* `TopComb.LoopHomology.mem_chainsIn_iff_exists_subtype`: the chains supported in a subset are the
  push-forwards of the chains of the subspace.
* `TopComb.LoopHomology.cup_self_eq_zero_of_generated_submonoid`: the vanishing of the cup squares
  for a submonoid, with the hypothesis on the chains of the ambient monoid.
* `TopComb.LoopHomology.loopSubmonoid`, `TopComb.LoopHomology.loopSubmonoidHomeomorph`: the paths
  from `1` that end at `1`, and the homeomorphism with the space of Moore loops.
* `TopComb.LoopHomology.squaringVanishes_of_generated`: the criterion for `Ω² S^{k+1}`.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.C, for the Pontryagin product and its relation to the
  cup product.
-/

@[expose] public section

noncomputable section

open TauCeti

namespace TopComb.LoopHomology

/-! ### Chains of subspaces and submonoids -/

section Subspace

variable {R : Type*} [CommRing R] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The push-forward along an injective map is injective on chains. -/
theorem cubicalChainSumMap_injective {f : C(X, Y)} (hf : Function.Injective f) :
    Function.Injective (cubicalChainSumMap R f) := fun a b h ↦ DFinsupp.ext fun n ↦
  NormalizedCubicalChain.map_injective R f hf n <| by
    rw [← cubicalChainSumMap_apply, ← cubicalChainSumMap_apply, h]

/-- The chains supported in a subset are the push-forwards of the chains of the subspace. -/
theorem mem_chainsIn_iff_exists_subtype {S : Set Y} {m : ℤ}
    {x : normalizedCubicalChainAlgebra Y R} : x ∈ chainsIn R S m ↔
      ∃ y ∈ chainsIn R (Set.univ : Set S) m,
        cubicalChainSumMap R (ContinuousMap.subtypeVal S) y = x := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · rcases lt_or_ge m 0 with hm | hm
    · rw [chainsIn_of_neg _ hm, Submodule.mem_bot] at hx
      exact ⟨0, zero_mem _, by rw [map_zero, hx]⟩
    lift m to ℕ using hm
    obtain ⟨c, rfl⟩ := mem_chainsIn_natCast_iff.1 hx
    exact ⟨_, lof_mem_chainsIn_univ c, cubicalChainSumMap_lof _ c⟩
  · rintro ⟨y, hy, rfl⟩
    exact sumMap_mem_chainsIn (fun x _ ↦ x.2) hy

/-- The push-forward along the inclusion of a submonoid is multiplicative. -/
theorem cubicalChainSumMap_subtypeVal_mul {M : Type*} [TopologicalSpace M] [Monoid M]
    [ContinuousMul M] (S : Submonoid M) (a b : normalizedCubicalChainAlgebra S R) :
    cubicalChainSumMap R (ContinuousMap.subtypeVal (S : Set M)) (a * b) =
      cubicalChainSumMap R (ContinuousMap.subtypeVal (S : Set M)) a *
        cubicalChainSumMap R (ContinuousMap.subtypeVal (S : Set M)) b := by
  rw [← cubicalChainSumPairing_mulMap]
  exact cubicalChainSumMap_cubicalChainSumPairing_of_mul
    (fun x y ↦ congrArg Subtype.val (mulMap_apply S (x, y))) a b

end Subspace

/-- **Vanishing of the cup squares of a submonoid.**  Let `S` be a path connected submonoid of `M`,
and let `zₛ` be cycles of degree `k 2ˢ - 1` supported in `S` such that every cycle of positive
degree supported in `S` is the sum of a combination of products `zₛ b`, `b` a cycle supported in
`S`, and the boundary of a chain supported in `S`.  Then the square of every cohomology class of `S`
of positive degree is zero. -/
theorem cup_self_eq_zero_of_generated_submonoid {M : Type} [TopologicalSpace M] [Monoid M]
    [ContinuousMul M] (S : Submonoid M) [PathConnectedSpace S] (k : ℕ) (hk : 2 ≤ k)
    (z : ℕ → normalizedCubicalChainAlgebra M (ZMod 2))
    (hz : ∀ s, z s ∈ chainsIn (ZMod 2) (S : Set M) (k * (2 ^ s : ℕ) - 1))
    (hdz : ∀ s, cubicalChainDifferential M (ZMod 2) (z s) = 0)
    (hgen : ∀ n : ℕ, n ≠ 0 → ∀ x ∈ chainsIn (ZMod 2) (S : Set M) n,
      cubicalChainDifferential M (ZMod 2) x = 0 →
      ∃ a ∈ Submodule.span (ZMod 2) {y | ∃ s b,
          b ∈ chainsIn (ZMod 2) (S : Set M) (n + 1 - k * (2 ^ s : ℕ)) ∧
          cubicalChainDifferential M (ZMod 2) b = 0 ∧ y = z s * b},
        ∃ w ∈ chainsIn (ZMod 2) (S : Set M) (n + 1),
          x = a + cubicalChainDifferential M (ZMod 2) w)
    (p n : ℕ) (hp : 0 < p) (h : p + p = n) (a : Height.H S p) : Height.cup h a a = 0 := by
  let ι : normalizedCubicalChainAlgebra S (ZMod 2) →ₗ[ZMod 2]
    normalizedCubicalChainAlgebra M (ZMod 2) :=
      cubicalChainSumMap (ZMod 2) (ContinuousMap.subtypeVal (S : Set M))
  have hι : Function.Injective ι := cubicalChainSumMap_injective Subtype.val_injective
  have hdι (x) : cubicalChainDifferential M (ZMod 2) (ι x) =
      ι (cubicalChainDifferential S (ZMod 2) x) := cubicalChainDifferential_cubicalChainSumMap _ x
  have hd {x} (hx : cubicalChainDifferential M (ZMod 2) (ι x) = 0) :
      cubicalChainDifferential S (ZMod 2) x = 0 :=
    hι (((hdι x).symm.trans hx).trans (map_zero ι).symm)
  have hex {m : ℤ} {x} (hx : x ∈ chainsIn (ZMod 2) (S : Set M) m) :
      ∃ y : normalizedCubicalChainAlgebra S (ZMod 2),
        y ∈ chainsIn (ZMod 2) (Set.univ : Set S) m ∧ ι y = x :=
    mem_chainsIn_iff_exists_subtype.1 hx
  choose z' hz' hzι using fun s ↦ hex (hz s)
  refine cup_self_eq_zero_of_generated (G := S) k hk z' hz'
    (fun s ↦ hd ((congrArg _ (hzι s)).trans (hdz s))) (fun n hn x hx hdx ↦ ?_) p n hp h a
  obtain ⟨a, ha, w, hw, hxa⟩ := hgen n hn (ι x) (mem_chainsIn_iff_exists_subtype.2 ⟨x, hx, rfl⟩)
    (by rw [hdι, hdx, map_zero])
  obtain ⟨w, hw', rfl⟩ := hex hw
  have ha' : a ∈ (Submodule.span (ZMod 2) {y | ∃ s b,
      b ∈ chainsIn (ZMod 2) (Set.univ : Set S) (n + 1 - k * (2 ^ s : ℕ)) ∧
      cubicalChainDifferential S (ZMod 2) b = 0 ∧ y = z' s * b}).map ι := by
    rw [Submodule.map_span]
    refine Submodule.span_mono ?_ ha
    rintro _ ⟨s, b, hb, hdb, rfl⟩
    obtain ⟨b, hb', rfl⟩ := hex hb
    exact ⟨z' s * b, ⟨s, b, hb', hd hdb, rfl⟩,
      (cubicalChainSumMap_subtypeVal_mul S _ _).trans (congrArg (· * _) (hzι s))⟩
  obtain ⟨c, hc, rfl⟩ := ha'
  exact ⟨c, hc, w, hw', hι (hxa.trans ((congrArg _ (hdι w)).trans (map_add ι _ _).symm))⟩

/-! ### The loops -/

section Loops

variable (B : Type) [TopologicalSpace B] [Monoid B] [ContinuousMul B]

/-- The Moore paths from `1` that end at `1`, as a submonoid for the pointwise product. -/
def loopSubmonoid : Submonoid (MoorePathFrom B 1) where
  carrier := pathsOver B {1}
  mul_mem' {γ δ} hγ hδ := by
    change MoorePathFrom.endpoint B 1 (γ * δ) = 1
    rw [endpoint_mul, show MoorePathFrom.endpoint B 1 γ = 1 from hγ,
      show MoorePathFrom.endpoint B 1 δ = 1 from hδ, one_mul]
  one_mem' := endpoint_one

/-- The paths from `1` that end at `1` are the Moore loops at `1`. -/
def loopSubmonoidHomeomorph : loopSubmonoid B ≃ₜ MooreLoopSpace B 1 where
  toFun := loopOf B
  invFun ω := ⟨loopInclusion B ω, loopInclusion_mem ω⟩
  left_inv γ := Subtype.ext (loopInclusion_loopOf γ)
  right_inv ω := MooreLoopSpace.isEmbedding_toMoorePath.injective (toMoorePath_loopInclusion ω)
  continuous_toFun := (loopOf B).continuous
  continuous_invFun := (loopInclusion B).continuous.subtype_mk _

end Loops

/-- A class whose image under a weak homotopy equivalence is zero is zero. -/
theorem eq_zero_of_pull_eq_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}
    (hf : f.IsWeakHomotopyEquivalence) {n : ℕ} {a : Height.H Y n}
    (h : Postnikov.pull f Height.R n a = 0) : a = 0 := by
  have h1 := hf.isIso_singularHomologyMap Height.R n
  refine (Height.dualEquiv Y n).map_eq_zero_iff.1 (LinearMap.ext fun v ↦ ?_)
  obtain ⟨u, rfl⟩ : ∃ u, Height.pushHomology f n u = v :=
    (CategoryTheory.ConcreteCategory.bijective_of_isIso _).2 v
  rw [← Height.dualEquiv_pull, h, map_zero]
  rfl

/-- **The squaring map of `Ω² S^{k+1}`** is zero in mod-two cohomology of positive degree, if there
is a weak homotopy equivalence to `Ω² S^{k+1}` from the space of Moore loops of a topological monoid
`B` and the cycles of paths from `1` to `1` are generated, in positive degrees and modulo
boundaries, by the products `zₛ b` with cycles `zₛ` of degree `k 2ˢ - 1`. -/
theorem squaringVanishes_of_generated (k : ℕ) (hk : 2 ≤ k) {B : Type} [TopologicalSpace B]
    [Monoid B] [ContinuousMul B] (f : C(MooreLoopSpace B 1, Hedetniemi.Height.DoubleLoop k))
    (hf : f.IsWeakHomotopyEquivalence)
    (z : ℕ → normalizedCubicalChainAlgebra (MoorePathFrom B 1) (ZMod 2))
    (hz : ∀ s, z s ∈ chainsIn (ZMod 2) (pathsOver B {1}) (k * (2 ^ s : ℕ) - 1))
    (hdz : ∀ s, cubicalChainDifferential (MoorePathFrom B 1) (ZMod 2) (z s) = 0)
    (hgen : ∀ n : ℕ, n ≠ 0 → ∀ x ∈ chainsIn (ZMod 2) (pathsOver B {1}) n,
      cubicalChainDifferential (MoorePathFrom B 1) (ZMod 2) x = 0 →
      ∃ a ∈ Submodule.span (ZMod 2) {y | ∃ s b,
          b ∈ chainsIn (ZMod 2) (pathsOver B {1}) (n + 1 - k * (2 ^ s : ℕ)) ∧
          cubicalChainDifferential (MoorePathFrom B 1) (ZMod 2) b = 0 ∧ y = z s * b},
        ∃ w ∈ chainsIn (ZMod 2) (pathsOver B {1}) (n + 1),
          x = a + cubicalChainDifferential (MoorePathFrom B 1) (ZMod 2) w) :
    Hedetniemi.SquaringVanishes k := by
  let e := loopSubmonoidHomeomorph B
  have : PathConnectedSpace (Hedetniemi.Height.DoubleLoop k) :=
    Hedetniemi.Height.doubleLoop_pathConnected k hk
  have : PathConnectedSpace (MooreLoopSpace B 1) := hf.pathConnectedSpace_iff.2 inferInstance
  have : PathConnectedSpace (loopSubmonoid B) := e.symm.surjective.pathConnectedSpace
    e.symm.continuous
  intro i hi a
  refine Hedetniemi.Height.doubleLoopSquare_pull_zero_of_cup_squares k i hi (fun p hp _ a h ↦ ?_) a
  refine eq_zero_of_pull_eq_zero hf ?_
  have he : Postnikov.pull (e : C(loopSubmonoid B, MooreLoopSpace B 1)) Height.R i
      (Postnikov.pull f Height.R i (Height.cup h a a)) = 0 := by
    rw [Height.pull_cup, Height.pull_cup]
    exact cup_self_eq_zero_of_generated_submonoid (loopSubmonoid B) k hk z hz hdz hgen p i hp h _
  have h1 := congrArg (Postnikov.pull (e.symm : C(MooreLoopSpace B 1, loopSubmonoid B)) Height.R i)
    he
  rwa [map_zero, ← Postnikov.pull_comp, Homeomorph.toContinuousMap_comp_symm,
    Postnikov.pull_id] at h1

end TopComb.LoopHomology
