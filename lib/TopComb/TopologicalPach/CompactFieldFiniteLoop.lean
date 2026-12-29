module

public import TopComb.TopologicalPach.CompactField
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-! # Orientability at a prime divisor of a finite fundamental group

If the fundamental group has order N > 1, choose its smallest prime divisor p.
The local homology monodromy in top degree over F_p is a one-dimensional
representation, hence is given by scalars in F_p. Their orders divide both N
and p-1. Since those integers are coprime, all monodromy is trivial.
This constructs a nonzero top fundamental class over F_p on a compact
connected manifold, without assuming integral orientability.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits Module TauCeti Set AlgebraicTopology

namespace TopComb.TopologicalPach

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {M E : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]

variable (R : Type) [Field R]
local notation "K" => ModuleCat.of R R

/-- The scalar of the local homology transport in degree the manifold dimension. -/
def localTopCharacter {d : ℕ} (hd : finrank ℝ E = d) (x : M) :
    FundamentalGroup M x →* R := by
  let e := localHomologySingletonLinearEquiv K hd (LinearEquiv.refl R R) x
  let v := e.symm 1
  refine {
    toFun := fun g => e (localHomologyTransport K M E d g.toArrow v)
    map_one' := ?_
    map_mul' := ?_ }
  · change e (localHomologyTransport K M E d (𝟙 _) v) = 1
    rw [localHomologyTransport_id]
    exact e.apply_symm_apply 1
  · intro g h
    change e (localHomologyTransport K M E d (h.toArrow ≫ g.toArrow) v) =
      e (localHomologyTransport K M E d g.toArrow v) *
      e (localHomologyTransport K M E d h.toArrow v)
    rw [localHomologyTransport_comp,ConcreteCategory.comp_apply]
    have hh : localHomologyTransport K M E d h.toArrow v =
        (e (localHomologyTransport K M E d h.toArrow v)) • v :=
      e.injective (by simp [v])
    conv_lhs => rw [hh]
    change e ((localHomologyTransport K M E d g.toArrow).hom
      (e (localHomologyTransport K M E d h.toArrow v) • v)) = _
    rw [map_smul,map_smul,smul_eq_mul,mul_comm]

/-- In the local rank-one module transport acts by multiplication by its scalar. -/
theorem localTopCharacter_smul {d : ℕ} (hd : finrank ℝ E = d) (x : M)
    (g : FundamentalGroup M x) (z : (localHomology K ({x} : Set M) d : ModuleCat.{0} R)) :
    localHomologyTransport K M E d g.toArrow z = localTopCharacter R hd x g • z := by
  let e := localHomologySingletonLinearEquiv K hd (LinearEquiv.refl R R) x
  let v := e.symm 1
  have hz : z = e z • v := e.injective (by simp [v])
  conv_lhs => rw [hz]
  change (localHomologyTransport K M E d g.toArrow).hom (e z • v) = _
  apply e.injective
  rw [map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  change e z * e (localHomologyTransport K M E d g.toArrow v) =
    e (localHomologyTransport K M E d g.toArrow v) * e z
  exact mul_comm _ _

/-- If the cardinal of the fundamental group is nonzero and coprime to p-1,
the local top-dimensional F_p orientation system has trivial loop transport. -/
theorem field_local_transport_eq_of_card_coprime (p : ℕ) [Fact p.Prime] {d : ℕ}
    (hd : finrank ℝ E = d) (x : M)
    (hN : Nat.card (FundamentalGroup M x) ≠ 0)
    (hc : Nat.Coprime (Nat.card (FundamentalGroup M x)) (p-1))
    (g : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x)
    (z : (localHomology (ModuleCat.of (ZMod p) (ZMod p)) ({x} : Set M) d :
      ModuleCat.{0} (ZMod p))) :
    localHomologyTransport (ModuleCat.of (ZMod p) (ZMod p)) M E d g z = z := by
  let h := FundamentalGroup.fromArrow g
  let χ := localTopCharacter (ZMod p) hd x
  have hpow : (χ h) ^ Nat.card (FundamentalGroup M x) = 1 := by
    rw [← map_pow,pow_card_eq_one',map_one]
  have hn : χ h ≠ 0 := by
    intro he
    rw [he,zero_pow hN] at hpow
    exact zero_ne_one hpow
  have hχ : χ h = 1 :=
    (pow_eq_one_iff_of_coprime hc).1 ⟨hpow,ZMod.pow_card_sub_one_eq_one hn⟩
  change localHomologyTransport (ModuleCat.of (ZMod p) (ZMod p)) M E d h.toArrow z = z
  rw [localTopCharacter_smul (ZMod p) hd x h z,show localTopCharacter (ZMod p) hd x h = 1 from hχ,
    one_smul]

/-- The smallest prime divisor of a nontrivial finite fundamental group gives a
field over which every local top class is invariant under transport. -/
theorem field_local_transport_eq_of_minFac (p : ℕ) [Fact p.Prime] {d : ℕ}
    (hd : finrank ℝ E = d) (x : M)
    (hN : 1 < Nat.card (FundamentalGroup M x))
    (hp : p = (Nat.card (FundamentalGroup M x)).minFac)
    (g : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x)
    (z : (localHomology (ModuleCat.of (ZMod p) (ZMod p)) ({x} : Set M) d :
      ModuleCat.{0} (ZMod p))) :
    localHomologyTransport (ModuleCat.of (ZMod p) (ZMod p)) M E d g z = z :=
  field_local_transport_eq_of_card_coprime p hd x (by omega)
    (Nat.coprime_of_lt_minFac (by have := (Fact.out : p.Prime).two_le; omega)
      (by have := (Fact.out : p.Prime).two_le; omega)) g z

/-- A compact manifold with finite nontrivial fundamental group has nonzero top
homology over the field whose characteristic is its smallest prime divisor. -/
theorem exists_nonzero_field_top_of_finite_fundamentalGroup_card [CompactSpace M]
    (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : finrank ℝ E = d) (x : M)
    (hN : 1 < Nat.card (FundamentalGroup M x))
    (hp : p = (Nat.card (FundamentalGroup M x)).minFac) :
    ∃ μ : ((TopCat.toSSet.obj (TopCat.of M)).homology
      (ModuleCat.of (ZMod p) (ZMod p)) d : ModuleCat.{0} (ZMod p)), μ ≠ 0 := by
  let e := localHomologySingletonLinearEquiv (ModuleCat.of (ZMod p) (ZMod p))
    hd (LinearEquiv.refl _ _) x
  exact exists_nonzero_field_top_of_loop_fixed (ZMod p) hd x (e.symm 1)
    (e.symm.map_ne_zero_iff.2 one_ne_zero)
    (fun g => field_local_transport_eq_of_minFac p hd x hN hp g (e.symm 1))

end TopComb.TopologicalPach
