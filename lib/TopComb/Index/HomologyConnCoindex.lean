module

public import TopComb.Homology.HomologyConn
public import TopComb.Index.HomologicalCoindex
public import TopComb.Index.QuotientJoinFree
public import TopComb.SimplicialTopology.ConesAndSuspensions
import TopComb.Connectivity.SpaceJoin
import TopComb.Homology.SuspensionCone
import TopComb.Homotopy.FiniteGeneration.ProductPair

/-!
# The coindex and the homological connectivity over the field with two elements

`Z2.intCoind X : WithTop ℤ` is the coindex of a `ℤ/2`-space `X` as an extended integer, with the
value `-1` for the empty space (`Z2.natCast_le_intCoind_iff`, `Z2.intCoind_eq_neg_one_iff`). With
`homologyConn k X`, which is `-2` for the empty space, the module proves

* `Z2.homologyConn_add_one_le_intCoind`: `coind(X) ≥ conn_{𝔽₂}(X) + 1` for a simply connected
  `ℤ/2`-space `X` of finite CW type (Theorem C of arXiv:2612.10355);
* `Z2.homologyConn_suspension_add_one_le_intCoind`: `coind(ΣK) ≥ conn_{𝔽₂}(ΣK) + 1` for every
  `ℤ/2`-space `K` of finite CW type, not necessarily connected or nonempty (Corollary 6.2 of
  arXiv:2612.10355, which is stated for finite `ℤ/2`-complexes).

The suspension `ΣK` is the join `ℤˣ ∗ K` with the diagonal action. It is empty if `K` is empty.
`suspensionUnitsHomeomorph` identifies it with the unreduced suspension `K × [0, 1] / ∼`, on which
the involution is `[x, t] ↦ [-x, 1 - t]` (`suspensionUnitsHomeomorph_symm_neg_one_smul`).
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti Topology unitInterval
open TopComb.SimplicialTopology

universe u

namespace TopComb

/-! ### The coindex as an extended integer -/

namespace Z2

section IntCoind

variable (X : Type*) [TopologicalSpace X] [MulAction ℤˣ X]

/-- The coindex as an extended integer, with the value `-1` for the empty space. -/
def intCoind : WithTop ℤ :=
  match coind X with
  | ⊥ => ((-1 : ℤ) : WithTop ℤ)
  | (n : ℕ∞) => WithTop.map ((↑) : ℕ → ℤ) n

variable {X}

/-- `coind X ≥ n` if and only if there is an odd map `Sⁿ → X`. -/
theorem natCast_le_intCoind_iff [ContinuousConstSMul ℤˣ X] {n : ℕ} :
    ((n : ℤ) : WithTop ℤ) ≤ intCoind X ↔ CoindexGE X n := by
  rw [← le_coind_iff, intCoind]
  cases coind X with
  | bot =>
    refine ⟨fun h => ?_, fun h => (natCast_ne_bot n (le_bot_iff.mp h)).elim⟩
    have : (n : ℤ) ≤ -1 := WithTop.coe_le_coe.1 h
    omega
  | coe c =>
    cases c using WithTop.recTopCoe with
    | top => exact ⟨fun _ => le_top, fun _ => le_top⟩
    | coe c =>
      change ((n : ℤ) : WithTop ℤ) ≤ ((c : ℤ) : WithTop ℤ) ↔ _
      rw [WithTop.coe_le_coe, Nat.cast_le]
      exact (WithBot.coe_le_coe.trans Nat.cast_le).symm

theorem neg_one_le_intCoind : ((-1 : ℤ) : WithTop ℤ) ≤ intCoind X := by
  rw [intCoind]
  cases coind X with
  | bot => exact le_rfl
  | coe c =>
    cases c using WithTop.recTopCoe with
    | top => exact le_top
    | coe c => exact WithTop.coe_le_coe.2 (by omega)

/-- `coind X = -1` if and only if `X` is empty. -/
theorem intCoind_eq_neg_one_iff [ContinuousConstSMul ℤˣ X] :
    intCoind X = ((-1 : ℤ) : WithTop ℤ) ↔ IsEmpty X := by
  rw [← not_nonempty_iff, ← coindexGE_zero_iff, ← natCast_le_intCoind_iff]
  have h := neg_one_le_intCoind (X := X)
  revert h
  cases intCoind X with
  | top => exact fun _ => ⟨fun h => (WithTop.top_ne_coe h).elim, fun h => (h le_top).elim⟩
  | coe d =>
    rw [WithTop.coe_le_coe, WithTop.coe_le_coe, WithTop.coe_inj]
    push_cast
    omega

end IntCoind

/-- `coind(X) ≥ conn_k(X) + 1` says: for every `n` with `H̃_i(X; k) = 0` for `-1 ≤ i < n` there is
an odd map `Sⁿ → X`. -/
theorem homologyConn_add_one_le_intCoind_iff {k X : Type u} [Ring k] [TopologicalSpace X]
    [MulAction ℤˣ X] [ContinuousConstSMul ℤˣ X] :
    homologyConn k X + 1 ≤ intCoind X ↔
      ∀ n : ℕ, HomologyConnGE k X ((n : ℤ) - 1) → CoindexGE X n := by
  constructor
  · intro h n hn
    refine natCast_le_intCoind_iff.1 (le_trans ?_ h)
    have := add_le_add_left (le_homologyConn_iff.2 hn) (1 : WithTop ℤ)
    refine le_trans (le_of_eq ?_) this
    exact congrArg WithTop.some (by ring : (n : ℤ) = (n : ℤ) - 1 + 1)
  · intro h
    refine WithTop.forall_coe_le_iff_le.1 fun d hd => ?_
    rcases le_or_gt d (-1) with hd' | hd'
    · exact (WithTop.coe_le_coe.2 hd').trans neg_one_le_intCoind
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ d by omega)
      refine natCast_le_intCoind_iff.2 (h n (le_homologyConn_iff.1 ?_))
      revert hd
      cases homologyConn k X with
      | top => exact fun _ => le_top
      | coe c =>
        intro hd
        have : (n : ℤ) ≤ c + 1 := WithTop.coe_le_coe.1 hd
        exact WithTop.coe_le_coe.2 (by omega)

/-- **Theorem C of arXiv:2612.10355**, second part: `coind(X) ≥ conn_{𝔽₂}(X) + 1` for a simply
connected `ℤ/2`-space, not necessarily free, of the homotopy type of a finite CW complex. -/
theorem homologyConn_add_one_le_intCoind (X : Type) [TopologicalSpace X] [MulAction ℤˣ X]
    [ContinuousConstSMul ℤˣ X] [SimplyConnectedSpace X] [FiniteCWType X] :
    homologyConn (ZMod 2) X + 1 ≤ intCoind X :=
  homologyConn_add_one_le_intCoind_iff.2 fun n h => coindexGE_of_finiteCWType (n := n)
    fun i hi hn => homologyConnGE_iff_of_pathConnectedSpace.1 h i hi (by omega)

end Z2

/-! ### The suspension with the exchange of the poles -/

section Suspension

variable (K : Type*) [TopologicalSpace K]

/-- The two points of `ℤˣ` as the two points of `Fin 2`, with `1 ↦ 0`. -/
def unitsEquivFinTwo : ℤˣ ≃ₜ Fin 2 where
  toFun u := if u = 1 then 0 else 1
  invFun i := if i = 0 then 1 else -1
  left_inv u := by rcases Int.units_eq_one_or u with rfl | rfl <;> decide
  right_inv i := by fin_cases i <;> decide
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- The join of the two-point space `ℤˣ` with `K` is the unreduced suspension of `K`. The class
`[u, x, t]` goes to the point over `x` of height `(1 - t) / 2` for `u = 1` and `(1 + t) / 2` for
`u = -1`. -/
def suspensionUnitsHomeomorph : QuotientJoin ℤˣ K ≃ₜ UnreducedSuspension K :=
  QuotientJoin.swap.trans ((QuotientJoin.congr (Homeomorph.refl K) unitsEquivFinTwo).trans
    (suspensionHomeomorph K).symm)

theorem suspensionUnitsHomeomorph_mk (u : ℤˣ) (x : K) (t : I) :
    suspensionUnitsHomeomorph K (QuotientJoin.mk (u, x, t)) =
      UnreducedSuspension.mk K (x, suspensionHeight (unitsEquivFinTwo u, σ t)) := rfl

theorem suspensionHeight_neg (u : ℤˣ) (t : I) :
    suspensionHeight (unitsEquivFinTwo (-u), t) = σ (suspensionHeight (unitsEquivFinTwo u, t)) := by
  refine Subtype.ext ?_
  rw [coe_symm_eq]
  rcases Int.units_eq_one_or u with rfl | rfl
  · change (suspensionHeight (1, t) : ℝ) = 1 - suspensionHeight (0, t)
    rw [coe_suspensionHeight_zero, coe_suspensionHeight_one]
  · change (suspensionHeight (0, t) : ℝ) = 1 - suspensionHeight (1, t)
    rw [coe_suspensionHeight_zero, coe_suspensionHeight_one]
    ring

variable {K}

/-- The diagonal involution on the join `ℤˣ ∗ K` is the involution `[x, t] ↦ [-x, 1 - t]` of the
unreduced suspension. It exchanges the two suspension points. -/
theorem suspensionUnitsHomeomorph_symm_neg_one_smul [MulAction ℤˣ K] (x : K) (t : I) :
    (suspensionUnitsHomeomorph K).symm (UnreducedSuspension.mk K ((-1 : ℤˣ) • x, σ t)) =
      (-1 : ℤˣ) • (suspensionUnitsHomeomorph K).symm (UnreducedSuspension.mk K (x, t)) := by
  obtain ⟨⟨i, s⟩, rfl⟩ := suspensionHeight_surjective t
  obtain ⟨u, rfl⟩ := unitsEquivFinTwo.surjective i
  obtain ⟨s, rfl⟩ := symm_bijective.surjective s
  rw [← suspensionHeight_neg, ← suspensionUnitsHomeomorph_mk, ← suspensionUnitsHomeomorph_mk,
    Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply, QuotientJoin.smul_mk]
  exact congrArg (fun v => QuotientJoin.mk (v, _)) (neg_one_mul u).symm

end Suspension

section SuspensionHomology

variable {K : Type} [TopologicalSpace K]

/-- `H̃_{i+1}(ΣK; R) ≅ H̃_i(K; R)`. -/
theorem nonempty_reducedHomologySuspensionUnitsIso {k : Type} [Ring k] (i : ℕ) :
    Nonempty ((reducedSingularHomologyFunctor (ModuleCat.of k k) (i + 1)).obj
      (TopCat.of (QuotientJoin ℤˣ K)) ≅
        (reducedSingularHomologyFunctor (ModuleCat.of k k) i).obj (TopCat.of K)) := by
  obtain ⟨e⟩ := nonempty_reducedHomologySuspensionIso (ModuleCat.of k k) K i
  exact ⟨(suspensionUnitsHomeomorph K).toHomotopyEquiv.reducedSingularHomologyIso _ (i + 1) ≪≫ e⟩

/-- The integral homology groups of the suspension of a nonempty space of finite CW type are
finitely generated. -/
theorem finite_integral_homology_suspension [Nonempty K] [FiniteCWType K] (i : ℕ) :
    Module.Finite ℤ (((singularChains ℤ).obj (TopCat.of (QuotientJoin ℤˣ K))).homology i) := by
  rcases i with _ | i
  · have : PathConnectedSpace (QuotientJoin ℤˣ K) := QuotientJoin.pathConnectedSpace
    exact finite_homology_zero_of_pathConnectedSpace ℤ _
  · obtain ⟨e⟩ := nonempty_reducedHomologySuspensionUnitsIso (k := ℤ) (K := K) i
    let f := ((reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) i).app
      (TopCat.of (QuotientJoin ℤˣ K))).inv ≫ e.hom ≫
        (reducedSingularHomologyι (ModuleCat.of ℤ ℤ) i).app (TopCat.of K)
    have hK := finite_integral_homology_of_finiteCWType K i
    rw [← singularHomologyFunctor_obj_obj] at hK ⊢
    exact Module.Finite.of_injective f.hom ((ModuleCat.mono_iff_injective f).1 inferInstance)

end SuspensionHomology

/-- **Corollary 6.2 of arXiv:2612.10355, first part.** For every `ℤ/2`-space `K` of the homotopy
type of a finite CW complex, for instance a finite `ℤ/2`-complex, the suspension `ΣK` with the
involution that exchanges the suspension points satisfies `coind(ΣK) ≥ conn_{𝔽₂}(ΣK) + 1`. The space
`K` may be empty or disconnected and the involution may have fixed points. -/
theorem Z2.homologyConn_suspension_add_one_le_intCoind (K : Type) [TopologicalSpace K]
    [MulAction ℤˣ K] [ContinuousConstSMul ℤˣ K] [FiniteCWType K] :
    homologyConn (ZMod 2) (QuotientJoin ℤˣ K) + 1 ≤ Z2.intCoind (QuotientJoin ℤˣ K) := by
  refine Z2.homologyConn_add_one_le_intCoind_iff.2 fun n h => ?_
  have hK : Nonempty K := by
    obtain ⟨z⟩ := h.1 (by omega)
    obtain ⟨p, -⟩ := QuotientJoin.exists_mk z
    exact ⟨p.2.1⟩
  rcases le_or_gt n 1 with hn | hn
  · have h₀ : Z2.CoindexGE ℤˣ 0 := Z2.coindexGE_zero
    have h₁ : Z2.CoindexGE K 0 := Z2.coindexGE_zero
    exact (Z2.coindexGE_quotientJoin h₀ h₁).mono hn
  · have : PathConnectedSpace K := by
      obtain ⟨e⟩ := nonempty_reducedHomologySuspensionUnitsIso (k := ZMod 2) (K := K) 0
      refine (homologyConnGE_zero_iff (k := ZMod 2)).1 ⟨fun _ => hK, fun i hi => ?_⟩
      obtain rfl : i = 0 := by omega
      exact e.isZero_iff.1 (h.2 1 (by omega))
    have : SimplyConnectedSpace (QuotientJoin ℤˣ K) := QuotientJoin.simplyConnectedSpace_of_right
    exact Z2.coindexGE_of_modTwo_homology (fun i _ => finite_integral_homology_suspension i)
      fun i hi hin => homologyConnGE_iff_of_pathConnectedSpace.1 h i hi (by omega)

end TopComb
