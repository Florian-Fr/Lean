module

public import TopComb.Spaces.Basic
public import PaperLib.Topology.BorsukUlam.SimplicialDold
public import PaperLib.AlgebraicTopology.SimplicialComplex.IndexedJoinConnectivity
public import Mathlib.Algebra.Group.Action.Sigma

@[expose] public section

/-!
# The domain of the Dold argument (Blueprint App. C.1)

The domain is the realization of the indexed join `[r]^{*(n+1)}` (TauCeti's `indexedJoin`) with
vertices `⟨v, i⟩`, `v ∈ 𝒱_n = Fin (n + 1)`, `i ∈ [r] = Fin r`. A group `G` acting on the labels
`Fin r` acts on the vertices by `g • ⟨v, i⟩ = ⟨v, g • i⟩` (`Sigma.mulAction`), and on the
realization by PaperLib's `realizationMulAction`, whose coordinates are
`(g • x)_w = x_{g⁻¹ • w}` (`realizationMulAction_smul_val`, `Finsupp.mapDomain`).

* `joinCx r n`: the indexed join; the action of `G` is simplicial;
* `isConnBelow_joinCx`: `IsConnBelow n |joinCx r n|` (PaperLib's join connectivity (JC));
* `joinToJ`: the linear map `ι : |joinCx r n| → J_n`, `ι(x)_{i,v} = x_{(v,i)}`;
  it is continuous, lands in `J_n`, and is equivariant (`joinToJ_eq_tupAct`).
-/

noncomputable section

open Finset

namespace TopComb

variable {r n : ℕ}

/-- The indexed join `[r]^{*(n+1)}` over the vertex set `𝒱_n = Fin (n + 1)` (Blueprint C.1). -/
abbrev joinCx (r n : ℕ) : AbstractSimplicialComplex (Σ _ : Fin (n + 1), Fin r) :=
  TauCeti.indexedJoin fun _ : Fin (n + 1) => Fin r

/-- A group acting on the labels `Fin r` acts simplicially on the join (Blueprint C.1). -/
instance joinCx_isSimplicialAction {G : Type*} [Group G] [MulAction G (Fin r)] :
    (joinCx r n).IsSimplicialAction G := by
  refine ⟨fun g σ hσ ↦ ?_⟩
  rw [TauCeti.mem_indexedJoin_iff] at hσ ⊢
  refine ⟨hσ.1.map, fun v hv w hw hvw ↦ ?_⟩
  obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
  obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hw)
  exact congrArg (g • ·) (hσ.2 hv' hw' hvw)

/-- **(JC)** for the domain: `|[r]^{*(n+1)}|` is `n`-connected, `IsConnBelow n`
(Blueprint C.1). -/
theorem isConnBelow_joinCx (hr : 1 ≤ r) :
    TopologicalSpace.IsConnBelow n (joinCx r n).Realization := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  exact TopologicalSpace.isConnBelow_indexedJoin_realization_succ _

/-- The map `ι : |[r]^{*(n+1)}| → J_n`, `ι(x)_{i,v} = x_{(v,i)}` (Blueprint C.1). -/
def joinToJ (x : (joinCx r n).Realization) : Fin r → Fin (n + 1) → ℝ :=
  fun i v => x.1 ⟨v, i⟩

theorem joinToJ_apply (x : (joinCx r n).Realization) (i : Fin r) (v : Fin (n + 1)) :
    joinToJ x i v = x.1 ⟨v, i⟩ := rfl

/-- `ι` is continuous for the weak topology (Blueprint C.1). -/
theorem continuous_joinToJ : Continuous (joinToJ (r := r) (n := n)) := by
  refine continuous_pi fun i => continuous_pi fun v => ?_
  exact (continuous_apply (⟨v, i⟩ : Σ _ : Fin (n + 1), Fin r)).comp
    (AbstractSimplicialComplex.continuous_realization_coe _)

/-- `ι` lands in the deleted join `J_n` (Blueprint C.1). -/
theorem joinToJ_mem_J (x : (joinCx r n).Realization) : joinToJ x ∈ J r n := by
  refine ⟨fun i v => AbstractSimplicialComplex.Realization.nonneg _ x _, ?_, ?_⟩
  · have h := AbstractSimplicialComplex.Realization.sum_eq_one _ x
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sigma] at h
    rw [Finset.sum_comm]
    exact h
  · intro i j hij
    rw [disjoint_supp_iff]
    intro v
    rcases TauCeti.realization_apply_eq_zero_of_fst_eq (x := x)
        (v := ⟨v, i⟩) (w := ⟨v, j⟩) rfl (fun h => hij (eq_of_heq (Sigma.mk.inj h).2)) with
      h | h
    · simp [joinToJ_apply, h]
    · simp [joinToJ_apply, h]

/-- `ι` is equivariant: if `y = g • x`, i.e. `y = mapDomain (g • ·) x`, then
`ι(y) = g • ι(x)` for the action `tupAct` of the permutation `g • ·` (Blueprint C.1). -/
theorem joinToJ_eq_tupAct {G : Type*} [Group G] [MulAction G (Fin r)] (g : G)
    (x y : (joinCx r n).Realization) (h : y.1 = Finsupp.mapDomain (g • ·) x.1) :
    joinToJ y = tupAct (MulAction.toPerm g) (joinToJ x) := by
  funext i v
  have hv : (⟨v, i⟩ : Σ _ : Fin (n + 1), Fin r) = g • ⟨v, g⁻¹ • i⟩ := by
    rw [Sigma.smul_mk, smul_inv_smul]
  rw [joinToJ_apply, h, hv, Finsupp.mapDomain_apply_of_injective (MulAction.injective g)]
  rfl

end TopComb

end
