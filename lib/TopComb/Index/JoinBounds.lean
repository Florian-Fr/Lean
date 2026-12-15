module

public import TopComb.Index.JoinAction
public import TopComb.Index.JoinRealization
public import TopComb.Index.JoinQuotient
public import TopComb.Index.JoinValues
public import TopComb.Index.Relations

@[expose] public section

/-!
# Index and coindex of finite simplicial joins

For finite simplicial complexes with simplicial `ℤˣ`-actions, joining maps to spheres
gives an index upper bound and joining maps from spheres gives a coindex lower bound.
The numerical forms use `WithBot.succ`, which sends the empty-space value `-1` to `0`.
Thus they include empty factors and infinite values without changing the join convention.

The index inequality is Proposition 5.3.2(iii) of J. Matoušek,
*Using the Borsuk–Ulam Theorem*. The coindex inequality and the convention `K * ∅ = K`
are Proposition 3.1(3) and footnote 5 of arXiv:2012.15372.
-/

noncomputable section

open Set Topology AbstractSimplicialComplex

attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  AbstractSimplicialComplex.continuousConstSMul_realization

namespace TopComb.SimplicialJoin

variable {α β : Type*} (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β)
variable {G : Type*} [Group G] [MulAction G α] [MulAction G β]
  [K.IsSimplicialAction G] [L.IsSimplicialAction G]

/-- Interpolation commutes with the action on the two vertex blocks. -/
theorem point_smul [Fintype α] [Fintype β] (g : G) (p : Parameters K L) :
    point K L (g • p.1, g • p.2.1, p.2.2) = g • point K L p := by
  apply Subtype.ext
  apply Finsupp.ext
  rintro (i | j)
  · simp only [point_inl, realization_smul_apply, Sum.smul_inl]
  · simp only [point_inr, realization_smul_apply, Sum.smul_inr]

/-- The left factor inclusion as a continuous equivariant map. -/
def inlEquivariantMap [DecidableEq α] [DecidableEq β] :
    EquivariantMap G K.Realization (K.join L).Realization where
  toContinuousMap := (inlMap K L).realizationMap
  map_smul' := inlMap_smul K L

/-- The right factor inclusion as a continuous equivariant map. -/
def inrEquivariantMap [DecidableEq α] [DecidableEq β] :
    EquivariantMap G L.Realization (K.join L).Realization where
  toContinuousMap := (inrMap K L).realizationMap
  map_smul' := inrMap_smul K L

/-- Projection away from an empty right factor as a continuous equivariant map. -/
def leftEquivariantProjection [DecidableEq α] [DecidableEq β] [IsEmpty β] :
    EquivariantMap G (K.join L).Realization K.Realization where
  toContinuousMap := (leftProjection K L).realizationMap
  map_smul' := leftProjection_smul K L

/-- Projection away from an empty left factor as a continuous equivariant map. -/
def rightEquivariantProjection [DecidableEq α] [DecidableEq β] [IsEmpty α] :
    EquivariantMap G (K.join L).Realization L.Realization where
  toContinuousMap := (rightProjection K L).realizationMap
  map_smul' := rightProjection_smul K L

end TopComb.SimplicialJoin

namespace TopComb.Z2

open SimplicialJoin

variable {α β : Type*} [Finite α] [Finite β]
variable (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β)
variable [MulAction ℤˣ α] [MulAction ℤˣ β]
  [K.IsSimplicialAction ℤˣ] [L.IsSimplicialAction ℤˣ]

/-- Index upper bound for finite simplicial joins: Proposition 5.3.2(iii) of
J. Matoušek, *Using the Borsuk–Ulam Theorem*, in its sphere-map form. -/
theorem indexLE_join {a b : ℕ} (hK : IndexLE K.Realization a)
    (hL : IndexLE L.Realization b) : IndexLE (K.join L).Realization (a + b + 1) := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rcases isEmpty_or_nonempty α with hα | hα
  · exact (hL.pullback (rightEquivariantProjection K L)).mono (by omega)
  rcases isEmpty_or_nonempty β with hβ | hβ
  · exact (hK.pullback (leftEquivariantProjection K L)).mono (by omega)
  exact TopComb.indexLE_of_joinQuotient
    ⟨point K L, continuous_point K L⟩ (isQuotientMap_point K L)
    (point_smul K L (-1)) (fun _ _ h => parameters_of_eq K L h) hK hL

/-- Coindex lower bound for finite simplicial joins: Proposition 3.1(3) of
arXiv:2012.15372, in its sphere-map form for `ℤ/2`. -/
theorem coindexGE_join {a b : ℕ} (hK : CoindexGE K.Realization a)
    (hL : CoindexGE L.Realization b) : CoindexGE (K.join L).Realization (a + b + 1) := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  exact TopComb.coindexGE_of_joinMap ⟨point K L, continuous_point K L⟩
    (point_smul K L (-1)) (point_zero K L) (point_one K L) hK hL

/-- Numerical index upper bound for finite simplicial joins: Proposition 5.3.2(iii)
of J. Matoušek, *Using the Borsuk–Ulam Theorem*. The shifted form includes the empty-factor
convention of footnote 5 of arXiv:2012.15372. -/
theorem ind_join_succ_le :
    WithBot.succ (ind (K.join L).Realization) ≤
      WithBot.succ (ind K.Realization) + WithBot.succ (ind L.Realization) := by
  classical
  apply withBotSucc_le_add_of_nat_bounds
  · intro hK
    let : IsEmpty α := ⟨fun v => (ind_eq_bot_iff.mp hK).false (K.vertex v)⟩
    exact ind_le_of_equivariantMap (rightEquivariantProjection K L)
  · intro hL
    let : IsEmpty β := ⟨fun v => (ind_eq_bot_iff.mp hL).false (L.vertex v)⟩
    exact ind_le_of_equivariantMap (leftEquivariantProjection K L)
  · intro a b ha hb
    exact ind_le_iff.mpr (indexLE_join K L (ind_le_iff.mp ha) (ind_le_iff.mp hb))

/-- Numerical coindex lower bound for finite simplicial joins: Proposition 3.1(3)
of arXiv:2012.15372. The shifted form includes empty factors and infinite values. -/
theorem le_coind_join_succ :
    WithBot.succ (coind K.Realization) + WithBot.succ (coind L.Realization) ≤
      WithBot.succ (coind (K.join L).Realization) := by
  classical
  apply add_withBotSucc_le_of_nat_bounds
  · exact coind_le_of_equivariantMap (inlEquivariantMap K L)
  · exact coind_le_of_equivariantMap (inrEquivariantMap K L)
  · intro a b ha hb
    exact le_coind_iff.mpr (coindexGE_join K L (le_coind_iff.mp ha) (le_coind_iff.mp hb))

end TopComb.Z2
