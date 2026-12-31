module

public import TopComb.Index.JoinBounds
public import TopComb.Index.OpenUnion
public import TopComb.Index.QuotientJoinIndex
public import TopComb.SimplicialTopology.JoinRealization
public import TopComb.Spaces.QuotientJoinTopology

/-!
# The index of a join and the index of the product

For `ℤ/2`-spaces `X` and `Y` the join `X ∗ Y` is the union of the open invariant sets `{t ≠ 1/2}`
and `{0 < t < 1}` of points `[x, y, t]`. The first one has an equivariant map to the disjoint
union of `X` and `Y`, the second one has an equivariant map to `X × Y`. Hence

`ind (X ∗ Y) ≤ max (ind X) (ind Y) + ind (X × Y) + 1`.

* `QuotientJoin.offMiddle`, `QuotientJoin.interior`: the two open invariant sets;
* `QuotientJoin.offMiddleMap`, `QuotientJoin.interiorMap`: the equivariant maps;
* `Z2.indexLE_quotientJoin_of_prod`: the bound for arbitrary `ℤ/2`-spaces;
* `Z2.indexLE_join_of_prod`, `Z2.ind_join_succ_le_of_prod`: the bound for the simplicial join of two
  simplicial complexes, one of them finite; the second form includes empty complexes and infinite
  values.

The two sets are homotopy equivalent to `X ⊔ Y` and `X × Y`, but the index needs only the
equivariant maps. The function `|2t - 1|` and its complement `1 - |2t - 1|` are an invariant
partition of unity for the cover, so no separation property of the join is needed.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

/-! ### The cover of the join -/

namespace QuotientJoin

variable {G X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Monoid G] [MulAction G X]
  [MulAction G Y]

/-- The diagonal action does not change the join parameter. -/
theorem param_smul (g : G) (z : QuotientJoin X Y) : param (g • z) = param z := by
  obtain ⟨p, rfl⟩ := exists_mk z
  rfl

variable (G X Y) in
/-- The open invariant set `{t ≠ 1/2}` of the join. -/
def offMiddle : SubMulAction G (QuotientJoin X Y) where
  carrier := {z | (param z : ℝ) ≠ 1 / 2}
  smul_mem' g z hz := by
    rw [mem_ofPred_eq, param_smul]
    exact hz

variable (G X Y) in
/-- The open invariant set `{0 < t < 1}` of the join. -/
def interior : SubMulAction G (QuotientJoin X Y) where
  carrier := nearY ∩ nearX
  smul_mem' g z hz := by
    change (param (g • z) : ℝ) < 1 ∧ 0 < (param (g • z) : ℝ)
    rw [param_smul]
    exact hz

theorem isOpen_offMiddle : IsOpen (offMiddle G X Y : Set (QuotientJoin X Y)) :=
  isOpen_ne_fun (continuous_subtype_val.comp param.2) continuous_const

theorem isOpen_interior : IsOpen (interior G X Y : Set (QuotientJoin X Y)) :=
  isOpen_nearY_inter_nearX

/-- The map `(x, y, t) ↦ x` for `t > 1/2` and `(x, y, t) ↦ y` for `t ≤ 1/2` to the disjoint
union. -/
def offMiddleRep (p : X × Y × I) : X ⊕ Y :=
  if (1 / 2 : ℝ) < p.2.2 then Sum.inl p.1 else Sum.inr p.2.1

theorem offMiddleRep_respects (p p' : X × Y × I) (h : mk p = mk p')
    (_ : mk p ∈ (offMiddle G X Y : Set (QuotientJoin X Y))) :
    offMiddleRep p = offMiddleRep p' := by
  obtain ⟨ht, hx, hy⟩ := eq_of_mk_eq h
  rw [offMiddleRep, offMiddleRep, ← ht]
  split_ifs with h'
  · rw [hx fun h0 => by rw [h0, Icc.coe_zero] at h'; linarith]
  · rw [hy fun h1 => h' (by rw [h1, Icc.coe_one]; norm_num)]

theorem continuous_offMiddleRep_descend :
    Continuous (descend (offMiddle G X Y : Set (QuotientJoin X Y)) offMiddleRep) := by
  refine continuous_of_continuous_mk isOpen_offMiddle ?_
  let P : Set (X × Y × I) := mk ⁻¹' (offMiddle G X Y : Set (QuotientJoin X Y))
  have he : (fun q : P => descend (offMiddle G X Y : Set (QuotientJoin X Y)) offMiddleRep
      ⟨mk q.1, q.2⟩) = fun q : P => offMiddleRep q.1 :=
    funext fun q => descend_mk (offMiddleRep_respects (G := G)) q.1 q.2
  rw [he]
  have ht : Continuous fun q : P => (q.1.2.2 : ℝ) := by fun_prop
  have hclopen : IsClopen {q : P | (1 / 2 : ℝ) < q.1.2.2} := by
    refine ⟨?_, isOpen_lt continuous_const ht⟩
    have : {q : P | (1 / 2 : ℝ) < q.1.2.2} = {q : P | (1 / 2 : ℝ) ≤ q.1.2.2} :=
      Set.ext fun q => ⟨fun h => show (1 / 2 : ℝ) ≤ _ from le_of_lt h,
        fun h => lt_of_le_of_ne h (Ne.symm q.2)⟩
    rw [this]
    exact isClosed_le continuous_const ht
  refine Continuous.if (fun q hq => ?_) (continuous_inl.comp (by fun_prop))
    (continuous_inr.comp (by fun_prop))
  rw [hclopen.frontier_eq] at hq
  exact hq.elim

/-- The equivariant map `{t ≠ 1/2} → X ⊔ Y` that sends `[x, y, t]` to `x` if `t > 1/2` and to `y` if
`t < 1/2`. -/
def offMiddleMap : EquivariantMap G (offMiddle G X Y) (X ⊕ Y) where
  toFun := descend (offMiddle G X Y : Set (QuotientJoin X Y)) offMiddleRep
  continuous_toFun := continuous_offMiddleRep_descend
  map_smul' g z := by
    obtain ⟨z, hz⟩ := z
    obtain ⟨p, rfl⟩ := exists_mk z
    refine (descend_mk (offMiddleRep_respects (G := G)) (g • p.1, g • p.2.1, p.2.2)
      ((offMiddle G X Y).smul_mem g hz)).trans ?_
    refine Eq.trans ?_
      (congrArg (g • ·) (descend_mk (offMiddleRep_respects (G := G)) p hz).symm)
    dsimp only [offMiddleRep]
    split_ifs <;> rfl

/-- The equivariant map `{0 < t < 1} → X × Y`, `[x, y, t] ↦ (x, y)`. -/
def interiorMap : EquivariantMap G (interior G X Y) (X × Y) where
  toContinuousMap := toProd
  map_smul' g z := by
    obtain ⟨z, hz⟩ := z
    obtain ⟨p, rfl⟩ := exists_mk z
    refine (toProd_mk (g • p.1, g • p.2.1, p.2.2) ((interior G X Y).smul_mem g hz)).trans ?_
    exact congrArg (g • ·) (toProd_mk p hz).symm

end QuotientJoin

namespace Z2

open QuotientJoin

section Space

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [MulAction ℤˣ X]
  [MulAction ℤˣ Y]

/-- **The index of a join is bounded by the index of the product.** For all `ℤ/2`-spaces `X` and `Y`
with `ind X ≤ M`, `ind Y ≤ M` and `ind (X × Y) ≤ n`, the join satisfies
`ind (X ∗ Y) ≤ M + n + 1`. -/
theorem indexLE_quotientJoin_of_prod {M n : ℕ} (hX : IndexLE X M) (hY : IndexLE Y M)
    (hXY : IndexLE (X × Y) n) : IndexLE (QuotientJoin X Y) (M + n + 1) := by
  refine indexLE_of_partition (U := offMiddle ℤˣ X Y) (V := interior ℤˣ X Y) isOpen_offMiddle
    isOpen_interior (φ := fun z => |2 * (param z : ℝ) - 1|) ?_ (fun z => ?_) (fun z hz => ?_)
    (fun z hz => ?_) ((hX.sum hY).pullback offMiddleMap) (hXY.pullback interiorMap)
  · exact ((continuous_const.mul (continuous_subtype_val.comp param.2)).sub continuous_const).abs
  · rw [param_smul]
  · have h : (param z : ℝ) = 1 / 2 := not_not.mp hz
    rw [h]
    norm_num
  · have h0 := (param z).2.1
    have h1 := (param z).2.2
    by_cases h : (param z : ℝ) < 1
    · have h' : (param z : ℝ) = 0 := by
        by_contra hne
        exact hz ⟨h, lt_of_le_of_ne h0 (Ne.symm hne)⟩
      rw [h']
      norm_num
    · have h' : (param z : ℝ) = 1 := le_antisymm h1 (not_lt.mp h)
      rw [h']
      norm_num

end Space

/-! ### Simplicial joins -/

section Simplicial

open SimplicialJoin

attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  AbstractSimplicialComplex.continuousConstSMul_realization

variable {α β : Type*} [Finite α]
variable (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β)
variable [MulAction ℤˣ α] [MulAction ℤˣ β]
  [K.IsSimplicialAction ℤˣ] [L.IsSimplicialAction ℤˣ]

/-- The realization of the simplicial join of two nonempty complexes, the first of them finite, has
an equivariant map to the join of the realizations (the inverse of a homeomorphism). -/
def joinToQuotientJoin [Nonempty α] [Nonempty β] :
    EquivariantMap ℤˣ (K.join L).Realization (QuotientJoin K.Realization L.Realization) :=
  letI := Fintype.ofFinite α
  let e := SimplicialTopology.joinRealizationHomeomorph K L
  { toFun := e.symm
    continuous_toFun := e.symm.continuous
    map_smul' := fun g z => by
      change e.symm (g • z) = g • e.symm z
      rw [e.symm_apply_eq]
      conv_lhs => rw [← e.apply_symm_apply z]
      obtain ⟨p, hp⟩ := exists_mk (e.symm z)
      rw [← hp, smul_mk]
      apply Subtype.ext
      apply Finsupp.ext
      rintro (i | j)
      · rw [realization_smul_apply]
        refine (SimplicialTopology.joinPoint_inl p.1 p.2.1 p.2.2 (g⁻¹ • i)).trans ?_
        refine Eq.trans ?_ (SimplicialTopology.joinPoint_inl (g • p.1) (g • p.2.1) p.2.2 i).symm
        rw [realization_smul_apply]
      · rw [realization_smul_apply]
        refine (SimplicialTopology.joinPoint_inr p.1 p.2.1 p.2.2 (g⁻¹ • j)).trans ?_
        refine Eq.trans ?_ (SimplicialTopology.joinPoint_inr (g • p.1) (g • p.2.1) p.2.2 j).symm
        rw [realization_smul_apply] }

/-- **The index of a simplicial join is bounded by the index of the product.** For simplicial
`ℤ/2`-complexes `K` and `L`, the first of them finite, with `ind K ≤ M`, `ind L ≤ M` and
`ind (K × L) ≤ n`, the join satisfies `ind (K ∗ L) ≤ M + n + 1`. -/
theorem indexLE_join_of_prod {M n : ℕ} (hK : IndexLE K.Realization M)
    (hL : IndexLE L.Realization M) (hKL : IndexLE (K.Realization × L.Realization) n) :
    IndexLE (K.join L).Realization (M + n + 1) := by
  classical
  rcases isEmpty_or_nonempty α with hα | hα
  · exact (hL.pullback (rightEquivariantProjection K L)).mono (by omega)
  rcases isEmpty_or_nonempty β with hβ | hβ
  · exact (hK.pullback (leftEquivariantProjection K L)).mono (by omega)
  exact (indexLE_quotientJoin_of_prod hK hL hKL).pullback (joinToQuotientJoin K L)

/-- **The index of a simplicial join is bounded by the index of the product**, in the form
`ind (K ∗ L) + 1 ≤ (max (ind K) (ind L) + 1) + (ind (K × L) + 1)` through `WithBot.succ`
(`-1 ↦ 0`, `∞ ↦ ∞`), which includes empty complexes and infinite values. -/
theorem ind_join_succ_le_of_prod :
    WithBot.succ (ind (K.join L).Realization) ≤
      WithBot.succ (max (ind K.Realization) (ind L.Realization)) +
        WithBot.succ (ind (K.Realization × L.Realization)) := by
  classical
  apply withBotSucc_le_add_of_nat_bounds
  · intro h
    have : IsEmpty α := ⟨fun v => (ind_eq_bot_iff.mp (max_eq_bot.mp h).1).false (K.vertex v)⟩
    refine (ind_le_of_equivariantMap (rightEquivariantProjection K L)).trans ?_
    rw [(max_eq_bot.mp h).2]
    exact bot_le
  · intro h
    rcases isEmpty_prod.mp (ind_eq_bot_iff.mp h) with hK | hL
    · have : IsEmpty α := ⟨fun v => hK.false (K.vertex v)⟩
      exact (ind_le_of_equivariantMap (rightEquivariantProjection K L)).trans (le_max_right _ _)
    · have : IsEmpty β := ⟨fun v => hL.false (L.vertex v)⟩
      exact (ind_le_of_equivariantMap (leftEquivariantProjection K L)).trans (le_max_left _ _)
  · intro M n hM hn
    exact ind_le_iff.mpr (indexLE_join_of_prod K L
      (ind_le_iff.mp ((le_max_left _ _).trans hM)) (ind_le_iff.mp ((le_max_right _ _).trans hM))
      (ind_le_iff.mp hn))

end Simplicial

end Z2

end TopComb
