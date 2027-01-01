module

public import TopComb.CrossIndexG.Join
public import TopComb.CrossIndexG.SimplicialComparison
public import TopComb.Index.GIndexJoin
public import TopComb.Index.GIndexBounds
public import TopComb.Connectivity.Join

/-!
# Order complexes of joins of `G`-posets

For V. Bui, H. R. Daneshpajouh, R. Karasev, *The mapping index through the lens of the cross-index*,
arXiv:2605.12909, Section 3.1. The join `P * Q` of posets is `P ⊕ₗ Q`, every element of `P` below
every element of `Q` (`TopComb.CrossIndexG.Join`).

* `orderComplexLexSumHomeomorph`: **`Δ(P * Q) ≅_G Δ P * Δ Q`**, the realization of the order
  complex of the join is `G`-homeomorphic to the realization of the simplicial join of the order
  complexes (`orderComplexLexSumHomeomorph_smul`); the chains of `P ⊕ₗ Q` are the unions of a chain
  of `P` and a chain of `Q`.
* `gIndex_orderComplex_lexSum_le`: `ind Δ(P * Q) ≤ ind Δ P + ind Δ Q + 1` for finite `P`, `Q`
  (inequality (3.1) of the paper, for realizations of order complexes).
* `isConnBelow_orderComplex_lexSum`: `conn Δ(P * Q) ≥ conn Δ P + conn Δ Q + 2`.
* `sind_orderComplex_lexSum_le`: `sind Δ(P * Q) ≤ sind Δ P + sind Δ Q + 1`.
* `nonempty_equivariantMap_E_one`: for a finite group `G` and a poset `P` with connected `‖Δ P‖`
  there is a `G`-map `E_1 G → ‖Δ P‖` (used in the proofs of Theorem 1.6 and Proposition 3.8).
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open TauCeti.PreAbstractSimplicialComplex.SimplicialMap TauCeti.SetLike Sum

namespace TopComb.CrossIndexG

attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  isSimplicialAction_orderComplex_of_covariant

section Chains

variable {P Q : Type*} [Preorder P] [Preorder Q]

/-- The chains of `P ⊕ₗ Q` are the sets whose two parts are chains or empty. -/
theorem mem_orderComplex_lexSum_iff {σ : Finset (P ⊕ Q)} :
    σ.map toLex.toEmbedding ∈ orderComplex (P ⊕ₗ Q) ↔
      σ ∈ (orderComplex P).join (orderComplex Q) := by
  rw [mem_orderComplex_iff', AbstractSimplicialComplex.mem_join_iff, mem_orderComplex_iff',
    mem_orderComplex_iff', Finset.map_nonempty]
  refine and_congr_right fun _ => ⟨fun h => ⟨?_, ?_⟩, fun h => ?_⟩
  · refine (Finset.eq_empty_or_nonempty _).imp id fun hne => ⟨hne, fun p hp q hq => ?_⟩
    rw [Finset.mem_toLeft] at hp hq
    have := h _ (Finset.mem_map_of_mem _ hp) _ (Finset.mem_map_of_mem _ hq)
    simpa [Lex.inl_le_inl_iff] using this
  · refine (Finset.eq_empty_or_nonempty _).imp id fun hne => ⟨hne, fun p hp q hq => ?_⟩
    rw [Finset.mem_toRight] at hp hq
    have := h _ (Finset.mem_map_of_mem _ hp) _ (Finset.mem_map_of_mem _ hq)
    simpa [Lex.inr_le_inr_iff] using this
  · intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    rcases a with p | q <;> rcases b with p' | q'
    · rcases h.1 with h1 | h1
      · exact absurd (Finset.mem_toLeft.mpr ha) (by rw [h1]; exact Finset.notMem_empty _)
      · simpa [Lex.inl_le_inl_iff] using
          h1.2 p (Finset.mem_toLeft.mpr ha) p' (Finset.mem_toLeft.mpr hb)
    · exact .inl (Lex.inl_le_inr _ _)
    · exact .inr (Lex.inl_le_inr _ _)
    · rcases h.2 with h1 | h1
      · exact absurd (Finset.mem_toRight.mpr ha) (by rw [h1]; exact Finset.notMem_empty _)
      · simpa [Lex.inr_le_inr_iff] using
          h1.2 q (Finset.mem_toRight.mpr ha) q' (Finset.mem_toRight.mpr hb)

variable [DecidableEq P] [DecidableEq Q]

/-- `Δ(P ⊕ₗ Q) → Δ P * Δ Q`, `toLex x ↦ x`, simplicial. -/
def lexSumToJoin : PreAbstractSimplicialComplex.SimplicialMap
    (orderComplex (P ⊕ₗ Q)).toPreAbstractSimplicialComplex
    ((orderComplex P).join (orderComplex Q)).toPreAbstractSimplicialComplex where
  toFun := ofLex
  map_face' := by
    intro σ hσ
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex] at hσ ⊢
    rw [← mem_orderComplex_lexSum_iff]
    have heq : (σ.image ofLex).map toLex.toEmbedding = σ := by
      ext x
      constructor
      · intro hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        exact hz
      · intro hx
        exact Finset.mem_map.mpr ⟨ofLex x, Finset.mem_image_of_mem _ hx, rfl⟩
    rw [heq]
    exact hσ

/-- `Δ P * Δ Q → Δ(P ⊕ₗ Q)`, `x ↦ toLex x`, simplicial. -/
def joinToLexSum : PreAbstractSimplicialComplex.SimplicialMap
    ((orderComplex P).join (orderComplex Q)).toPreAbstractSimplicialComplex
    (orderComplex (P ⊕ₗ Q)).toPreAbstractSimplicialComplex where
  toFun := toLex
  map_face' := by
    intro σ hσ
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex] at hσ ⊢
    rw [← mem_orderComplex_lexSum_iff] at hσ
    convert hσ using 1
    exact (Finset.map_eq_image (toLex.toEmbedding : P ⊕ Q ↪ P ⊕ₗ Q) σ).symm

/-- **`‖Δ(P * Q)‖ ≅ ‖Δ P * Δ Q‖`**. -/
def orderComplexLexSumHomeomorph :
    (orderComplex (P ⊕ₗ Q)).Realization ≃ₜ ((orderComplex P).join (orderComplex Q)).Realization
    where
  toFun := lexSumToJoin.realizationMap
  invFun := joinToLexSum.realizationMap
  left_inv x := by
    have hcomp : (⇑joinToLexSum ∘ ⇑lexSumToJoin : P ⊕ₗ Q → P ⊕ₗ Q) = id :=
      funext fun y => toLex_ofLex y
    apply Subtype.ext
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, ← Finsupp.mapDomain_comp,
      hcomp, Finsupp.mapDomain_id]
  right_inv x := by
    have hcomp : (⇑lexSumToJoin ∘ ⇑joinToLexSum : P ⊕ Q → P ⊕ Q) = id :=
      funext fun y => ofLex_toLex y
    apply Subtype.ext
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, ← Finsupp.mapDomain_comp,
      hcomp, Finsupp.mapDomain_id]
  continuous_toFun := lexSumToJoin.realizationMap.continuous
  continuous_invFun := joinToLexSum.realizationMap.continuous

end Chains

section Action

variable {G : Type*} [Group G] {P Q : Type*} [PartialOrder P] [PartialOrder Q] [MulAction G P]
  [MulAction G Q] [CovariantClass G P (· • ·) (· ≤ ·)] [CovariantClass G Q (· • ·) (· ≤ ·)]

variable [DecidableEq P] [DecidableEq Q]

/-- The homeomorphism `‖Δ(P * Q)‖ ≅ ‖Δ P * Δ Q‖` is equivariant. -/
theorem orderComplexLexSumHomeomorph_smul (g : G) (x : (orderComplex (P ⊕ₗ Q)).Realization) :
    orderComplexLexSumHomeomorph (g • x) = g • orderComplexLexSumHomeomorph x := by
  have hf : ∀ (g : G) (v : P ⊕ₗ Q), lexSumToJoin (g • v) = g • lexSumToJoin v := fun _ _ => rfl
  exact SimplicialJoin.realizationMap_smul _ _ lexSumToJoin hf g x

/-- The `G`-homeomorphism `‖Δ(P * Q)‖ → ‖Δ P * Δ Q‖` as a `G`-map. -/
def lexSumToJoinMap : EquivariantMap G (orderComplex (P ⊕ₗ Q)).Realization
    ((orderComplex P).join (orderComplex Q)).Realization where
  toContinuousMap := ⟨orderComplexLexSumHomeomorph, orderComplexLexSumHomeomorph.continuous⟩
  map_smul' g x := orderComplexLexSumHomeomorph_smul g x

/-- The `G`-homeomorphism `‖Δ P * Δ Q‖ → ‖Δ(P * Q)‖` as a `G`-map. -/
def joinToLexSumMap : EquivariantMap G ((orderComplex P).join (orderComplex Q)).Realization
    (orderComplex (P ⊕ₗ Q)).Realization where
  toContinuousMap :=
    ⟨orderComplexLexSumHomeomorph.symm, orderComplexLexSumHomeomorph.symm.continuous⟩
  map_smul' g x := by
    apply orderComplexLexSumHomeomorph.injective
    change orderComplexLexSumHomeomorph (orderComplexLexSumHomeomorph.symm (g • x)) =
      orderComplexLexSumHomeomorph (g • orderComplexLexSumHomeomorph.symm x)
    rw [orderComplexLexSumHomeomorph_smul, Homeomorph.apply_symm_apply,
      Homeomorph.apply_symm_apply]

end Action

/-! ### Indices of joins -/

section Index

variable {G : Type} [Group G] {P Q : Type} [PartialOrder P] [PartialOrder Q] [MulAction G P]
  [MulAction G Q] [CovariantClass G P (· • ·) (· ≤ ·)] [CovariantClass G Q (· • ·) (· ≤ ·)]

/-- **Subadditivity of the index under joins** (inequality (3.1) of arXiv:2605.12909) for order
complexes of finite `G`-posets: natural bounds `a`, `b` on `ind Δ P`, `ind Δ Q` give
`ind Δ(P * Q) ≤ a + b + 1`. -/
theorem gIndex_orderComplex_lexSum_le [Finite G] [Finite P] [Finite Q] {a b : ℕ}
    (hP : GIndex.gIndex G (orderComplex P).Realization ≤ a)
    (hQ : GIndex.gIndex G (orderComplex Q).Realization ≤ b) :
    GIndex.gIndex G (orderComplex (P ⊕ₗ Q)).Realization ≤ ((a + b + 1 : ℕ) : WithBot ℕ∞) := by
  classical
  exact (GIndex.gIndex_mono lexSumToJoinMap).trans
    (GIndex.gIndex_join_le (orderComplex P) (orderComplex Q) hP hQ)

omit [MulAction G P] [MulAction G Q] [CovariantClass G P (· • ·) (· ≤ ·)]
  [CovariantClass G Q (· • ·) (· ≤ ·)] in
/-- **Connectivity of joins of posets**: if `‖Δ P‖` is `IsConnBelow a` and `‖Δ Q‖` is
`IsConnBelow b`, then `‖Δ(P * Q)‖` is `IsConnBelow (a + b + 1)`. -/
theorem isConnBelow_orderComplex_lexSum [Finite P] [Finite Q] {a b : ℕ}
    (hP : TopologicalSpace.IsConnBelow a (orderComplex P).Realization)
    (hQ : TopologicalSpace.IsConnBelow b (orderComplex Q).Realization) :
    TopologicalSpace.IsConnBelow (a + b + 1) (orderComplex (P ⊕ₗ Q)).Realization := by
  classical
  exact (TopologicalSpace.IsConnBelow.homeomorph_iff orderComplexLexSumHomeomorph _).2
    (isConnBelow_join hP hQ)

/-- The first `a + 1` join factors of `E_{a+b+1} G`. -/
def shiftL {a : ℕ} (b : ℕ) (v : Σ _ : Fin (a + 1), G) : Σ _ : Fin (a + b + 1 + 1), G :=
  ⟨⟨v.1, by omega⟩, v.2⟩

/-- The last `b + 1` join factors of `E_{a+b+1} G`. -/
def shiftR (a : ℕ) {b : ℕ} (v : Σ _ : Fin (b + 1), G) : Σ _ : Fin (a + b + 1 + 1), G :=
  ⟨⟨a + 1 + v.1, by omega⟩, v.2⟩

omit [CovariantClass G P (· • ·) (· ≤ ·)] [CovariantClass G Q (· • ·) (· ≤ ·)] in
/-- **Subadditivity of the simplicial index under joins**: `sind Δ P ≤ a` and `sind Δ Q ≤ b` give
`sind Δ(P * Q) ≤ a + b + 1`; the join factors of `Q` come after those of `P`. -/
theorem sind_orderComplex_lexSum_le {a b : ℕ} (hP : sind G (orderComplex P) ≤ a)
    (hQ : sind G (orderComplex Q) ≤ b) :
    sind G (orderComplex (P ⊕ₗ Q)) ≤ ((a + b + 1 : ℕ) : WithBot ℕ∞) := by
  obtain ⟨f, hf, hface⟩ := sind_le_natCast_iff.mp hP
  obtain ⟨f', hf', hface'⟩ := sind_le_natCast_iff.mp hQ
  refine sind_le_natCast_iff.mpr ⟨fun x => Sum.elim (fun p => shiftL b (f p))
    (fun q => shiftR a (f' q)) (ofLex x), fun g x => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := toLex.surjective x
    rcases x with p | q
    · change shiftL b (f (g • p)) = g • shiftL b (f p)
      rw [hf]
      rfl
    · change shiftR a (f' (g • q)) = g • shiftR a (f' q)
      rw [hf']
      rfl
  · classical
    intro σ hσ v hv w hw hvw
    obtain ⟨v, rfl⟩ := toLex.surjective v
    obtain ⟨w, rfl⟩ := toLex.surjective w
    have hσ' : σ.map toLex.symm.toEmbedding ∈ (orderComplex P).join (orderComplex Q) := by
      rw [← mem_orderComplex_lexSum_iff]
      convert hσ
      ext x
      simp
    rw [AbstractSimplicialComplex.mem_join_iff] at hσ'
    rcases v with p | q <;> rcases w with p' | q'
    · have hp : p ∈ (σ.map toLex.symm.toEmbedding).toLeft :=
        Finset.mem_toLeft.mpr (Finset.mem_map.mpr ⟨_, hv, rfl⟩)
      have hp' : p' ∈ (σ.map toLex.symm.toEmbedding).toLeft :=
        Finset.mem_toLeft.mpr (Finset.mem_map.mpr ⟨_, hw, rfl⟩)
      rcases hσ'.2.1 with h1 | h1
      · exact absurd hp (by rw [h1]; exact Finset.notMem_empty _)
      have hvw' : (f p).1 = (f p').1 := Fin.ext (by
        have := congrArg Fin.val hvw
        simpa [shiftL] using this)
      change shiftL b (f p) = shiftL b (f p')
      rw [hface _ h1 p hp p' hp' hvw']
    · have := congrArg Fin.val hvw
      change ((f p).1 : ℕ) = a + 1 + (f' q').1 at this
      omega
    · have := congrArg Fin.val hvw
      change a + 1 + ((f' q).1 : ℕ) = (f p').1 at this
      omega
    · have hq : q ∈ (σ.map toLex.symm.toEmbedding).toRight :=
        Finset.mem_toRight.mpr (Finset.mem_map.mpr ⟨_, hv, rfl⟩)
      have hq' : q' ∈ (σ.map toLex.symm.toEmbedding).toRight :=
        Finset.mem_toRight.mpr (Finset.mem_map.mpr ⟨_, hw, rfl⟩)
      rcases hσ'.2.2 with h1 | h1
      · exact absurd hq (by rw [h1]; exact Finset.notMem_empty _)
      have hvw' : (f' q).1 = (f' q').1 := Fin.ext (by
        have := congrArg Fin.val hvw
        change a + 1 + ((f' q).1 : ℕ) = a + 1 + (f' q').1 at this
        omega)
      change shiftR a (f' q) = shiftR a (f' q')
      rw [hface' _ h1 q hq q' hq' hvw']

end Index

/-! ### A `G`-map `E_1 G → Δ P` -/

section EOne

variable {G : Type} [Group G] [Finite G] {P : Type*} [PartialOrder P] [MulAction G P]
  [CovariantClass G P (· • ·) (· ≤ ·)]

/-- For a finite group `G` and a `G`-poset `P` with connected `‖Δ P‖` there is a `G`-map
`E_1 G = G * G → ‖Δ P‖` (the step `ψ : E_1 G → Δ P_G` in the proofs of Theorem 1.6 and
Proposition 3.8 of arXiv:2605.12909): `E_1 G` is a free `1`-dimensional `G`-complex. -/
theorem nonempty_equivariantMap_E_one
    (hP : TopologicalSpace.IsConnBelow 1 (orderComplex P).Realization) :
    Nonempty (EquivariantMap G (GIndex.EG G 1) (orderComplex P).Realization) := by
  have := (orderComplex P).continuousConstSMul_realization G
  exact GIndex.nonempty_equivariantMap_of_isConnBelow (GIndex.E G 1) (GIndex.isFreeAction_E G 1)
    (GIndex.dimension_E_le G 1) hP

end EOne

end TopComb.CrossIndexG
