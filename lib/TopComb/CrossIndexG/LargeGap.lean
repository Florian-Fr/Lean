module

public import TopComb.CrossIndexG.Bounds
public import TopComb.CrossIndexG.ExamplePGIndex
public import TopComb.CrossIndexG.OrderComplexJoin
public import TopComb.CrossIndexG.UnionExample

/-!
# Large gaps between the cross-index and the simplicial and topological indices

V. Bui, H. R. Daneshpajouh, R. Karasev, *The mapping index through the lens of the cross-index*,
arXiv:2605.12909, Proposition 3.8 and Theorem 1.6, for a nontrivial **finite** group `G`, and
Remarks 3.19 and 3.20, for a group with at least three elements.

* `xind_lexSum_Qn_eq_and_gIndex_eq` (**Proposition 3.8**): for a finite `G`-poset `P` with
  connected `Δ P`, `xind P = n - m + 1` and `ind Δ P = 1` (`2 ≤ m < n`), the join
  `Q = P * Q_{m-2} G` has `xind Q = n` and `ind Δ Q = m`.
* `exists_xind_eq_gIndex_eq` (**Theorem 1.6**): for every `n ≥ 1` there is a finite free `G`-poset
  `Q` (the `n`-fold join `P_G * ⋯ * P_G`) with `xind Q = 3n - 1` and `ind Δ Q = 2n - 1`.

The upper bounds for the index are the subadditivity under joins (`gIndex_orderComplex_lexSum_le`),
with Lemma 3.5 (`PG.gIndex_orderComplex_eq_one`). The lower bounds use Dold's theorem
(`GIndex.natCast_le_gIndex_of_isConnBelow`) and the connectivity of joins: `Δ P_G` is connected,
so the `n`-fold join is `(2n - 2)`-connected, and `Δ Q_{m-2} G ≅ E_{m-2} G` is `(m - 3)`-connected.
The paper instead maps `E_m G = (G * G) * E_{m-2} G` to `Δ Q` through `E_1 G → Δ P`
(`nonempty_equivariantMap_E_one`); both need Dold's theorem `ind E_m G = m`, true for finite `G`.
For an infinite group the lower bound fails: for `G = ℤ` (or any nontrivial free group) every free
`G`-space has `ind ≤ 1` (Remark 3.9 of the paper), so `ind Δ Q ≤ 1 < 2n - 1` for `n ≥ 2`.

The poset `P = P₁ ∪ P₂` of Theorem 3.18 is `UEx G g` for an injective `g : Fin 3 → G`
(`TopComb.CrossIndexG.UnionExample`); it has `xind P = 2` and `xind P₁ = xind P₂ = 0`.

* `UEx.sind_orderComplex_eq_one` (**Remark 3.20**, first part): `sind Δ P = 1`, by the equivariant
  simplicial map `Δ P → E_1 G` sending `x ∈ P₁` to `(x.sign, 1)` and `x ∈ P₂` to `(x.sign, 0)`.
* `UEx.gIndex_orderComplex_eq_one` (**Remark 3.19**): `ind Δ P = 1`. The upper bound is
  `ind Δ P ≤ sind Δ P = 1` (the paper uses `Δ P ⊆ Δ P₁ * Δ P₂` and the subadditivity of the index
  under joins), the lower bound is `xind P ≠ 0` with `ind Δ P ≤ 0 ↔ xind P ≤ 0`.
* `exists_xind_eq_sind_le` (**Remark 3.20**): for every `n ≥ 1` the `n`-fold join
  `Q = P * ⋯ * P` has `xind Q = 3n - 1` and `sind Δ Q ≤ 2n - 1`, so `xind - sind` is unbounded
  for every group with at least three elements (by Corollary 2.6 (a), `xind = sind` for `ℤ/2`).
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex

namespace TopComb.CrossIndexG

attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  isSimplicialAction_orderComplex_of_covariant

/-- `ind Δ Q_n G ≤ n`. -/
theorem gIndex_orderComplex_Qn_le {G : Type} [Group G] (n : ℕ) :
    GIndex.gIndex G (orderComplex (Qn G n)).Realization ≤ n :=
  gIndex_orderComplex_le_xind.trans (xind_le_of_map (GMap.id G _))

section Finite

variable {G : Type} [Group G] [Finite G] [Nontrivial G]

/-- **Proposition 3.8** of arXiv:2605.12909, for a finite group `G` and a finite poset `P`: if
`Δ P` is connected, `xind P = n - m + 1` and `ind Δ P = 1`, with `2 ≤ m < n`, then the join
`Q = P * Q_{m-2} G` has `xind Q = n` and `ind Δ Q = m`. -/
theorem xind_lexSum_Qn_eq_and_gIndex_eq {P : Type} [PartialOrder P] [MulAction G P]
    [CovariantClass G P (· • ·) (· ≤ ·)] [Finite P] {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    (hconn : TopologicalSpace.IsConnBelow 1 (orderComplex P).Realization)
    (hx : xind G P = (n - m + 1 : ℕ))
    (hi : GIndex.gIndex G (orderComplex P).Realization = 1) :
    xind G (P ⊕ₗ Qn G (m - 2)) = n ∧
      GIndex.gIndex G (orderComplex (P ⊕ₗ Qn G (m - 2))).Realization = m := by
  classical
  have : Nonempty P := hconn.1.map fun x => ((orderComplex P).isRelLowerSet_faces
    ((orderComplex P).support_mem x)).1.choose
  refine ⟨?_, le_antisymm ?_ ?_⟩
  · rw [xind_lexSum, hx, xind_Qn]
    norm_cast
    omega
  · have h := gIndex_orderComplex_lexSum_le (G := G) hi.le (gIndex_orderComplex_Qn_le (m - 2))
    convert h using 2
    omega
  · have h := isConnBelow_orderComplex_lexSum hconn
      (Qn.isConnBelow_orderComplex (G := G) (n := m - 2))
    have := (orderComplex (P ⊕ₗ Qn G (m - 2))).continuousConstSMul_realization G
    have h' := GIndex.natCast_le_gIndex_of_isConnBelow (G := G) h
    convert h' using 2
    omega

/-- The induction behind Theorem 1.6: the `(n + 1)`-fold join of `P_G` is a finite free `G`-poset
with `xind = 3n + 2`, `ind Δ = 2n + 1` and `(2n)`-connected `Δ`. -/
theorem exists_join_PG (n : ℕ) :
    ∃ (Q : Type) (_ : PartialOrder Q) (_ : MulAction G Q)
      (_ : CovariantClass G Q (· • ·) (· ≤ ·)), Finite Q ∧ Nonempty Q ∧ IsFreeAction G Q ∧
      xind G Q = (3 * n + 2 : ℕ) ∧
      GIndex.gIndex G (orderComplex Q).Realization = (2 * n + 1 : ℕ) ∧
      TopologicalSpace.IsConnBelow (2 * n + 1) (orderComplex Q).Realization := by
  classical
  obtain ⟨gs, hgs⟩ := exists_ne (1 : G)
  have hfin : Finite (PG G gs) := by
    have : Finite PGTag := Finite.of_injective (fun t : PGTag => match t with
      | .a1 => (0 : Fin 6) | .a2 => 1 | .a3 => 2 | .a4 => 3 | .a5 => 4 | .a6 => 5) fun a b h => by
      cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
    exact Finite.of_injective (fun x : PG G gs => (x.sign, x.tag)) fun x y h => by
      rcases x with ⟨a, i⟩
      rcases y with ⟨b, j⟩
      simp only [Prod.mk.injEq] at h
      rw [h.1, h.2]
  induction n with
  | zero =>
    refine ⟨PG G gs, inferInstance, inferInstance, inferInstance, hfin, inferInstance,
      PG.isFreeAction, ?_, ?_, PG.isConnBelow_one_orderComplex⟩
    · rw [PG.xind_eq_two hgs]
      rfl
    · rw [PG.gIndex_orderComplex_eq_one hgs]
      rfl
  | succ n ih =>
    obtain ⟨Q, _, _, _, hQfin, hQne, hQfree, hQx, hQi, hQc⟩ := ih
    have : Finite (Q ⊕ₗ PG G gs) := Finite.of_equiv _ toLex
    refine ⟨Q ⊕ₗ PG G gs, inferInstance, inferInstance, inferInstance, this,
      ⟨toLex (Sum.inr ⟨1, .a1⟩)⟩, isFreeAction_lexSum hQfree PG.isFreeAction, ?_, le_antisymm ?_ ?_,
      ?_⟩
    · rw [xind_lexSum, hQx, PG.xind_eq_two hgs]
      norm_cast
    · have h := gIndex_orderComplex_lexSum_le (G := G) hQi.le
        (PG.gIndex_orderComplex_eq_one hgs).le
      convert h using 2
    · have h := isConnBelow_orderComplex_lexSum hQc (PG.isConnBelow_one_orderComplex (gs := gs))
      have := (orderComplex (Q ⊕ₗ PG G gs)).continuousConstSMul_realization G
      have h' := GIndex.natCast_le_gIndex_of_isConnBelow (G := G) h
      convert h' using 2
    · have h := isConnBelow_orderComplex_lexSum hQc (PG.isConnBelow_one_orderComplex (gs := gs))
      convert h using 1

/-- **Theorem 1.6** of arXiv:2605.12909, for a nontrivial finite group `G`: for every `n ≥ 1`
there is a finite free `G`-poset `Q` with `xind Q = 3n - 1` and `ind Δ Q = 2n - 1`. -/
theorem exists_xind_eq_gIndex_eq {n : ℕ} (hn : 1 ≤ n) :
    ∃ (Q : Type) (_ : PartialOrder Q) (_ : MulAction G Q)
      (_ : CovariantClass G Q (· • ·) (· ≤ ·)), Finite Q ∧ IsFreeAction G Q ∧
      xind G Q = (3 * n - 1 : ℕ) ∧
      GIndex.gIndex G (orderComplex Q).Realization = (2 * n - 1 : ℕ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨Q, i1, i2, i3, hfin, -, hfree, hx, hi, -⟩ := exists_join_PG (G := G) k
  refine ⟨Q, i1, i2, i3, hfin, hfree, ?_, ?_⟩
  · rw [hx, show 3 * (k + 1) - 1 = 3 * k + 2 by omega]
  · rw [hi, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]

end Finite

/-! ### The poset of Theorem 3.18: Remarks 3.19 and 3.20 -/

/-- `sind Δ P ≤ 0` gives `xind P ≤ 0`: a map to `E_0 G` is constant on comparable pairs. -/
theorem xind_le_zero_of_sind_orderComplex_le_zero {G : Type} [Group G] {P : Type*} [Preorder P]
    [MulAction G P] (h : sind G (orderComplex P) ≤ 0) : xind G P ≤ 0 := by
  classical
  obtain ⟨f, hf, hface⟩ := sind_le_natCast_iff.mp (by exact_mod_cast h : sind G (orderComplex P) ≤
    ((0 : ℕ) : WithBot ℕ∞))
  refine xind_le_zero_iff.mpr ⟨fun p => (f p).2, fun g p => ?_, fun p q hpq => ?_⟩
  · change (f (g • p)).2 = g * (f p).2
    rw [hf]
    rfl
  · have hedge : ({p, q} : Finset P) ∈ orderComplex P :=
      (pair_mem_orderComplex_iff p q).mpr (.inl hpq)
    have := hface _ hedge p (by simp) q (by simp) (Fin.ext (by
      have := (f p).1.isLt
      have := (f q).1.isLt
      omega))
    change (f p).2 = (f q).2
    rw [this]

namespace UEx

variable {G : Type} [Group G] {g : Fin 3 → G}

/-- `sind Δ P ≤ 1`: `P₁` goes to the second join factor and `P₂` to the first. -/
theorem sind_orderComplex_le_one : sind G (orderComplex (UEx G g)) ≤ 1 := by
  classical
  refine sind_le_natCast_iff.mpr ⟨fun x => ⟨if x ∈ P₁ g then 1 else 0, x.sign⟩, fun k x => rfl,
    fun σ hσ v hv w hw hvw => ?_⟩
  have hsign : v.sign = w.sign := by
    by_cases hv1 : v ∈ P₁ g <;> by_cases hw1 : w ∈ P₁ g
    · rcases le_or_le_of_mem_orderComplex hσ hv hw with h | h
      · exact sign_eq_of_le_of_mem_P₁ hv1 hw1 h
      · exact (sign_eq_of_le_of_mem_P₁ hw1 hv1 h).symm
    · simp [hv1, hw1] at hvw
    · simp [hv1, hw1] at hvw
    · have hv2 : v ∈ P₂ g := (mem_P₁_or_mem_P₂ v).resolve_left hv1
      have hw2 : w ∈ P₂ g := (mem_P₁_or_mem_P₂ w).resolve_left hw1
      rcases le_or_le_of_mem_orderComplex hσ hv hw with h | h
      · exact sign_eq_of_le_of_mem_P₂ hv2 hw2 h
      · exact (sign_eq_of_le_of_mem_P₂ hw2 hv2 h).symm
  exact Sigma.ext hvw (heq_of_eq hsign)

/-- **Remark 3.20** of arXiv:2605.12909, first part: `sind Δ P = 1` for the poset `P` of
Theorem 3.18 (`g` injective), although `xind P = 2`. -/
theorem sind_orderComplex_eq_one (hg : Function.Injective g) :
    sind G (orderComplex (UEx G g)) = 1 := by
  refine le_antisymm sind_orderComplex_le_one ?_
  have hne : sind G (orderComplex (UEx G g)) ≠ ⊥ := fun h =>
    not_isEmpty_of_nonempty (UEx G g) (sind_eq_bot_iff.mp h)
  have hnz : ¬ sind G (orderComplex (UEx G g)) ≤ 0 := fun h => by
    have := xind_le_zero_of_sind_orderComplex_le_zero h
    rw [xind_eq_two hg] at this
    exact absurd this (by decide)
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp hne
  rw [← ha] at hnz ⊢
  have h0 : ¬ a ≤ 0 := fun h => hnz (by exact_mod_cast h)
  exact_mod_cast Order.one_le_iff_ne_zero.mpr fun h => h0 h.le

/-- **Remark 3.19** of arXiv:2605.12909: `ind Δ P = 1` for the poset `P` of Theorem 3.18
(`g` injective). -/
theorem gIndex_orderComplex_eq_one (hg : Function.Injective g) :
    GIndex.gIndex G (orderComplex (UEx G g)).Realization = 1 := by
  refine le_antisymm ((gIndex_le_sind (K := orderComplex (UEx G g))).trans
    sind_orderComplex_le_one) ?_
  have : Nonempty (orderComplex (UEx G g)).Realization := ⟨(orderComplex _).vertex ⟨1, .A⟩⟩
  have hne : GIndex.gIndex G (orderComplex (UEx G g)).Realization ≠ ⊥ := fun h =>
    not_isEmpty_of_nonempty _ (GIndex.gIndex_eq_bot_iff.mp h)
  have hnz : ¬ GIndex.gIndex G (orderComplex (UEx G g)).Realization ≤ 0 := fun h => by
    have := xind_le_zero_of_gIndex_orderComplex_le_zero h
    rw [xind_eq_two hg] at this
    exact absurd this (by decide)
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp hne
  rw [← ha] at hnz ⊢
  have h0 : ¬ a ≤ 0 := fun h => hnz (by exact_mod_cast h)
  exact_mod_cast Order.one_le_iff_ne_zero.mpr fun h => h0 h.le

end UEx

/-- The induction behind Remark 3.20: the `(n + 1)`-fold join of the poset of Theorem 3.18 has
`xind = 3n + 2` and `sind Δ ≤ 2n + 1`. -/
theorem exists_join_UEx {G : Type} [Group G] (hG : 3 ≤ ENat.card G) (n : ℕ) :
    ∃ (Q : Type) (_ : PartialOrder Q) (_ : MulAction G Q)
      (_ : CovariantClass G Q (· • ·) (· ≤ ·)), Nonempty Q ∧ IsFreeAction G Q ∧
      xind G Q = (3 * n + 2 : ℕ) ∧ sind G (orderComplex Q) ≤ (2 * n + 1 : ℕ) := by
  obtain ⟨g, hg⟩ := exists_injective_fin_three hG
  have : Nontrivial G := ⟨⟨g 0, g 1, fun h => absurd (hg h) (by decide)⟩⟩
  induction n with
  | zero =>
    refine ⟨UEx G g, inferInstance, inferInstance, inferInstance, inferInstance,
      UEx.isFreeAction, ?_, ?_⟩
    · rw [UEx.xind_eq_two hg]
      rfl
    · exact_mod_cast UEx.sind_orderComplex_le_one
  | succ n ih =>
    obtain ⟨Q, _, _, _, hQne, hQfree, hQx, hQs⟩ := ih
    refine ⟨Q ⊕ₗ UEx G g, inferInstance, inferInstance, inferInstance,
      ⟨toLex (Sum.inr ⟨1, .A⟩)⟩, isFreeAction_lexSum hQfree UEx.isFreeAction, ?_, ?_⟩
    · rw [xind_lexSum, hQx, UEx.xind_eq_two hg]
      norm_cast
    · have h := sind_orderComplex_lexSum_le hQs
        (by exact_mod_cast UEx.sind_orderComplex_le_one : sind G (orderComplex (UEx G g)) ≤
          ((1 : ℕ) : WithBot ℕ∞))
      convert h using 2

/-- **Remark 3.20** of arXiv:2605.12909: for a group `G` with at least three elements and every
`n ≥ 1` there is a free `G`-poset `Q` (the `n`-fold join of the poset of Theorem 3.18) with
`xind Q = 3n - 1` and `sind Δ Q ≤ 2n - 1`. -/
theorem exists_xind_eq_sind_le {G : Type} [Group G] (hG : 3 ≤ ENat.card G) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (Q : Type) (_ : PartialOrder Q) (_ : MulAction G Q)
      (_ : CovariantClass G Q (· • ·) (· ≤ ·)), IsFreeAction G Q ∧
      xind G Q = (3 * n - 1 : ℕ) ∧ sind G (orderComplex Q) ≤ (2 * n - 1 : ℕ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨Q, i1, i2, i3, -, hfree, hx, hs⟩ := exists_join_UEx hG k
  refine ⟨Q, i1, i2, i3, hfree, ?_, ?_⟩
  · rw [hx, show 3 * (k + 1) - 1 = 3 * k + 2 by omega]
  · rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
    exact hs

end TopComb.CrossIndexG
