module

public import TopComb.CrossIndexG.ExamplePG
public import TopComb.CrossIndexG.SimplicialComparison
public import TopComb.Connectivity.Join

/-!
# The topological index of `Δ P_G` (Lemma 3.5)

V. Bui, H. R. Daneshpajouh, R. Karasev, *The mapping index through the lens of the cross-index*,
arXiv:2605.12909, Example 3.3 and Lemma 3.5, for an arbitrary group `G` and `g_* ≠ e`.

* `PG.xind_face_le_one`: the face poset `F(Δ P_G)` (the chains of `P_G`) has cross-index at most
  `1`. A vertex goes to value `0`, a chain with at least two elements to value `1`, with the sign
  of the middle element of the maximal chains through it (`PG.midSign`). This is the combinatorial
  form of the paper's argument: every triangle `x ≺ y ≺ z` of `Δ P_G` has the free edge
  `{x, z}` (the open interval `(x, z)` is `{y}`, `PG.sign_mid`), and the chains through a middle
  element `y` form one component.
* `PG.gIndex_orderComplex_eq_one` (**Lemma 3.5**): `ind Δ P_G = 1`. The upper bound is
  `ind Δ P_G ≤ ind Δ F(Δ P_G) ≤ xind F(Δ P_G) ≤ 1` (the barycentric subdivision and (2.3)), the
  lower bound is `xind P_G = 2 ≠ 0` (Lemma 3.4) with `ind Δ P ≤ 0 ↔ xind P ≤ 0`.
* `PG.isConnBelow_one_orderComplex`: `‖Δ P_G‖` is connected, for a finite `G`.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open TauCeti.SetLike

namespace TopComb.CrossIndexG

attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  isSimplicialAction_orderComplex_of_covariant faceMulActionPre covariantClass_face

namespace PG

variable {G : Type} [Group G] {gs : G}

/-! ### Chains of `P_G` -/

/-- Two elements of a chain of `P_G` on the same level are equal. -/
theorem eq_of_level_eq {σ : Finset (PG G gs)} (hσ : σ ∈ orderComplex (PG G gs)) {x y : PG G gs}
    (hx : x ∈ σ) (hy : y ∈ σ) (h : x.tag.level = y.tag.level) : x = y := by
  rcases le_or_le_of_mem_orderComplex hσ hx hy with (e | e) | (e | e)
  · exact e
  · exact absurd h (level_lt_of_rel e).ne
  · exact e.symm
  · exact absurd h.symm (level_lt_of_rel e).ne

/-- In a chain of `P_G`, an element of a lower level is below an element of a higher level. -/
theorem rel_of_level_lt {σ : Finset (PG G gs)} (hσ : σ ∈ orderComplex (PG G gs)) {x y : PG G gs}
    (hx : x ∈ σ) (hy : y ∈ σ) (h : x.tag.level < y.tag.level) : Rel gs x y := by
  rcases le_or_le_of_mem_orderComplex hσ hx hy with (e | e) | (e | e)
  · exact absurd h (by rw [e]; exact lt_irrefl _)
  · exact e
  · exact absurd h (by rw [e]; exact lt_irrefl _)
  · exact absurd (level_lt_of_rel e) (not_lt.mpr h.le)

/-- The middle element `y` of `x ≺ y ≺ z` is determined by `x` and the label of `z`: its sign is
`x.sign` below `a_5`, and `x.sign · g_*` (for `x` labelled `a_1`) or `x.sign` below `a_6`. -/
theorem sign_mid {x y z : PG G gs} (hxy : Rel gs x y) (hyz : Rel gs y z) :
    y.sign = if z.tag = .a6 then (if x.tag = .a1 then x.sign * gs else x.sign) else x.sign := by
  rcases x with ⟨a, i⟩; rcases y with ⟨b, j⟩; rcases z with ⟨c, k⟩
  cases i <;> cases j <;> cases k <;> simp_all [Rel]

omit [Group G] in
/-- An element labelled `a_6` has level `2`. -/
theorem level_two_of_tag_a6 {z : PG G gs} (h : z.tag = .a6) : z.tag.level = 2 := by
  rw [h]
  rfl

omit [Group G] in
/-- The level is `0`, `1` or `2`. -/
theorem level_eq_two {x : PG G gs} (h0 : x.tag.level ≠ 0) (h1 : x.tag.level ≠ 1) :
    x.tag.level = 2 := by
  rcases x with ⟨a, i⟩
  cases i <;> simp_all [PGTag.level]

/-- The sign of a chain of `P_G`: the sign of its element of level `1`, otherwise the sign of the
middle element of the maximal chains through it (`sign_mid`), otherwise the sign of its element. -/
def midSign (σ : Finset (PG G gs)) : G := by
  classical
  exact if h1 : ∃ y ∈ σ, y.tag.level = 1 then h1.choose.sign
    else if h0 : ∃ x ∈ σ, x.tag.level = 0 then
      (if ∃ z ∈ σ, z.tag = .a6 then (if h0.choose.tag = .a1 then h0.choose.sign * gs
        else h0.choose.sign) else h0.choose.sign)
    else if h2 : σ.Nonempty then h2.choose.sign else 1

variable {σ : Finset (PG G gs)}

theorem midSign_of_level_one (hσ : σ ∈ orderComplex (PG G gs)) {y : PG G gs} (hy : y ∈ σ)
    (hy1 : y.tag.level = 1) : midSign σ = y.sign := by
  have h1 : ∃ y ∈ σ, y.tag.level = 1 := ⟨y, hy, hy1⟩
  unfold midSign
  rw [dite_eq_left_of_eq_true (eq_true h1)]
  rw [eq_of_level_eq hσ h1.choose_spec.1 hy (h1.choose_spec.2.trans hy1.symm)]

theorem midSign_of_level_zero (hσ : σ ∈ orderComplex (PG G gs)) (hn : ¬ ∃ y ∈ σ, y.tag.level = 1)
    {x : PG G gs} (hx : x ∈ σ) (hx0 : x.tag.level = 0) :
    midSign σ = if ∃ z ∈ σ, z.tag = .a6 then (if x.tag = .a1 then x.sign * gs else x.sign)
      else x.sign := by
  classical
  have h0 : ∃ x ∈ σ, x.tag.level = 0 := ⟨x, hx, hx0⟩
  have e := eq_of_level_eq hσ h0.choose_spec.1 hx (h0.choose_spec.2.trans hx0.symm)
  unfold midSign
  rw [dite_eq_right_of_eq_false (eq_false hn), dite_eq_left_of_eq_true (eq_true h0)]
  simp only [e]

theorem midSign_of_level_two (hσ : σ ∈ orderComplex (PG G gs)) (hn : ¬ ∃ y ∈ σ, y.tag.level = 1)
    (hn' : ¬ ∃ x ∈ σ, x.tag.level = 0) {z : PG G gs} (hz : z ∈ σ) : midSign σ = z.sign := by
  have h2 : σ.Nonempty := ⟨z, hz⟩
  have hl (w : PG G gs) (hw : w ∈ σ) : w.tag.level = 2 :=
    level_eq_two (fun h => hn' ⟨w, hw, h⟩) fun h => hn ⟨w, hw, h⟩
  unfold midSign
  rw [dite_eq_right_of_eq_false (eq_false hn), dite_eq_right_of_eq_false (eq_false hn'),
    dite_eq_left_of_eq_true (eq_true h2)]
  rw [eq_of_level_eq hσ h2.choose_spec hz ((hl _ h2.choose_spec).trans (hl z hz).symm)]

/-- A chain with at least two elements and no element of level `1` has an element of level `0`
and an element of level `2`. -/
theorem exists_level_zero_two (hσ : σ ∈ orderComplex (PG G gs)) (hc : 1 < σ.card)
    (hn : ¬ ∃ y ∈ σ, y.tag.level = 1) :
    ∃ x ∈ σ, ∃ z ∈ σ, x.tag.level = 0 ∧ z.tag.level = 2 := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hc
  have hl (w : PG G gs) (hw : w ∈ σ) : w.tag.level = 0 ∨ w.tag.level = 2 := by
    by_cases h0 : w.tag.level = 0
    · exact .inl h0
    · exact .inr (level_eq_two h0 fun h => hn ⟨w, hw, h⟩)
  have hne : a.tag.level ≠ b.tag.level := fun h => hab (eq_of_level_eq hσ ha hb h)
  rcases hl a ha with h1 | h1 <;> rcases hl b hb with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · exact ⟨a, ha, b, hb, h1, h2⟩
  · exact ⟨b, hb, a, ha, h2, h1⟩
  · exact absurd (h1.trans h2.symm) hne

/-- A chain with no element of level `1` has at most two elements. -/
theorem card_le_two (hσ : σ ∈ orderComplex (PG G gs)) (hn : ¬ ∃ y ∈ σ, y.tag.level = 1) :
    σ.card ≤ 2 := by
  classical
  have hmaps : ∀ w ∈ σ, w.tag.level ∈ ({0, 2} : Finset (Fin 3)) := fun w hw => by
    by_cases h0 : w.tag.level = 0
    · simp [h0]
    · simp [level_eq_two h0 fun h => hn ⟨w, hw, h⟩]
  have := Finset.card_le_card_of_injOn (fun w : PG G gs => w.tag.level) hmaps
    fun x hx y hy h => eq_of_level_eq hσ hx hy h
  simpa using this

/-! ### The face poset of `Δ P_G` -/

/-- Membership in a translated chain. -/
theorem mem_smul_face {g : G} {τ : Face (orderComplex (PG G gs)).toPreAbstractSimplicialComplex}
    {y : PG G gs} : y ∈ (g • τ).1 ↔ g⁻¹ • y ∈ τ.1 := by
  change y ∈ τ.1.map ⟨(g • ·), MulAction.injective g⟩ ↔ _
  rw [Finset.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro h
    exact ⟨g⁻¹ • y, h, by simp⟩

theorem smul_mem_smul_face {g : G}
    {τ : Face (orderComplex (PG G gs)).toPreAbstractSimplicialComplex} {x : PG G gs}
    (hx : x ∈ τ.1) : g • x ∈ (g • τ).1 :=
  mem_smul_face.mpr (by simpa using hx)

/-- The sign of chains is equivariant. -/
theorem midSign_smul (g : G) (τ : Face (orderComplex (PG G gs)).toPreAbstractSimplicialComplex) :
    midSign (g • τ).1 = g * midSign τ.1 := by
  have hτ : τ.1 ∈ orderComplex (PG G gs) := τ.2
  have hgτ : (g • τ).1 ∈ orderComplex (PG G gs) := (g • τ).2
  by_cases h1 : ∃ y ∈ τ.1, y.tag.level = 1
  · obtain ⟨y, hy, hy1⟩ := h1
    rw [midSign_of_level_one hτ hy hy1, midSign_of_level_one hgτ (smul_mem_smul_face hy) hy1]
    rfl
  have hn : ¬ ∃ y ∈ (g • τ).1, y.tag.level = 1 := fun ⟨y, hy, hy1⟩ =>
    h1 ⟨g⁻¹ • y, mem_smul_face.mp hy, hy1⟩
  by_cases h0 : ∃ x ∈ τ.1, x.tag.level = 0
  · obtain ⟨x, hx, hx0⟩ := h0
    rw [midSign_of_level_zero hτ h1 hx hx0,
      midSign_of_level_zero hgτ hn (smul_mem_smul_face hx) hx0]
    have hiff : (∃ z ∈ (g • τ).1, z.tag = .a6) ↔ ∃ z ∈ τ.1, z.tag = .a6 :=
      ⟨fun ⟨z, hz, hz6⟩ => ⟨g⁻¹ • z, mem_smul_face.mp hz, hz6⟩,
        fun ⟨z, hz, hz6⟩ => ⟨g • z, smul_mem_smul_face hz, hz6⟩⟩
    by_cases h6 : ∃ z ∈ τ.1, z.tag = .a6
    · by_cases ha : x.tag = .a1
      · simp [h6, hiff.mpr h6, ha, mul_assoc]
      · simp [h6, hiff.mpr h6, ha]
    · simp [h6, mt hiff.mp h6]
  · have hn' : ¬ ∃ x ∈ (g • τ).1, x.tag.level = 0 := fun ⟨x, hx, hx0⟩ =>
      h0 ⟨g⁻¹ • x, mem_smul_face.mp hx, hx0⟩
    obtain ⟨z, hz⟩ := (orderComplex (PG G gs)).isRelLowerSet_faces hτ |>.1
    rw [midSign_of_level_two hτ h1 h0 hz, midSign_of_level_two hgτ hn hn' (smul_mem_smul_face hz)]
    rfl

/-- Two chains `σ ⊆ τ` with at least two elements have the same sign. -/
theorem midSign_eq_of_subset {σ τ : Finset (PG G gs)} (hτ : τ ∈ orderComplex (PG G gs))
    (hστ : σ ⊆ τ) (hc : 1 < σ.card) : midSign σ = midSign τ := by
  have hσ : σ ∈ orderComplex (PG G gs) :=
    ((orderComplex (PG G gs)).isRelLowerSet_faces hτ).2 hστ (Finset.card_pos.mp (by omega))
  by_cases h1 : ∃ y ∈ τ, y.tag.level = 1
  · obtain ⟨y, hy, hy1⟩ := h1
    rw [midSign_of_level_one hτ hy hy1]
    by_cases hyσ : y ∈ σ
    · exact midSign_of_level_one hσ hyσ hy1
    have hn : ¬ ∃ y ∈ σ, y.tag.level = 1 := fun ⟨y', hy', hy1'⟩ =>
      hyσ (eq_of_level_eq hτ (hστ hy') hy (hy1'.trans hy1.symm) ▸ hy')
    obtain ⟨x, hx, z, hz, hx0, hz2⟩ := exists_level_zero_two hσ hc hn
    have hxy := rel_of_level_lt hτ (hστ hx) hy (by rw [hx0, hy1]; decide)
    have hyz := rel_of_level_lt hτ hy (hστ hz) (by rw [hz2, hy1]; decide)
    rw [midSign_of_level_zero hσ hn hx hx0, sign_mid hxy hyz]
    have hiff : (∃ z ∈ σ, z.tag = .a6) ↔ z.tag = .a6 :=
      ⟨fun ⟨z', hz', h6⟩ => by
        rw [← eq_of_level_eq hσ hz' hz ((level_two_of_tag_a6 h6).trans hz2.symm)]
        exact h6, fun h6 => ⟨z, hz, h6⟩⟩
    by_cases h6 : z.tag = .a6
    · simp [h6, hiff.mpr h6]
    · simp [h6, mt hiff.mp h6]
  · have : σ = τ := Finset.eq_of_subset_of_card_le hστ ((card_le_two hτ h1).trans hc)
    rw [this]

/-- **The face poset of `Δ P_G` has cross-index at most `1`**: `xind F(Δ P_G) ≤ 1`. -/
theorem xind_face_le_one :
    xind G (Face (orderComplex (PG G gs)).toPreAbstractSimplicialComplex) ≤ 1 := by
  classical
  let v : Face (orderComplex (PG G gs)).toPreAbstractSimplicialComplex → Fin 2 := fun σ =>
    if σ.1.card ≤ 1 then 0 else 1
  have hv (g : G) (σ : Face (orderComplex (PG G gs)).toPreAbstractSimplicialComplex) :
      v (g • σ) = v σ := by
    change (if (σ.1.map _).card ≤ 1 then _ else _) = _
    rw [Finset.card_map]
  refine xind_le_of_map (n := 1)
    (GMap.ofSignVal (fun σ => midSign σ.1) v midSign_smul hv fun σ τ hστ => ?_)
  have hst : σ.1 ⊆ τ.1 := hστ
  have hσ1 : 1 ≤ σ.1.card := Finset.card_pos.mpr ((orderComplex (PG G gs)).isRelLowerSet_faces
    σ.2).1
  by_cases hc : σ.1.card ≤ 1
  · by_cases hc' : τ.1.card ≤ 1
    · have : σ = τ := Subtype.ext (Finset.eq_of_subset_of_card_le hst (by omega))
      exact .inl ⟨by rw [this], by rw [this]⟩
    · right
      have h1 : v σ = 0 := by simp [v, hc]
      have h2 : v τ = 1 := by simp [v, hc']
      rw [h1, h2]
      decide
  · have hc' : ¬ τ.1.card ≤ 1 := fun h => hc ((Finset.card_le_card hst).trans h)
    refine .inl ⟨midSign_eq_of_subset τ.2 hst (by omega), ?_⟩
    simp [v, hc, hc']

/-- **Lemma 3.5** of arXiv:2605.12909: `ind Δ P_G = 1` for `g_* ≠ e`. -/
theorem gIndex_orderComplex_eq_one (hgs : gs ≠ 1) :
    GIndex.gIndex G (orderComplex (PG G gs)).Realization = 1 := by
  have hup : GIndex.gIndex G (orderComplex (PG G gs)).Realization ≤ 1 :=
    (gIndex_le_xind_face (orderComplex (PG G gs))).trans (by exact_mod_cast xind_face_le_one)
  have : Nonempty (orderComplex (PG G gs)).Realization := ⟨(orderComplex _).vertex ⟨1, .a1⟩⟩
  have hne : GIndex.gIndex G (orderComplex (PG G gs)).Realization ≠ ⊥ := fun h =>
    not_isEmpty_of_nonempty (orderComplex (PG G gs)).Realization (GIndex.gIndex_eq_bot_iff.mp h)
      |>.elim
  have hnz : ¬ GIndex.gIndex G (orderComplex (PG G gs)).Realization ≤ 0 := fun h => by
    have := xind_le_zero_of_gIndex_orderComplex_le_zero h
    rw [xind_eq_two hgs] at this
    exact absurd this (by decide)
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp hne
  rw [← ha] at hup hnz ⊢
  have h1 : a ≤ 1 := by exact_mod_cast hup
  have h0 : ¬ a ≤ 0 := fun h => hnz (by exact_mod_cast h)
  have : a = 1 := le_antisymm h1 (Order.one_le_iff_ne_zero.mpr fun h => h0 h.le)
  rw [this]
  rfl

/-- `‖Δ P_G‖` is connected (for a finite `G`): every element is comparable with `(e, a_5)` or
`(e, a_6)`, and both lie above `(e, a_1)`. -/
theorem isConnBelow_one_orderComplex [Finite G] :
    TopologicalSpace.IsConnBelow 1 (orderComplex (PG G gs)).Realization := by
  classical
  have : Finite PGTag := Finite.of_injective (fun t : PGTag => match t with
    | .a1 => (0 : Fin 6) | .a2 => 1 | .a3 => 2 | .a4 => 3 | .a5 => 4 | .a6 => 5) fun a b h => by
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  have : Finite (PG G gs) := Finite.of_injective (fun x : PG G gs => (x.sign, x.tag)) fun x y h =>
    by
      rcases x with ⟨a, i⟩
      rcases y with ⟨b, j⟩
      simp only [Prod.mk.injEq] at h
      rw [h.1, h.2]
  have hrel (x y : PG G gs) (h : Rel gs x y) :
      VertexComponents.ofVertex (orderComplex (PG G gs)) x =
        VertexComponents.ofVertex (orderComplex (PG G gs)) y :=
    Quot.sound ((pair_mem_orderComplex_iff x y).mpr (.inl (.inr h)))
  have h5 : VertexComponents.ofVertex (orderComplex (PG G gs)) ⟨1, .a5⟩ =
      VertexComponents.ofVertex (orderComplex (PG G gs)) ⟨1, .a1⟩ :=
    (hrel ⟨1, .a1⟩ ⟨1, .a5⟩ trivial).symm
  have h6 : VertexComponents.ofVertex (orderComplex (PG G gs)) ⟨1, .a6⟩ =
      VertexComponents.ofVertex (orderComplex (PG G gs)) ⟨1, .a1⟩ :=
    (hrel ⟨1, .a1⟩ ⟨1, .a6⟩ trivial).symm
  have hall (x : PG G gs) : VertexComponents.ofVertex (orderComplex (PG G gs)) x =
      VertexComponents.ofVertex (orderComplex (PG G gs)) ⟨1, .a1⟩ := by
    rcases x with ⟨a, i⟩
    cases i
    · exact (hrel ⟨a, .a1⟩ ⟨1, .a5⟩ trivial).trans h5
    · exact (hrel ⟨a, .a2⟩ ⟨1, .a5⟩ trivial).trans h5
    · exact (hrel ⟨a, .a3⟩ ⟨1, .a5⟩ trivial).trans h5
    · exact (hrel ⟨a, .a4⟩ ⟨1, .a6⟩ trivial).trans h6
    · exact (hrel ⟨1, .a1⟩ ⟨a, .a5⟩ trivial).symm
    · exact (hrel ⟨1, .a1⟩ ⟨a, .a6⟩ trivial).symm
  exact isConnBelow_one_of_connected_graph (orderComplex (PG G gs))
    fun v w => (hall v).trans (hall w).symm

end PG

end TopComb.CrossIndexG
