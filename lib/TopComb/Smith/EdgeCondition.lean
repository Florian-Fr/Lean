module

public import TopComb.Smith.GComplex

@[expose] public section

/-!
# The edge condition

Bredon, *Introduction to Compact Transformation Groups*, Exercise III.5 (p. 167). For a simplicial
`G`-complex `K`, the *edge condition* (`Smith.EdgeCondition`) asks: whenever `(u, v)` and
`(g u, v)` are edges of `K`, then `g u = u` or `g v = v`. Edges are pairs of vertices lying in a
common face, `u = v` allowed (as the book's `(v, v)` on p. 116 and Spanier's edges).

* The edge condition implies regularity (`Smith.isRegularAction_of_edgeCondition`).
* Not conversely (`Smith.exists_isRegularAction_not_edgeCondition`): the cyclic group of order
  `6` acts regularly on the complete bipartite graph with parts `ℤ/2` and `ℤ/3` (translations on
  each part), and a generator `g` moves both ends of the edges `(u, v)` and `(g u, v)`.
* If the action on `K` satisfies (A), the action on the barycentric subdivision satisfies the edge
  condition (`Smith.edgeCondition_barycentricSubdivision`); hence the action on the second
  barycentric subdivision always does (`Smith.edgeCondition_sd_sd`).
-/

noncomputable section

open Finset TauCeti TauCeti.SetLike AbstractSimplicialComplex

namespace TopComb.Smith

variable {V : Type*}

section Definition

variable (K : AbstractSimplicialComplex V) (G : Type*) [Group G] [MulAction G V]

/-- **The edge condition** of Bredon, Exercise III.5 (p. 167): whenever `(u, v)` and `(g u, v)`
are edges of `K` (pairs of vertices lying in a common face), then `g u = u` or `g v = v`. -/
def EdgeCondition : Prop :=
  ∀ (g : G) (u v : V), (∃ s ∈ K, u ∈ s ∧ v ∈ s) → (∃ t ∈ K, g • u ∈ t ∧ v ∈ t) →
    g • u = u ∨ g • v = v

end Definition

section Regular

variable {K : AbstractSimplicialComplex V} {G : Type*} [Group G] [MulAction G V]
  [K.IsSimplicialAction G]

/-- The induction behind `Smith.isRegularAction_of_edgeCondition`: (B) for every subset of a
face `s₀`. -/
private theorem conditionB_aux (hE : EdgeCondition K G) (H : Subgroup G) {s₀ t : Finset V}
    (hs₀ : s₀ ∈ K) (ht : t ∈ K) (f : V → H) (hf : ∀ v ∈ s₀, (f v : G) • v ∈ t) :
    ∀ s : Finset V, s ⊆ s₀ → ∃ h : H, ∀ v ∈ s, (h : G) • v = (f v : G) • v := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨1, fun v hv => absurd hv (Finset.notMem_empty v)⟩
  | insert a s ha ih =>
    intro hsub
    obtain ⟨h, hh⟩ := ih ((Finset.subset_insert a s).trans hsub)
    have ha₀ : a ∈ s₀ := hsub (Finset.mem_insert_self a s)
    -- `g' = h⁻¹ f(a)` moves `a` into the face `h⁻¹ t`, which also contains `s`
    set g' : G := (h : G)⁻¹ * (f a : G) with hg'
    have ht' := IsSimplicialAction.smul_mem (K := K) ((h : G)⁻¹) ht
    have hmem : ∀ x : V, (h : G) • x ∈ t → x ∈ t.map ⟨(((h : G)⁻¹) • ·), MulAction.injective _⟩ :=
      fun x hx => Finset.mem_map.mpr ⟨(h : G) • x, hx, inv_smul_smul _ _⟩
    have hg'a : g' • a ∈ t.map ⟨(((h : G)⁻¹) • ·), MulAction.injective _⟩ :=
      hmem _ (by rw [hg', mul_smul, smul_inv_smul]; exact hf a ha₀)
    by_cases hfix : g' • a = a
    · refine ⟨h, fun v hv => ?_⟩
      rcases Finset.mem_insert.mp hv with hva | hv
      · have : (f a : G) = (h : G) * g' := by rw [hg', mul_inv_cancel_left]
        rw [hva, this, mul_smul, hfix]
      · exact hh v hv
    · -- every `v ∈ s` is fixed by `g'`, by the edge condition for `(a, v)` and `(g' a, v)`
      have hfixs : ∀ v ∈ s, g' • v = v := fun v hv => by
        have hv₀ : v ∈ s₀ := hsub (Finset.mem_insert_of_mem hv)
        have hvt : v ∈ t.map ⟨(((h : G)⁻¹) • ·), MulAction.injective _⟩ :=
          hmem v (by rw [hh v hv]; exact hf v hv₀)
        exact (hE g' a v ⟨s₀, hs₀, ha₀, hv₀⟩ ⟨_, ht', hg'a, hvt⟩).resolve_left hfix
      refine ⟨f a, fun v hv => ?_⟩
      rcases Finset.mem_insert.mp hv with hva | hv
      · rw [hva]
      · have : (f a : G) = (h : G) * g' := by rw [hg', mul_inv_cancel_left]
        rw [this, mul_smul, hfixs v hv, hh v hv]

/-- **Exercise III.5, first part** (Bredon, p. 167): the edge condition implies regularity. -/
theorem isRegularAction_of_edgeCondition (hE : EdgeCondition K G) : IsRegularAction K G where
  conditionB H _ hs _ ht f hf := conditionB_aux hE H hs ht f hf _ subset_rfl

end Regular

section Subdivision

variable {K : AbstractSimplicialComplex V} {G : Type*} [Group G] [MulAction G V]
  [K.IsSimplicialAction G]

/-- **Exercise III.5, last part** (Bredon, p. 167), for one subdivision: if the action on `K`
satisfies (A), the induced action on the barycentric subdivision satisfies the edge condition. -/
theorem edgeCondition_barycentricSubdivision (hA : ConditionA K G) :
    letI := faceMulAction K G
    EdgeCondition K.barycentricSubdivision G := by
  let _ := faceMulAction K G
  intro g u v ⟨s, hs, hus, hvs⟩ ⟨t, ht, hut, hvt⟩
  have hcard : (g • u).1.card = u.1.card := Finset.card_map _
  -- `x ∈ u ∩ g u` with `u` a face: `g` fixes `x` by (A)
  have hAu : ∀ x ∈ u.1, ∀ y ∈ u.1, g • y = x → g • x = x := fun x hx y hy hyx =>
    hA g u.2 x hx ⟨y, hy, hyx⟩
  rcases TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
      hs hus hvs with huv | hvu <;>
    rcases TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
      ht hut hvt with hguv | hvgu
  · -- `u ⊆ v` and `g u ⊆ v`: `g` fixes `g x` for `x ∈ u` by (A) on `v`, hence fixes `u`
    left
    apply Subtype.ext
    change u.1.map ⟨(g • ·), MulAction.injective g⟩ = u.1
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (Finset.card_map _).ge
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    have hgy : g • (g • y) = g • y :=
      hA g v.2 (g • y) (hguv (Finset.mem_map_of_mem _ hy)) ⟨y, huv hy, rfl⟩
    change g • y ∈ u.1
    rw [MulAction.injective g hgy]
    exact hy
  · -- `u ⊆ v ⊆ g u`: equal cardinalities
    left
    exact Subtype.ext (Finset.eq_of_subset_of_card_le (huv.trans hvgu) hcard.le).symm
  · -- `g u ⊆ v ⊆ u`: equal cardinalities
    left
    exact Subtype.ext (Finset.eq_of_subset_of_card_le (hguv.trans hvu) hcard.ge)
  · -- `v ⊆ u ∩ g u`: `g` fixes `v` pointwise by (A) on `u`
    right
    apply Subtype.ext
    change v.1.map ⟨(g • ·), MulAction.injective g⟩ = v.1
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (Finset.card_map _).ge
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨w, hw, hwy⟩ := Finset.mem_map.mp (hvgu hy)
    change g • y ∈ v.1
    rw [hAu y (hvu hy) w hw hwy]
    exact hy

/-- **Exercise III.5, last part** (Bredon, p. 167): the edge condition always holds for the
action on the second barycentric subdivision. -/
theorem edgeCondition_sd_sd :
    letI := faceMulAction K G
    haveI : K.barycentricSubdivision.IsSimplicialAction G :=
      IsSimplicialAction.barycentricSubdivision
    letI := faceMulAction K.barycentricSubdivision G
    EdgeCondition K.barycentricSubdivision.barycentricSubdivision G := by
  let _ := faceMulAction K G
  have : K.barycentricSubdivision.IsSimplicialAction G :=
    IsSimplicialAction.barycentricSubdivision
  let _ := faceMulAction K.barycentricSubdivision G
  exact edgeCondition_barycentricSubdivision conditionA_barycentricSubdivision

end Subdivision

section Example

/-- The action of the cyclic group of order `6` on `ℤ/2 ⊔ ℤ/3` by translations on each part, for
the example of `Smith.exists_isRegularAction_not_edgeCondition`. -/
@[instance_reducible]
def edgeExampleAction : MulAction (Multiplicative (ZMod 6)) (ZMod 2 ⊕ ZMod 3) where
  smul g := Sum.map (· + ZMod.castHom (by norm_num : 2 ∣ 6) (ZMod 2) (Multiplicative.toAdd g))
    (· + ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3) (Multiplicative.toAdd g))
  one_smul x := by
    rcases x with a | b
    · change Sum.inl (a + ZMod.castHom _ (ZMod 2) 0) = Sum.inl a
      rw [map_zero, add_zero]
    · change Sum.inr (b + ZMod.castHom _ (ZMod 3) 0) = Sum.inr b
      rw [map_zero, add_zero]
  mul_smul g h x := by
    rcases x with a | b
    · change Sum.inl (a + ZMod.castHom _ (ZMod 2) (Multiplicative.toAdd g + Multiplicative.toAdd h))
        = Sum.inl (a + ZMod.castHom _ (ZMod 2) (Multiplicative.toAdd h) +
          ZMod.castHom _ (ZMod 2) (Multiplicative.toAdd g))
      rw [map_add, add_comm (ZMod.castHom _ (ZMod 2) _), add_assoc]
    · change Sum.inr (b + ZMod.castHom _ (ZMod 3) (Multiplicative.toAdd g + Multiplicative.toAdd h))
        = Sum.inr (b + ZMod.castHom _ (ZMod 3) (Multiplicative.toAdd h) +
          ZMod.castHom _ (ZMod 3) (Multiplicative.toAdd g))
      rw [map_add, add_comm (ZMod.castHom _ (ZMod 3) _), add_assoc]

/-- The complete bipartite graph with parts `ℤ/2` and `ℤ/3`, as a simplicial complex: its faces
are the vertices and the edges `{inl a, inr b}`. -/
def edgeExampleComplex : AbstractSimplicialComplex (ZMod 2 ⊕ ZMod 3) :=
  TauCeti.AbstractSimplicialComplex.ofGenerators
    {s | ∃ a b, s = {Sum.inl a, Sum.inr b}} fun v => by
      rcases v with a | b
      · exact ⟨{Sum.inl a, Sum.inr 0}, ⟨a, 0, rfl⟩, by simp⟩
      · exact ⟨{Sum.inl 0, Sum.inr b}, ⟨0, b, rfl⟩, by simp⟩

theorem mem_edgeExampleComplex {s : Finset (ZMod 2 ⊕ ZMod 3)} :
    s ∈ edgeExampleComplex ↔ s.Nonempty ∧ ∃ a b, s ⊆ {Sum.inl a, Sum.inr b} := by
  rw [edgeExampleComplex, TauCeti.AbstractSimplicialComplex.mem_ofGenerators]
  constructor
  · rintro ⟨hs, _, ⟨a, b, rfl⟩, hsub⟩
    exact ⟨hs, a, b, hsub⟩
  · rintro ⟨hs, a, b, hsub⟩
    exact ⟨hs, _, ⟨a, b, rfl⟩, hsub⟩

private theorem three_smul_zmod_two (x : ZMod 2) : 3 • x = x := by
  revert x; decide

private theorem four_smul_zmod_two (x : ZMod 2) : 4 • x = 0 := by
  revert x; decide

private theorem three_smul_zmod_three (x : ZMod 3) : 3 • x = 0 := by
  revert x; decide

private theorem four_smul_zmod_three (x : ZMod 3) : 4 • x = x := by
  revert x; decide

/-- **Exercise III.5, "not conversely"** (Bredon, p. 167): a regular action that does not satisfy
the edge condition. The cyclic group `ℤ/6` acts on the complete bipartite graph with parts `ℤ/2`
and `ℤ/3` by translations; condition (B) holds for every subgroup because `h = 3 k₁ + 4 k₂` moves
the two ends of an edge as `k₁` and `k₂` do; the generator moves both ends of the edges
`(inl 0, inr 0)` and `(inl 1, inr 0)`. -/
theorem exists_isRegularAction_not_edgeCondition :
    ∃ (V G : Type) (_ : Group G) (_ : MulAction G V) (K : AbstractSimplicialComplex V),
      Finite V ∧ Finite G ∧ IsRegularAction K G ∧ ¬ EdgeCondition K G := by
  let _ := edgeExampleAction
  have hl : ∀ (g : Multiplicative (ZMod 6)) (a : ZMod 2), g • (Sum.inl a : ZMod 2 ⊕ ZMod 3) =
      Sum.inl (a + ZMod.castHom (by norm_num : 2 ∣ 6) (ZMod 2) (Multiplicative.toAdd g)) :=
    fun _ _ => rfl
  have hr : ∀ (g : Multiplicative (ZMod 6)) (b : ZMod 3), g • (Sum.inr b : ZMod 2 ⊕ ZMod 3) =
      Sum.inr (b + ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3) (Multiplicative.toAdd g)) :=
    fun _ _ => rfl
  have hsimp : edgeExampleComplex.IsSimplicialAction (Multiplicative (ZMod 6)) := by
    refine ⟨fun g s hs => ?_⟩
    obtain ⟨hne, a, b, hsub⟩ := mem_edgeExampleComplex.mp hs
    refine mem_edgeExampleComplex.mpr ⟨hne.map,
      a + ZMod.castHom (by norm_num : 2 ∣ 6) (ZMod 2) (Multiplicative.toAdd g),
      b + ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3) (Multiplicative.toAdd g), fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    rcases Finset.mem_insert.mp (hsub hy) with rfl | hy'
    · exact Finset.mem_insert.mpr (Or.inl (hl g a))
    · rw [Finset.mem_singleton.mp hy']
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (hr g b)))
  refine ⟨_, _, _, _, edgeExampleComplex, inferInstance, inferInstance,
    { toIsSimplicialAction := hsimp, conditionB := fun H s hs t _ f _ => ?_ }, fun hE => ?_⟩
  · obtain ⟨_, a, b, hsub⟩ := mem_edgeExampleComplex.mp hs
    refine ⟨f (Sum.inl a) ^ 3 * f (Sum.inr b) ^ 4, fun v hv => ?_⟩
    rcases Finset.mem_insert.mp (hsub hv) with rfl | hv'
    · rw [hl, hl, Subgroup.coe_mul, Subgroup.coe_pow, Subgroup.coe_pow, toAdd_mul, toAdd_pow,
        toAdd_pow, map_add, map_nsmul, map_nsmul, three_smul_zmod_two, four_smul_zmod_two,
        add_zero]
    · rw [Finset.mem_singleton.mp hv', hr, hr, Subgroup.coe_mul, Subgroup.coe_pow,
        Subgroup.coe_pow, toAdd_mul, toAdd_pow, toAdd_pow, map_add, map_nsmul, map_nsmul,
        three_smul_zmod_three, four_smul_zmod_three, zero_add]
  · have hface : ∀ a b, ∃ s ∈ edgeExampleComplex, (Sum.inl a : ZMod 2 ⊕ ZMod 3) ∈ s ∧
        (Sum.inr b : ZMod 2 ⊕ ZMod 3) ∈ s := fun a b =>
      ⟨{Sum.inl a, Sum.inr b}, mem_edgeExampleComplex.mpr ⟨⟨_, Finset.mem_insert_self _ _⟩, a, b,
        subset_rfl⟩, by simp, by simp⟩
    rcases hE (Multiplicative.ofAdd 1) (Sum.inl 0) (Sum.inr 0) (hface 0 0)
        (by rw [hl]; exact hface _ 0) with h | h
    · rw [hl] at h
      exact absurd (Sum.inl_injective h) (by decide)
    · rw [hr] at h
      exact absurd (Sum.inr_injective h) (by decide)

end Example

end TopComb.Smith
