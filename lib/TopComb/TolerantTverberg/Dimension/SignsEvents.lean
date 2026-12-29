module

public import TopComb.TolerantTverberg.Dimension.Signs
public import TopComb.TolerantTverberg.Dimension.SignsBinomial

/-!
# The variables of a candidate center

For a family `C` of type (B.3) with short part `C_{i₀}` and an outside vertex `v`, the balanced
extension by `v` has an intersection number that is a signed sum of the `z_U` over tuples of facets.
The terms are of two kinds, as in formula (B.6): the tuples of facets that contain the whole short
part do not depend on `v` (`shVars`, `shSum`), and those of the other tuples contain `v` (`outVars`,
`outSum`).

* `sum_extend_eq`: formula (B.6).
* `card_shVars`, `card_outVars`, `disjoint_shVars_outVars`, `disjoint_outVars`: the numbers
  `h = (s + 1)^{r - 1}` and `ℓ = s (s + 1)^{r - 1}` of variables, and their disjointness.
* `card_filter_mem_shVars_le`, `card_filter_mem_outVars_le`: how many families of type (B.3) use a
  given variable.

The numbering is that of arXiv:2612.30206.
-/

@[expose] public section

open Finset TopComb

open scoped Nat

namespace TopComb.TolerantTverberg.Dimension

variable {r N s b : ℕ}

/-- The families of type (B.3), with the short part at position `i₀`. -/
def IsShort (s : ℕ) (C : Fin r → Finset (Fin (N + 1))) (i₀ : Fin r) : Prop :=
  (Pairwise fun i j => Disjoint (C i) (C j)) ∧ #(C i₀) = s ∧ ∀ i ≠ i₀, #(C i) = s + 1

/-- The family `C` with the vertex `v` added to `C_{i₀}`. -/
def extend (C : Fin r → Finset (Fin (N + 1))) (i₀ : Fin r) (v : Fin (N + 1)) :
    Fin r → Finset (Fin (N + 1)) := Function.update C i₀ (insert v (C i₀))

/-- The tuple of facets that has the whole part `C_{i₀}` and the facets `C_i ∖ {w_i}` for
`i ≠ i₀`. -/
def shFacets (C : Fin r → Finset (Fin (N + 1))) (i₀ : Fin r) (w : Fin r → Fin (N + 1)) :
    Fin r → Finset (Fin (N + 1)) := Function.update (facets C w) i₀ (C i₀)

/-- The choices of `w_i ∈ C_i` for `i ≠ i₀`; the entry `w_{i₀}` is not used and is `0`. -/
def shIdx (C : Fin r → Finset (Fin (N + 1))) (i₀ : Fin r) : Finset (Fin r → Fin (N + 1)) :=
  Fintype.piFinset (Function.update C i₀ {0})

/-- The indices of the variables shared by all extensions of `C`. -/
def shVars (C : Fin r → Finset (Fin (N + 1))) (i₀ : Fin r) :
    Finset (Finset (Finset (Fin (N + 1)))) :=
  (shIdx C i₀).image fun w => univ.image (shFacets C i₀ w)

/-- The indices of the variables of the extension by `v` that are not shared. -/
def outVars (C : Fin r → Finset (Fin (N + 1))) (i₀ : Fin r) (v : Fin (N + 1)) :
    Finset (Finset (Finset (Fin (N + 1)))) :=
  (Fintype.piFinset C).image fun w => univ.image (facets (extend C i₀ v) w)

/-- The sign of a shared variable, up to a common sign that depends on `v`. -/
def shSign (ε : (Fin r → Finset (Fin (N + 1))) → ℤ) (C : Fin r → Finset (Fin (N + 1)))
    (i₀ : Fin r) (w : Fin r → Fin (N + 1)) : ℤ :=
  (∏ i ∈ univ.erase i₀, posSign (C i) (w i)) * ε (shFacets C i₀ w)

/-- The sum of the shared terms, up to a common sign that depends on `v`. -/
def shSum (ε : (Fin r → Finset (Fin (N + 1))) → ℤ) (C : Fin r → Finset (Fin (N + 1)))
    (i₀ : Fin r) (z : Finset (Finset (Fin (N + 1))) → Fin (2 * b) → Bool) : ℤ :=
  ∑ w ∈ shIdx C i₀, shSign ε C i₀ w * coinVal (z (univ.image (shFacets C i₀ w)))

/-- The sum of the terms with a facet that contains `v`. -/
def outSum (ε : (Fin r → Finset (Fin (N + 1))) → ℤ) (C : Fin r → Finset (Fin (N + 1)))
    (i₀ : Fin r) (v : Fin (N + 1)) (z : Finset (Finset (Fin (N + 1))) → Fin (2 * b) → Bool) : ℤ :=
  ∑ w ∈ Fintype.piFinset C, facetSign (extend C i₀ v) w * ε (facets (extend C i₀ v) w) *
    coinVal (z (univ.image (facets (extend C i₀ v) w)))

variable {C : Fin r → Finset (Fin (N + 1))} {i₀ : Fin r} {v : Fin (N + 1)}

/-- With `w_{i₀} = v`, the facets of the extension by `v` do not depend on `v`. -/
theorem facets_extend_update (hv : v ∉ C i₀) (w : Fin r → Fin (N + 1)) :
    facets (extend C i₀ v) (Function.update w i₀ v) = shFacets C i₀ w := by
  funext i
  by_cases hi : i = i₀
  · subst hi
    simp [facets, extend, shFacets, erase_insert hv]
  · simp [facets, extend, shFacets, hi]

/-- **Formula (B.6) of arXiv:2612.30206**: the terms of the extension by `v` are those that do not
contain `v` and those that contain `v`. -/
theorem sum_extend_eq (ε : (Fin r → Finset (Fin (N + 1))) → ℤ) (hv : v ∉ C i₀)
    (z : Finset (Finset (Fin (N + 1))) → Fin (2 * b) → Bool) :
    ∑ w ∈ Fintype.piFinset (extend C i₀ v), facetSign (extend C i₀ v) w *
        (ε (facets (extend C i₀ v) w) * coinVal (z (univ.image (facets (extend C i₀ v) w)))) =
      outSum ε C i₀ v z + posSign (extend C i₀ v i₀) v * shSum ε C i₀ z := by
  rw [show Fintype.piFinset (extend C i₀ v) = _ from piFinset_update_insert hv, sum_disjUnion,
    outSum, shSum, mul_sum]
  simp only [mul_assoc]
  congr 1
  refine sum_nbij' (fun w => Function.update w i₀ 0) (fun w => Function.update w i₀ v)
    (fun w hw => ?_) (fun w hw => ?_) (fun w hw => ?_) (fun w hw => ?_) fun w hw => ?_
  · rw [shIdx, Fintype.mem_piFinset] at *
    intro i
    by_cases hi : i = i₀
    · subst hi; simp
    · simpa [hi] using hw i
  · rw [shIdx] at hw
    rw [Fintype.mem_piFinset] at *
    intro i
    by_cases hi : i = i₀
    · subst hi; simp
    · simpa [hi] using hw i
  · have h0 := Fintype.mem_piFinset.1 hw i₀
    rw [Function.update_self, mem_singleton] at h0
    rw [Function.update_idem, ← h0, Function.update_eq_self]
  · rw [shIdx] at hw
    have h0 := Fintype.mem_piFinset.1 hw i₀
    rw [Function.update_self, mem_singleton] at h0
    rw [Function.update_idem, ← h0, Function.update_eq_self]
  · have h0 := Fintype.mem_piFinset.1 hw i₀
    rw [Function.update_self, mem_singleton] at h0
    have h1 : facets (extend C i₀ v) w = shFacets C i₀ (Function.update w i₀ 0) := by
      rw [← facets_extend_update hv, Function.update_idem]
      congr 1
      rw [← h0, Function.update_eq_self]
    have h2 : facetSign (extend C i₀ v) w = posSign (extend C i₀ v i₀) v *
        ∏ i ∈ univ.erase i₀, posSign (C i) (Function.update w i₀ 0 i) := by
      rw [facetSign, ← mul_prod_erase _ _ (mem_univ i₀), h0]
      congr 1
      refine prod_congr rfl fun i hi => ?_
      have hi := ne_of_mem_erase hi
      rw [Function.update_of_ne hi, extend, Function.update_of_ne hi]
    rw [h1, h2, shSign]
    ring

theorem shSign_eq_one_or {ε : (Fin r → Finset (Fin (N + 1))) → ℤ}
    (hε : ∀ U, ε U = 1 ∨ ε U = -1) (w : Fin r → Fin (N + 1)) :
    shSign ε C i₀ w = 1 ∨ shSign ε C i₀ w = -1 := by
  have h : ∀ S : Finset (Fin r), ∏ i ∈ S, posSign (C i) (w i) = 1 ∨
      ∏ i ∈ S, posSign (C i) (w i) = -1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      rw [prod_insert hi]
      rcases ih with h | h <;> rcases posSign_eq_one_or (C i) (w i) with h' | h' <;> simp [h, h']
  unfold shSign
  rcases h (univ.erase i₀) with h | h <;> rcases hε (shFacets C i₀ w) with h' | h' <;>
    simp [h, h']

/-! ### Disjointness and numbers of the variables -/

/-- Every member of a shared variable is contained in a part. -/
theorem subset_of_mem_shVars {U : Finset (Finset (Fin (N + 1)))} (hU : U ∈ shVars C i₀) :
    ∀ a ∈ U, ∃ i, a ⊆ C i := by
  obtain ⟨w, -, rfl⟩ := mem_image.1 hU
  intro a ha
  obtain ⟨i, -, rfl⟩ := mem_image.1 ha
  refine ⟨i, ?_⟩
  by_cases hi : i = i₀
  · subst hi; simp [shFacets]
  · rw [shFacets, Function.update_of_ne hi]
    exact erase_subset _ _

/-- The vertex `v` lies in a member of every variable in `outVars`. -/
theorem exists_mem_of_mem_outVars (hv : v ∉ C i₀) {U : Finset (Finset (Fin (N + 1)))}
    (hU : U ∈ outVars C i₀ v) : ∃ a ∈ U, v ∈ a := by
  obtain ⟨w, hw, rfl⟩ := mem_image.1 hU
  refine ⟨_, mem_image_of_mem _ (mem_univ i₀), ?_⟩
  rw [facets, extend, Function.update_self, mem_erase]
  exact ⟨fun h => hv (h ▸ Fintype.mem_piFinset.1 hw i₀), mem_insert_self _ _⟩

/-- The members of a variable in `outVars` contain only `v` and vertices of the parts. -/
theorem mem_of_mem_outVars {U : Finset (Finset (Fin (N + 1)))} (hU : U ∈ outVars C i₀ v) :
    ∀ a ∈ U, ∀ x ∈ a, x = v ∨ ∃ i, x ∈ C i := by
  obtain ⟨w, -, rfl⟩ := mem_image.1 hU
  intro a ha x hx
  obtain ⟨i, -, rfl⟩ := mem_image.1 ha
  have h := mem_of_mem_erase hx
  by_cases hi : i = i₀
  · subst hi
    rw [extend, Function.update_self, mem_insert] at h
    exact h.imp_right fun h => ⟨i, h⟩
  · rw [extend, Function.update_of_ne hi] at h
    exact Or.inr ⟨i, h⟩

theorem disjoint_shVars_outVars (hv : ∀ i, v ∉ C i) :
    Disjoint (shVars C i₀) (outVars C i₀ v) := by
  refine disjoint_left.2 fun U h h' => ?_
  obtain ⟨a, ha, hva⟩ := exists_mem_of_mem_outVars (hv i₀) h'
  obtain ⟨i, hi⟩ := subset_of_mem_shVars h a ha
  exact hv i (hi hva)

theorem disjoint_outVars {v' : Fin (N + 1)} (hv : ∀ i, v ∉ C i) (hvv' : v ≠ v') :
    Disjoint (outVars C i₀ v) (outVars C i₀ v') := by
  refine disjoint_left.2 fun U h h' => ?_
  obtain ⟨a, ha, hva⟩ := exists_mem_of_mem_outVars (hv i₀) h
  rcases mem_of_mem_outVars h' a ha v hva with h | ⟨i, hi⟩
  · exact hvv' h
  · exact hv i hi

theorem injOn_outVars (hs : 1 ≤ s) (hC : IsShort s C i₀) (hv : ∀ i, v ∉ C i) :
    Set.InjOn (fun w => univ.image (facets (extend C i₀ v) w))
      (Fintype.piFinset C : Set (Fin r → _)) := by
  have hA : IsTuple (s + 1) (extend C i₀ v) := isTuple_update_insert hC.1 hC.2.1 hC.2.2 hv
  refine (image_facets_injOn hA.2 fun i => by rw [hA.1 i]; omega).mono fun w hw => ?_
  rw [mem_coe] at *
  rw [extend, piFinset_update_insert (hv i₀), mem_disjUnion]
  exact Or.inl hw

theorem injOn_shVars (hs : 1 ≤ s) (hC : IsShort s C i₀) (hv : ∀ i, v ∉ C i) :
    Set.InjOn (fun w => univ.image (shFacets C i₀ w)) (shIdx C i₀ : Set (Fin r → _)) := by
  have hA : IsTuple (s + 1) (extend C i₀ v) := isTuple_update_insert hC.1 hC.2.1 hC.2.2 hv
  have hinj := image_facets_injOn hA.2 fun i => by rw [hA.1 i]; omega
  have hmem : ∀ w ∈ shIdx C i₀, Function.update w i₀ v ∈
      (Fintype.piFinset (extend C i₀ v) : Set (Fin r → _)) := by
    intro w hw
    rw [mem_coe, extend, piFinset_update_insert (hv i₀), mem_disjUnion]
    refine Or.inr (Fintype.mem_piFinset.2 fun i => ?_)
    by_cases hi : i = i₀
    · subst hi; simp
    · simpa [hi] using Fintype.mem_piFinset.1 hw i
  intro w hw w' hw' h
  have h1 := hinj (hmem w hw) (hmem w' hw') (by
    simpa only [facets_extend_update (hv i₀)] using h)
  have h2 : ∀ w ∈ shIdx C i₀, w i₀ = 0 := fun w hw => by
    simpa using Fintype.mem_piFinset.1 hw i₀
  funext i
  by_cases hi : i = i₀
  · subst hi; rw [h2 w hw, h2 w' hw']
  · simpa [hi] using congrFun h1 i

theorem card_outVars (hs : 1 ≤ s) (hC : IsShort s C i₀) (hv : ∀ i, v ∉ C i) :
    #(outVars C i₀ v) = s * (s + 1) ^ (r - 1) := by
  rw [outVars, card_image_of_injOn (injOn_outVars hs hC hv), card_piFinset_of_type hC.2.1 hC.2.2]

theorem card_shVars (hs : 1 ≤ s) (hC : IsShort s C i₀) (hv : ∀ i, v ∉ C i) :
    #(shVars C i₀) = (s + 1) ^ (r - 1) := by
  rw [shVars, card_image_of_injOn (injOn_shVars hs hC hv), shIdx,
    card_piFinset_of_type (i₀ := i₀) (a := 1) (b := s + 1) (by simp) fun i hi => by
      rw [Function.update_of_ne hi, hC.2.2 i hi], one_mul]

/-- A signed sum over distinct variables as a sum over the set of these variables. -/
theorem exists_sign_image {κ I : Type*} [DecidableEq I] (W : Finset κ) (u : κ → I)
    (hu : Set.InjOn u W) (σ : κ → ℤ) (hσ : ∀ w ∈ W, σ w = 1 ∨ σ w = -1) :
    ∃ σ' : I → ℤ, (∀ i ∈ W.image u, σ' i = 1 ∨ σ' i = -1) ∧
      ∀ F : I → ℤ, ∑ w ∈ W, σ w * F (u w) = ∑ i ∈ W.image u, σ' i * F i := by
  classical
  let σ' : I → ℤ := fun i => if h : ∃ w ∈ W, u w = i then σ h.choose else 1
  have h1 : ∀ w ∈ W, σ' (u w) = σ w := by
    intro w hw
    have h : ∃ w' ∈ W, u w' = u w := ⟨w, hw, rfl⟩
    simp only [σ', dite_eq_left h]
    exact congrArg σ (hu h.choose_spec.1 hw h.choose_spec.2)
  refine ⟨σ', fun i hi => ?_, fun F => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := mem_image.1 hi
    rw [h1 w hw]
    exact hσ w hw
  · rw [sum_image hu]
    exact sum_congr rfl fun w hw => by rw [h1 w hw]

/-! ### How many families use a variable -/

open scoped Classical in
/-- The orderings of a set `U` of `r` facets. -/
noncomputable def orderings (r s : ℕ) (U : Finset (Finset (Fin (N + 1)))) :
    Finset (Fin r → Finset (Fin (N + 1))) :=
  {e | Function.Injective e ∧ univ.image e = U ∧ ∀ i, #(e i) = s}

theorem card_orderings_le (U : Finset (Finset (Fin (N + 1)))) : #(orderings r s U) ≤ r ! := by
  classical
  rcases (orderings r s U).eq_empty_or_nonempty with h | ⟨e₀, he₀⟩
  · simp [h]
  have hU : #U = r := by
    obtain ⟨h1, h2, -⟩ := (mem_filter.1 he₀).2
    rw [← h2, card_image_of_injective _ h1, card_univ, Fintype.card_fin]
  have h1 : Fintype.card (Fin r ↪ U) = r ! := by
    rw [Fintype.card_embedding_eq, Fintype.card_coe, hU, Fintype.card_fin, Nat.descFactorial_self]
  rw [← h1, ← card_univ]
  have hmem : ∀ e ∈ orderings r s U, ∀ i, e i ∈ U := fun e he i => by
    rw [← (mem_filter.1 he).2.2.1]
    exact mem_image_of_mem _ (mem_univ i)
  refine card_le_card_of_injOn
    (fun e => if h : e ∈ orderings r s U then
      ⟨fun i => ⟨e i, hmem e h i⟩, fun i j hij => (mem_filter.1 h).2.1 (Subtype.ext_iff.1 hij)⟩
      else ⟨fun i => ⟨_, hmem e₀ he₀ i⟩,
        fun i j hij => (mem_filter.1 he₀).2.1 (Subtype.ext_iff.1 hij)⟩)
    (fun _ _ => mem_coe.2 (mem_univ _)) fun e he e' he' h => ?_
  rw [mem_coe] at he he'
  simp only [dite_eq_left he, dite_eq_left he'] at h
  funext i
  exact Subtype.ext_iff.1 (congrFun (congrArg DFunLike.coe h) i)

/-- Pairwise disjoint nonempty sets are distinct. -/
theorem injective_of_disjoint {e : Fin r → Finset (Fin (N + 1))} (hs : 1 ≤ s)
    (hd : Pairwise fun i j => Disjoint (e i) (e j)) (hc : ∀ i, #(e i) = s) :
    Function.Injective e := by
  intro i j hij
  by_contra h
  have h1 := hd h
  simp only [hij, disjoint_self, bot_eq_empty] at h1
  have := hc j
  rw [h1, card_empty] at this
  omega

theorem facets_mem_orderings (hs : 1 ≤ s) (hC : IsShort s C i₀) (hv : ∀ i, v ∉ C i)
    {w : Fin r → Fin (N + 1)} (hw : w ∈ Fintype.piFinset (extend C i₀ v)) :
    facets (extend C i₀ v) w ∈ orderings r s (univ.image (facets (extend C i₀ v) w)) := by
  have hA : IsTuple (s + 1) (extend C i₀ v) := isTuple_update_insert hC.1 hC.2.1 hC.2.2 hv
  have hc : ∀ i, #(facets (extend C i₀ v) w i) = s := fun i => by
    rw [facets, card_erase_of_mem (Fintype.mem_piFinset.1 hw i), hA.1 i, Nat.add_sub_cancel]
  refine mem_filter.2 ⟨mem_univ _, injective_of_disjoint hs (fun i j hij => ?_) hc, rfl, hc⟩
  exact (hA.2 hij).mono (erase_subset _ _) (erase_subset _ _)

open scoped Classical in
/-- A variable is shared for at most `r · r! · n^{r - 1}` families of type (B.3) with `n`
vertices. -/
theorem card_filter_mem_shVars_le (hs : 1 ≤ s) (hn : r * (s + 1) ≤ N + 1)
    (U : Finset (Finset (Fin (N + 1)))) :
    #{c : Fin r × (Fin r → Finset (Fin (N + 1))) | IsShort s c.2 c.1 ∧ U ∈ shVars c.2 c.1} ≤
      r * (r ! * (N + 1) ^ (r - 1)) := by
  have hsub : ({c : Fin r × (Fin r → Finset (Fin (N + 1))) |
      IsShort s c.2 c.1 ∧ U ∈ shVars c.2 c.1} : Finset _) ⊆
      (univ : Finset (Fin r)).biUnion fun i₀ =>
        (orderings r s U ×ˢ Fintype.piFinset (Function.update (fun _ => univ) i₀ {0})).image
          fun a => (i₀, Function.update (fun i => insert (a.2 i) (a.1 i)) i₀ (a.1 i₀)) := by
    rintro ⟨i₀, C⟩ hc
    obtain ⟨hC, hU⟩ := (mem_filter.1 hc).2
    dsimp only at hC hU
    obtain ⟨v, hv⟩ : ∃ v, ∀ i, v ∉ C i := by
      by_contra! hcon
      have h1 : (univ : Finset (Fin (N + 1))) ⊆ univ.biUnion C := fun v _ => by
        obtain ⟨i, hi⟩ := hcon v
        exact mem_biUnion.2 ⟨i, mem_univ _, hi⟩
      have h2 := (card_le_card h1).trans card_biUnion_le
      rw [card_univ, Fintype.card_fin, ← add_sum_erase _ _ (mem_univ i₀), hC.2.1,
        sum_congr rfl fun i hi => hC.2.2 i (ne_of_mem_erase hi), sum_const,
        card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul] at h2
      have hr : 1 ≤ r := i₀.pos
      obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
      rw [Nat.add_sub_cancel] at h2
      linarith
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hU
    refine mem_biUnion.2 ⟨i₀, mem_univ _, mem_image.2 ⟨(shFacets C i₀ w, w), ?_, ?_⟩⟩
    · refine mem_product.2 ⟨?_, ?_⟩
      · dsimp only
        rw [← facets_extend_update (hv i₀)]
        refine facets_mem_orderings hs hC hv (Fintype.mem_piFinset.2 fun i => ?_)
        by_cases hi : i = i₀
        · subst hi; simp [extend]
        · simpa [hi, extend] using Fintype.mem_piFinset.1 hw i
      · refine Fintype.mem_piFinset.2 fun i => ?_
        by_cases hi : i = i₀
        · subst hi; simpa using Fintype.mem_piFinset.1 hw i
        · simp [hi]
    · refine Prod.ext rfl ?_
      funext i
      dsimp only
      by_cases hi : i = i₀
      · subst hi; simp [shFacets]
      · have := Fintype.mem_piFinset.1 hw i
        rw [Function.update_of_ne hi] at this
        rw [Function.update_of_ne hi, shFacets, Function.update_of_ne hi, facets,
          insert_erase this]
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_card_nsmul _ _ (r ! * (N + 1) ^ (r - 1)) fun i₀ _ => ?_).trans (by simp)
  refine card_image_le.trans ?_
  rw [card_product, card_piFinset_of_type (i₀ := i₀) (a := 1) (b := N + 1) (by simp)
    fun i hi => by simp [hi], one_mul]
  exact Nat.mul_le_mul_right _ (card_orderings_le U)

open scoped Classical in
/-- A variable is used by an extension of at most `r · r! · s n^r` families of type (B.3) with `n`
vertices and not shared there. -/
theorem card_filter_mem_outVars_le (hs : 1 ≤ s) (U : Finset (Finset (Fin (N + 1)))) :
    #{c : Fin r × (Fin r → Finset (Fin (N + 1))) | IsShort s c.2 c.1 ∧
      ∃ v, (∀ i, v ∉ c.2 i) ∧ U ∈ outVars c.2 c.1 v} ≤ r * (r ! * ((N + 1) ^ r * s)) := by
  have hsub : ({c : Fin r × (Fin r → Finset (Fin (N + 1))) | IsShort s c.2 c.1 ∧
      ∃ v, (∀ i, v ∉ c.2 i) ∧ U ∈ outVars c.2 c.1 v} : Finset _) ⊆
      (univ : Finset (Fin r)).biUnion fun i₀ => (orderings r s U).biUnion fun e =>
        ((univ : Finset (Fin r → Fin (N + 1))) ×ˢ e i₀).image fun a =>
          (i₀, Function.update (fun i => insert (a.1 i) (e i)) i₀
            (insert (a.1 i₀) ((e i₀).erase a.2))) := by
    rintro ⟨i₀, C⟩ hc
    obtain ⟨hC, v, hv, hU⟩ := (mem_filter.1 hc).2
    dsimp only at hC hU hv
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hU
    have hwi := Fintype.mem_piFinset.1 hw
    have hwv : w i₀ ≠ v := fun h => hv i₀ (h ▸ hwi i₀)
    refine mem_biUnion.2 ⟨i₀, mem_univ _, mem_biUnion.2 ⟨facets (extend C i₀ v) w, ?_,
      mem_image.2 ⟨(w, v), ?_, ?_⟩⟩⟩
    · refine facets_mem_orderings hs hC hv ?_
      rw [extend, piFinset_update_insert (hv i₀), mem_disjUnion]
      exact Or.inl hw
    · refine mem_product.2 ⟨mem_univ _, ?_⟩
      simp only [facets, extend, Function.update_self, mem_erase]
      exact ⟨hwv.symm, mem_insert_self _ _⟩
    · refine Prod.ext rfl ?_
      funext i
      dsimp only
      by_cases hi : i = i₀
      · subst hi
        rw [Function.update_self, facets, extend, Function.update_self, erase_right_comm,
          erase_insert (hv i), insert_erase (hwi i)]
      · rw [Function.update_of_ne hi, facets, extend, Function.update_of_ne hi,
          insert_erase (hwi i)]
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_card_nsmul _ _ (r ! * ((N + 1) ^ r * s)) fun i₀ _ => ?_).trans (by simp)
  refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ ((N + 1) ^ r * s) fun e he => ?_).trans ?_)
  · refine card_image_le.trans ?_
    rw [card_product, (mem_filter.1 he).2.2.2 i₀]
    simp
  · rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_orderings_le U)

end TopComb.TolerantTverberg.Dimension
