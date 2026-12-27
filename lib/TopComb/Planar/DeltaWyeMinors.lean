module

public import TopComb.Planar.DeltaWye

@[expose] public section

/-!
# Delta-Wye transformations of minors

Let `H` be a minor of `G`, and let `G'` arise from `G` by a transformation. Then `H` is a minor of
`G'`, or a transformation of the same kind of `H` gives a minor of `G'`:

* `TopComb.IsMinorOf.eliminateVertex`: for the elimination of a vertex of `G` (series reduction,
  Y-to-Δ transformation). The eliminated vertex of `H` has at most as many neighbours.
* `TopComb.IsMinorOf.deltaToWye`: for the Δ-to-Y transformation of a triangle.
* `TopComb.IsMinorOf.simpleDeltaToWye`: the same with the simple Δ-to-Y transformation of `H`.

No planarity or connectivity is needed. These are the steps of the proof of Lemma 4.4 of
G. M. Ziegler, *Lectures on Polytopes*, written for simple graphs and branch sets. There the case of
the Y-to-Δ transformation is reduced to the other one by plane duality; here it is treated directly.
-/

open Set

namespace TopComb

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A set of vertices with at least one vertex different from `v` stays connected if `v` is
eliminated. -/
theorem connected_induce_eliminateVertex {v : V} {B : Set V} (hB : (G.induce B).Connected)
    (hv : ∃ x ∈ B, x ≠ v) : ((eliminateVertex G v).induce (Subtype.val ⁻¹' B)).Connected := by
  obtain ⟨z, hz, hzv⟩ := hv
  refine connected_induce_iff.2 ⟨⟨⟨z, hzv⟩, hz⟩, fun x hx S hxS hS => ?_⟩
  -- `v` is added to the set `S` if it has a neighbour in `S`
  let T : Set V := {y | (∃ hy : y ≠ v, (⟨y, hy⟩ : {x // x ≠ v}) ∈ S) ∨
    (y = v ∧ ∃ u : {x // x ≠ v}, u.1 ∈ B ∧ u ∈ S ∧ G.Adj v u)}
  have hT : B ⊆ T := by
    refine (connected_induce_iff.1 hB).2 x hx T (Or.inl ⟨x.2, hxS⟩) fun a ha haT b hb hab => ?_
    rcases haT with ⟨hav, haS⟩ | ⟨rfl, u, huB, huS, hu⟩
    · by_cases hbv : b = v
      · exact Or.inr ⟨hbv, ⟨a, hav⟩, ha, haS, hbv ▸ hab.symm⟩
      · exact Or.inl ⟨hbv, hS _ ha haS _ hb ⟨hab.ne, Or.inl hab⟩⟩
    · refine Or.inl ⟨hab.ne', ?_⟩
      by_cases hbu : u.1 = b
      · subst hbu
        exact huS
      · exact hS _ huB huS _ hb ⟨hbu, Or.inr ⟨hu, hab⟩⟩
  intro y hy
  rcases hT hy with ⟨_, h⟩ | ⟨h, -⟩
  exacts [h, (y.2 h).elim]

/-- **Minors and the elimination of a vertex.** Let `H` be a minor of `G`, and let the vertex `v` of
`G` be eliminated. Then `H` is a minor of the resulting graph, or `H` has a vertex `w` with at most
as many neighbours as `v` whose elimination gives a minor of the resulting graph. -/
theorem IsMinorOf.eliminateVertex (h : IsMinorOf H G) (v : V) :
    IsMinorOf H (eliminateVertex G v) ∨ ∃ w,
      (H.neighborSet w).encard ≤ (G.neighborSet v).encard ∧
        IsMinorOf (TopComb.eliminateVertex H w) (TopComb.eliminateVertex G v) := by
  obtain ⟨B, hBc, hBd, hBe⟩ := h
  have hB {w w' : W} {x : V} (hx : x ∈ B w) (hx' : x ∈ B w') : w = w' := by
    by_contra hw
    exact disjoint_left.1 (hBd hw) hx hx'
  by_cases hv : ∃ w, B w = {v}
  · -- `v` is a branch set
    obtain ⟨w, hw⟩ := hv
    refine Or.inr ⟨w, ?_, fun x => Subtype.val ⁻¹' B x.1, fun x => ?_, fun x y hxy =>
      (hBd fun h => hxy (Subtype.ext h)).preimage _, ?_⟩
    · have key (x : W) : ∃ y, H.Adj w x → y ∈ B x ∧ G.Adj v y := by
        by_cases hx : H.Adj w x
        · obtain ⟨p, hp, q, hq, hpq⟩ := hBe w x hx
          rw [hw] at hp
          exact ⟨q, fun _ => ⟨hq, hp ▸ hpq⟩⟩
        · exact ⟨v, fun h => (hx h).elim⟩
      choose f hf using key
      exact encard_le_encard_of_injOn (f := f) (fun x hx => (hf x hx).2)
        fun x hx y hy hxy => hB (hf x hx).1 (hxy ▸ (hf y hy).1)
    · obtain ⟨y, hy⟩ := (connected_induce_iff.1 (hBc x.1)).1
      refine connected_induce_eliminateVertex (hBc x.1) ⟨y, hy, ?_⟩
      rintro rfl
      exact x.2 (hB hy (hw ▸ rfl))
    · have hne {x : {x // x ≠ w}} {y : V} (hy : y ∈ B x.1) : y ≠ v := by
        rintro rfl
        exact x.2 (hB hy (hw ▸ rfl))
      rintro x y ⟨hxy, h | ⟨hx, hy⟩⟩
      · obtain ⟨p, hp, q, hq, hpq⟩ := hBe _ _ h
        exact ⟨⟨p, hne hp⟩, hp, ⟨q, hne hq⟩, hq, hpq.ne, Or.inl hpq⟩
      · obtain ⟨p, hp, q, hq, hpq⟩ := hBe _ _ hx
        obtain ⟨p', hp', q', hq', hpq'⟩ := hBe _ _ hy
        rw [hw] at hp hp'
        obtain rfl : p = v := hp
        obtain rfl : p' = p := hp'
        exact ⟨⟨q, hne hq⟩, hq, ⟨q', hne hq'⟩, hq', fun h : q = q' => hxy (hB hq (h ▸ hq')),
          Or.inr ⟨hpq, hpq'⟩⟩
  · -- `v` is omitted from its branch set
    have hne (w : W) : ∃ x ∈ B w, x ≠ v := by
      by_contra! h
      exact hv ⟨w, ((connected_induce_iff.1 (hBc w)).1.subset_singleton_iff).1 h⟩
    -- a vertex of `B w` is replaced by a neighbour of `v`
    have hnb {w : W} (hvw : v ∈ B w) : ∃ u ∈ B w, G.Adj v u := by
      obtain ⟨x, hx, hxv⟩ := hne w
      by_contra! h
      refine hxv ((connected_induce_iff.1 (hBc w)).2 v hvw {v} rfl ?_ hx)
      rintro _ - rfl u hu huv
      exact (h u hu huv).elim
    refine Or.inl ⟨fun w => Subtype.val ⁻¹' B w, fun w => connected_induce_eliminateVertex (hBc w)
      (hne w), fun w w' hw => (hBd hw).preimage _, fun w w' hw => ?_⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hBe w w' hw
    have hne' {a b : V} (ha : a ∈ B w) (hb : b ∈ B w') : a ≠ b := by
      rintro rfl
      exact hw.ne (hB ha hb)
    by_cases hxv : x = v
    · subst hxv
      obtain ⟨u, hu, hxu⟩ := hnb hx
      exact ⟨⟨u, hxu.ne'⟩, hu, ⟨y, hxy.ne'⟩, hy, hne' hu hy, Or.inr ⟨hxu, hxy⟩⟩
    · by_cases hyv : y = v
      · subst hyv
        obtain ⟨u, hu, hyu⟩ := hnb hy
        exact ⟨⟨x, hxv⟩, hx, ⟨u, hyu.ne'⟩, hu, hne' hx hu, Or.inr ⟨hxy.symm, hyu⟩⟩
      · exact ⟨⟨x, hxv⟩, hx, ⟨y, hyv⟩, hy, hxy.ne, Or.inl hxy⟩

/-! ### The Δ-to-Y transformation -/

section DeltaToWye

variable {T : Finset V} {B : W → Set V}

/-- A connected set with at most one vertex of `T` stays connected. -/
theorem connected_induce_deltaToWye {C : Set V} (hC : (G.induce C).Connected)
    (h : ∀ x ∈ C, ∀ y ∈ C, x ∈ T → y ∈ T → x = y) :
    ((deltaToWye G T).induce (some '' C)).Connected := by
  obtain ⟨hne, hC⟩ := connected_induce_iff.1 hC
  refine connected_induce_iff.2 ⟨hne.image _, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ S hxS hS
  refine image_subset_iff.2 (hC x hx (some ⁻¹' S) hxS fun u hu huS v hv huv => ?_)
  exact hS _ (mem_image_of_mem _ hu) huS _ (mem_image_of_mem _ hv)
    ⟨huv, fun h' => huv.ne (h u hu v hv h'.1 h'.2)⟩

/-- A connected set with a vertex of `T` stays connected if the added vertex is included. -/
theorem connected_induce_insert_deltaToWye {C : Set V} (hC : (G.induce C).Connected)
    (h : ∃ x ∈ C, x ∈ T) : ((deltaToWye G T).induce (insert none (some '' C))).Connected := by
  obtain ⟨t, ht, htT⟩ := h
  have hC := (connected_induce_iff.1 hC).2
  refine connected_induce_iff.2 ⟨⟨none, Or.inl rfl⟩, fun o ho S hoS hS => ?_⟩
  have hsome {x : V} (hx : x ∈ C) (hxS : some x ∈ S) : some '' C ⊆ S := by
    refine image_subset_iff.2 (hC x hx (some ⁻¹' S) hxS fun u hu huS v hv huv => ?_)
    have hu' : some u ∈ insert none (some '' C) := Or.inr (mem_image_of_mem _ hu)
    have hv' : some v ∈ insert none (some '' C) := Or.inr (mem_image_of_mem _ hv)
    by_cases hT : u ∈ T ∧ v ∈ T
    · exact hS _ (Or.inl rfl) (hS _ hu' huS _ (Or.inl rfl) hT.1) _ hv' hT.2
    · exact hS _ hu' huS _ hv' ⟨huv, hT⟩
  have ht' : some t ∈ insert none (some '' C) := Or.inr (mem_image_of_mem _ ht)
  have hS' : some '' C ⊆ S := by
    rcases ho with rfl | ⟨x, hx, rfl⟩
    · exact hsome ht (hS _ (Or.inl rfl) hoS _ ht' htT)
    · exact hsome hx hoS
  exact insert_subset (hS _ ht' (hS' (mem_image_of_mem _ ht)) _ (Or.inl rfl) htT) hS'

/-- The added vertex is included in the branch set of `w`, if every edge of the triangle that joins
two branch sets of adjacent vertices or lies in a branch set has an end in the branch set of `w`. -/
theorem isMinorOf_deltaToWye_of_forall (hBc : ∀ w, (G.induce (B w)).Connected)
    (hBd : Pairwise (Function.onFun Disjoint B))
    (hBe : ∀ w w', H.Adj w w' → ∃ v ∈ B w, ∃ v' ∈ B w', G.Adj v v') (w : W)
    (hw : ∃ x ∈ B w, x ∈ T)
    (h : ∀ w₁ w₂, w₁ = w₂ ∨ H.Adj w₁ w₂ → ∀ x ∈ B w₁, ∀ y ∈ B w₂, x ∈ T → y ∈ T → x ≠ y →
      w₁ = w ∨ w₂ = w) : IsMinorOf H (deltaToWye G T) := by
  classical
  let B' : W → Set (Option V) := fun w' =>
    if w' = w then insert none (some '' B w') else some '' B w'
  have hsub (w' : W) : some '' B w' ⊆ B' w' := by
    by_cases hw' : w' = w
    · exact (subset_insert _ _).trans (ite_eq_left hw').ge
    · exact (ite_eq_right hw').ge
  have hnone : none ∈ B' w := by
    rw [show B' w = _ from ite_eq_left rfl]
    exact Or.inl rfl
  have hmem {w' : W} {x : V} (hx : some x ∈ B' w') : x ∈ B w' := by
    have hx : some x ∈ insert none (some '' B w') := by
      by_cases hw' : w' = w
      · exact (ite_eq_left hw' : B' w' = _) ▸ hx
      · exact Or.inr ((ite_eq_right hw' : B' w' = _) ▸ hx)
    simpa using hx
  have hmem' {w' : W} (hx : none ∈ B' w') : w' = w := by
    by_contra hw'
    rw [show B' w' = _ from ite_eq_right hw'] at hx
    simp at hx
  refine ⟨B', fun w' => ?_, fun w₁ w₂ hne => disjoint_left.2 ?_, fun w₁ w₂ hadj => ?_⟩
  · by_cases hw' : w' = w
    · rw [show B' w' = _ from ite_eq_left hw', hw']
      exact connected_induce_insert_deltaToWye (hBc w) hw
    · rw [show B' w' = _ from ite_eq_right hw']
      refine connected_induce_deltaToWye (hBc w') fun x hx y hy hxT hyT => ?_
      by_contra hxy
      exact (h w' w' (Or.inl rfl) x hx y hy hxT hyT hxy).elim hw' hw'
  · rintro (_ | x) hx hx'
    · exact hne ((hmem' hx).trans (hmem' hx').symm)
    · exact disjoint_left.1 (hBd hne) (hmem hx) (hmem hx')
  · obtain ⟨x, hx, y, hy, hxy⟩ := hBe w₁ w₂ hadj
    by_cases hT : x ∈ T ∧ y ∈ T
    · rcases h w₁ w₂ (Or.inr hadj) x hx y hy hT.1 hT.2 hxy.ne with rfl | rfl
      · exact ⟨none, hnone, some y, hsub _ (mem_image_of_mem _ hy), hT.2⟩
      · exact ⟨some x, hsub _ (mem_image_of_mem _ hx), none, hnone, hT.1⟩
    · exact ⟨some x, hsub _ (mem_image_of_mem _ hx), some y, hsub _ (mem_image_of_mem _ hy),
        hxy, hT⟩

/-- **Minors and the Δ-to-Y transformation.** Let `H` be a minor of `G`, and let `T` be a triangle
of `G`. Then `H` is a minor of the graph obtained by the Δ-to-Y transformation at `T`, or `H` has a
triangle such that the Δ-to-Y transformation of `H` gives a minor of this graph. -/
theorem IsMinorOf.deltaToWye (h : IsMinorOf H G) (hT : G.IsNClique 3 T) :
    IsMinorOf H (deltaToWye G T) ∨ ∃ T' : Finset W, H.IsNClique 3 T' ∧
      IsMinorOf (TopComb.deltaToWye H T') (TopComb.deltaToWye G T) := by
  classical
  obtain ⟨B, hBc, hBd, hBe⟩ := h
  have hB {w w' : W} {x : V} (hx : x ∈ B w) (hx' : x ∈ B w') : w = w' := by
    by_contra hw
    exact disjoint_left.1 (hBd hw) hx hx'
  -- two vertices of the triangle different from the third one
  have h3 {x y x' y' : V} (hx : x ∈ T) (hy : y ∈ T) (hxy : x ≠ y) (hx' : x' ∈ T) (hy' : y' ∈ T)
      (hxy' : x' ≠ y') : x' = x ∨ x' = y ∨ y' = x ∨ y' = y := by
    by_contra! hc
    have hsub : ({x, y, x', y'} : Finset V) ⊆ T := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have := Finset.card_le_card hsub
    rw [hT.card_eq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_pair hxy'] at this
    · lia
    · simp [hc.2.1.symm, hc.2.2.2.symm]
    · simp [hxy, hc.1.symm, hc.2.2.1.symm]
  by_cases h₁ : ∃ w, ∃ x ∈ B w, ∃ y ∈ B w, x ∈ T ∧ y ∈ T ∧ x ≠ y
  · -- two vertices of the triangle in the same branch set
    obtain ⟨w, x, hx, y, hy, hxT, hyT, hxy⟩ := h₁
    refine Or.inl (isMinorOf_deltaToWye_of_forall hBc hBd hBe w ⟨x, hx, hxT⟩
      fun w₁ w₂ _ x' hx' y' hy' hxT' hyT' hxy' => ?_)
    rcases h3 hxT hyT hxy hxT' hyT' hxy' with rfl | rfl | rfl | rfl
    exacts [Or.inl (hB hx' hx), Or.inl (hB hx' hy), Or.inr (hB hy' hx), Or.inr (hB hy' hy)]
  push Not at h₁
  by_cases h₂ : ∃ z ∈ T, ∀ w, z ∉ B w
  · -- a vertex of the triangle outside of the branch sets
    obtain ⟨z, hzT, hz⟩ := h₂
    by_cases h₃ : ∃ w, ∃ x ∈ B w, x ∈ T
    · obtain ⟨w, x, hx, hxT⟩ := h₃
      refine Or.inl (isMinorOf_deltaToWye_of_forall hBc hBd hBe w ⟨x, hx, hxT⟩
        fun w₁ w₂ _ x' hx' y' hy' hxT' hyT' hxy' => ?_)
      have hxz : x ≠ z := fun h => hz w (h ▸ hx)
      rcases h3 hxT hzT hxz hxT' hyT' hxy' with rfl | rfl | rfl | rfl
      exacts [Or.inl (hB hx' hx), (hz _ hx').elim, Or.inr (hB hy' hx), (hz _ hy').elim]
    · push Not at h₃
      refine Or.inl (isMinorOf_of_injOn hBc hBd hBe some (Option.some_injective _).injOn
        fun x hx y _ hxy => ⟨hxy, fun h => ?_⟩)
      obtain ⟨w, hw⟩ := mem_iUnion.1 hx
      exact h₃ w x hw h.1
  push Not at h₂
  -- the three vertices lie in three branch sets
  have : Nonempty W := by
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (hT.card_eq ▸ three_pos)
    exact ⟨(h₂ x hx).choose⟩
  choose! f hf using h₂
  have hfe {x : V} {w : W} (hx : x ∈ T) (hw : x ∈ B w) : w = f x := hB hw (hf x hx)
  have hfi {x y : V} (hx : x ∈ T) (hy : y ∈ T) (hxy : x ≠ y) : f x ≠ f y := fun h =>
    hxy (h₁ (f x) x (hf x hx) y (h ▸ hf y hy) hx hy)
  by_cases h₄ : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → H.Adj (f x) (f y)
  · -- a triangle of `H`
    refine Or.inr ⟨T.image f, ⟨?_, ?_⟩, fun o => o.elim {none} fun w => some '' B w, ?_, ?_, ?_⟩
    · rintro _ hx _ hy hne
      obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hy
      exact h₄ x hx' y hy' fun h => hne (congrArg f h)
    · rw [Finset.card_image_of_injOn, hT.card_eq]
      intro x hx y hy hxy
      by_contra hne
      exact hfi hx hy hne hxy
    · rintro (_ | w)
      · exact connected_induce_singleton none
      · exact connected_induce_deltaToWye (hBc w) (h₁ w)
    · rintro (_ | w) (_ | w') hne
      · exact (hne rfl).elim
      · exact disjoint_left.2 (by rintro _ rfl ⟨_, -, h⟩; exact Option.some_ne_none _ h)
      · exact disjoint_left.2 (by rintro _ ⟨_, -, h⟩ rfl; exact Option.some_ne_none _ h)
      · exact (disjoint_image_iff (Option.some_injective _)).2
          (hBd fun h => hne (congrArg some h))
    · rintro (_ | w) (_ | w') hadj
      · exact hadj.elim
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (show w' ∈ T.image f from hadj)
        exact ⟨none, rfl, some x, mem_image_of_mem _ (hf x hx), hx⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (show w ∈ T.image f from hadj)
        exact ⟨some x, mem_image_of_mem _ (hf x hx), none, rfl, hx⟩
      · obtain ⟨x, hx, y, hy, hxy⟩ := hBe w w' hadj.1
        exact ⟨some x, mem_image_of_mem _ hx, some y, mem_image_of_mem _ hy, hxy, fun h =>
          hadj.2 ⟨Finset.mem_image.2 ⟨x, h.1, (hfe h.1 hx).symm⟩,
            Finset.mem_image.2 ⟨y, h.2, (hfe h.2 hy).symm⟩⟩⟩
  · -- an edge of the triangle is not used
    push Not at h₄
    obtain ⟨x, hx, y, hy, hxy, hadj⟩ := h₄
    obtain ⟨z, hz, hzxy⟩ : ∃ z ∈ T, z ∉ ({x, y} : Finset V) := by
      refine Finset.exists_mem_notMem_of_card_lt_card ?_
      rw [Finset.card_pair hxy, hT.card_eq]
      lia
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hzxy
    refine Or.inl (isMinorOf_deltaToWye_of_forall hBc hBd hBe (f z) ⟨z, hf z hz, hz⟩
      fun w₁ w₂ hw x' hx' y' hy' hxT' hyT' hxy' => ?_)
    obtain rfl := hfe hxT' hx'
    obtain rfl := hfe hyT' hy'
    have hadj' := hw.resolve_left (hfi hxT' hyT' hxy')
    by_contra! hc
    have hx'z : x' ≠ z := fun h => hc.1 (congrArg f h)
    have hy'z : y' ≠ z := fun h => hc.2 (congrArg f h)
    have e₁ := (h3 hx hz (Ne.symm hzxy.1) hxT' hyT' hxy')
    have e₂ := (h3 hy hz (Ne.symm hzxy.2) hxT' hyT' hxy')
    rcases e₁ with rfl | h | rfl | h
    · rcases e₂ with h | h | rfl | h
      exacts [hxy h, hx'z h, hadj hadj', hy'z h]
    · exact hx'z h
    · rcases e₂ with rfl | h | h | h
      exacts [hadj hadj'.symm, hx'z h, hxy h, hy'z h]
    · exact hy'z h

/-- **Minors and the simple Δ-to-Y transformation.** Let `H` be a minor of `G`, and let `T` be a
triangle of `G`. Then `H` is a minor of the graph obtained by the Δ-to-Y transformation at `T`, or
`H` has a triangle such that the simple Δ-to-Y transformation of `H` gives a minor of this graph. -/
theorem IsMinorOf.simpleDeltaToWye (h : IsMinorOf H G) (hT : G.IsNClique 3 T) :
    IsMinorOf H (TopComb.deltaToWye G T) ∨ ∃ T' : Finset W, H.IsNClique 3 T' ∧
      IsMinorOf (simpleDeltaToWye H T') (TopComb.deltaToWye G T) :=
  (h.deltaToWye hT).imp_right fun ⟨T', hT', h'⟩ =>
    ⟨T', hT', (isMinorOf_simpleDeltaToWye H T').trans h'⟩

end DeltaToWye

end TopComb
