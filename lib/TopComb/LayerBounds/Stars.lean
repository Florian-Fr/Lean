module

public import TopComb.LayerBounds.Links

/-! # Dual distances inside a star -/

@[expose] public section

open Finset TopComb.FacetPaths TopComb.BannerComplexes TopComb.FlagDiameter

namespace TopComb.LayerBounds

variable {ι : Type*} [DecidableEq ι] {S : Set (Finset ι)}
  {A B W T U : Finset ι} {d q p k : ℕ} {f : Finset ι → ℕ}

/-- The family of facets containing a given face. Its dual graph is the graph
of the link with the common vertices retained in every facet label. -/
def star (S : Set (Finset ι)) (T : Finset ι) : Set (Finset ι) :=
  {A | A ∈ S ∧ T ⊆ A}

/-- Support of the star, including the vertices of the fixed face. -/
noncomputable def support (S : Set (Finset ι)) (W T : Finset ι) : Finset ι := by
  classical
  exact W.filter fun x => ∃ A ∈ star S T, x ∈ A

omit [DecidableEq ι] in
theorem support_spec {x : ι} :
    x ∈ support S W T ↔ x ∈ W ∧ ∃ A ∈ star S T, x ∈ A := by
  classical
  exact mem_filter

omit [DecidableEq ι] in
theorem Pure.star (h : Pure S d W) (T : Finset ι) : Pure (star S T) d W :=
  fun A hA => h A hA.1

omit [DecidableEq ι] in
theorem Pure.support (h : Pure S d W) (T : Finset ι) :
    Pure (LayerBounds.star S T) d (LayerBounds.support S W T) :=
  fun A hA => ⟨fun _ hx => support_spec.mpr ⟨(h A hA.1).1 hx, A, hA, hx⟩, (h A hA.1).2⟩

theorem QNormal.star (hn : QNormal S d q) (ht : q ≤ T.card) :
    QNormal (star S T) d 0 := by
  intro U _ A ha B hb hua hub
  have hc := hn (U ∪ T) (ht.trans (card_le_card subset_union_right))
  have hw := hc A ha.1 B hb.1 (union_subset hua ha.2) (union_subset hub hb.2)
  refine Relation.ReflTransGen.mono (fun X Y e => ?_) _ _ hw
  obtain ⟨⟨⟨hx, hxc⟩, ⟨hy, hyc⟩, hxy⟩, hux, huy⟩ := e
  exact ⟨⟨⟨⟨hx, subset_union_right.trans hux⟩, hxc⟩,
    ⟨⟨hy, subset_union_right.trans huy⟩, hyc⟩, hxy⟩,
    subset_union_left.trans hux, subset_union_left.trans huy⟩

theorem Lipschitz.star (hf : Lipschitz S d f) (T : Finset ι) : Lipschitz (star S T) d f :=
  fun _ _ h => hf ⟨⟨h.1.1.1, h.1.2⟩, ⟨h.2.1.1.1, h.2.1.2⟩, h.2.2⟩

theorem Lipschitz.le_dist (hf : Lipschitz S d f)
    (hr : (facetPathGraph S d).Reachable A B) :
    f B ≤ f A + (facetPathGraph S d).dist A B := by
  obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
  rw [← hw]
  clear hw hr
  induction w with
  | nil => simp
  | cons e w ih =>
    rw [SimpleGraph.Walk.length_cons]
    have := hf e
    omega

theorem local_linear (h : Pure S d W) (hn : QNormal S d q)
    (ht : q ≤ T.card) (hr : T.card < d)
    (hg : Good (familyLink (faces S) T) (d - T.card) k)
    (hf : Lipschitz S d f) (ha : A ∈ star S T) (hb : B ∈ star S T) :
    f B ≤ f A + 2 ^ k * ((support S W T).card - d) := by
  obtain ⟨hA, hta⟩ := ha
  obtain ⟨hB, htb⟩ := hb
  obtain ⟨ha, hca⟩ := link_facet h hA hta
  obtain ⟨hb, hcb⟩ := link_facet h hB htb
  obtain ⟨w, U, hv, hc⟩ := (normal_link h hn ht).short_walk (by omega) hg ha hca hb hcb
  have hsub : U ⊆ support S W T \ T := by
    intro x hx
    obtain ⟨hd, D, hD, hs⟩ := hv x hx
    exact mem_sdiff.mpr ⟨(h.support T D ⟨hD, subset_union_right.trans hs⟩).1
      (hs (mem_union_left _ (mem_singleton_self _))), disjoint_singleton_left.mp hd⟩
  have htV := hta.trans (h.support T A ⟨hA, hta⟩).1
  have hsize := card_le_card hsub
  rw [card_sdiff_of_subset htV] at hsize
  have hl := label_link h hf hr.le w
  rw [sdiff_union_of_subset hta, sdiff_union_of_subset htb] at hl
  exact hl.trans (Nat.add_le_add_left (hc.trans (Nat.mul_le_mul_left _ (by omega))) _)

/-- The binomial factor with excess `x` and recursion depth `p`. -/
def factor (x p : ℕ) := (Nat.log 2 x + p).choose p

theorem factor_pos (x p : ℕ) : 0 < factor x p := Nat.choose_pos (by omega)

theorem local_pascal {e : ℕ} (h : Pure S d W) (hn : QNormal S d q)
    (ht : q ≤ T.card) (hp : e ≤ T.card + p) (hf : Lipschitz S d f)
    (base : LinearBase (layers S f) d e)
    (ha : A ∈ star S T) (hb : B ∈ star S T) (hle : f A ≤ f B) :
    f B - f A + 1 ≤ factor (W.card - d + 1) p * ((support S W T).card - d + 1) := by
  have hs := hn.segment h hf ht ha.1 hb.1 ha.2 hb.2 hle
  have hs' : Segment (layers S f) d T (f A) (f B) (support S W T) :=
    { hs with ground := fun _ _ _ D hD hT => h.support _ D ⟨hD.1, hT⟩ }
  have hu : support S W T ⊆ W := fun _ hx => (support_spec.mp hx).1
  have hn' := card_le_card hu
  have hlog := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (W.card - d + 1)
  rw [mul_comm]
  exact Segment.pascal_aux base p (Nat.log 2 (W.card - d + 1)) _ hs' hp le_rfl (by omega)

theorem local_universal (h : Pure S d W) (hn : QNormal S d q)
    (ht : q ≤ T.card) (hr : T.card < d) (hf : Lipschitz S d f)
    (ha : A ∈ star S T) (hb : B ∈ star S T) :
    f B ≤ f A + 2 ^ (d - T.card - 2) * (W.card - d) := by
  have hg : Good (familyLink (faces S) T) (d - T.card) (d - T.card - 2) :=
    fun U _ h₁ h₂ => by omega
  have hs : support S W T ⊆ W := fun _ hx => (support_spec.mp hx).1
  exact (local_linear h hn ht hr hg hf ha hb).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (card_le_card hs) _)) _)

end TopComb.LayerBounds
