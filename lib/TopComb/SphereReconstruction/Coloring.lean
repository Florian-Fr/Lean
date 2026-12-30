module

public import TopComb.SphereReconstruction.Facets

/-!
# Two-colorings and cycles in a triangulated surface

A cycle in the facet-ridge graph prescribes a coloring of each triangle up to interchange of
the colors. The endpoints of an edge have different colors exactly when the dual edge belongs
to the cycle. A shelling glues these local colorings. This is used for the dimension of
Example 5.3 of arXiv:2401.04220.
-/

@[expose] public section

open Set TopComb.Polytopes

namespace TopComb.SphereReconstruction

variable {V ι : Type*} {G : SimpleGraph V} {F : V → Finset ι} {r : V → ℕ}
  {S : Set V} {v w : V} {d : ℕ}

theorem IsFacetGraph.ncard_neighborSet (h : IsFacetGraph G F d) (v : V) :
    (G.neighborSet v).ncard = d := by
  have he : star F ∅ = univ := Set.eq_univ_of_forall fun _ => Finset.empty_subset _
  have hc := h.ncard_neighbors (v := v) (σ := ∅) (Finset.empty_subset _)
  rwa [he, inter_univ, Finset.card_empty, Nat.sub_zero] at hc

theorem IsFacetGraph.inter_card [DecidableEq ι] (h : IsFacetGraph G F d) (hv : G.Adj v w) :
    (F v ∩ F w).card = d - 1 := by
  obtain ⟨x, hx, ha⟩ := h.adj v w hv
  have he : F v ∩ F w = (F v).erase x :=
    Finset.Subset.antisymm (Finset.subset_erase.mpr
      ⟨Finset.inter_subset_left, fun h' => ha.2.1 (Finset.mem_inter.mp h').2⟩)
      (fun y hy => Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hy).2,
        ha.2.2 y (Finset.mem_erase.mp hy).2 (Finset.mem_erase.mp hy).1⟩)
  rw [he, Finset.card_erase_of_mem hx, h.card]

theorem IsFacetGraph.common_vertex (h : IsFacetGraph G F d) (hd : 3 ≤ d) {u : V}
    (hv : G.Adj v w) (hu : G.Adj v u) : ∃ x ∈ F v, x ∈ F w ∧ x ∈ F u := by
  classical
  obtain ⟨y, _, hy⟩ := h.adj v w hv
  obtain ⟨z, _, hz⟩ := h.adj v u hu
  obtain ⟨x, hx, hxy⟩ := Finset.sdiff_nonempty.mpr (show ¬F v ⊆ {y, z} from fun he =>
    (not_le_of_gt (show 2 < (F v).card by rw [h.card]; exact hd))
      ((Finset.card_le_card he).trans Finset.card_le_two)) |>.imp fun _ h' => Finset.mem_sdiff.mp h'
  exact ⟨x, hx, hy.2.2 x hx (fun he => hxy (Finset.mem_insert.mpr (.inl he))),
    hz.2.2 x hx (fun he => hxy (Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr he))))⟩

private theorem bool_glue {a b c d e f : Bool} (h : a = c ↔ d = f) (k : b = c ↔ e = f) :
    a = b ↔ d = e := by
  revert a b c d e f
  decide

/-- Local bipartitions of the facets of a shellable complex of dimension at least two
come from a single bipartition of its vertices if they agree on common ridges. -/
theorem IsFacetGraph.glue_colors [Finite V] (h : IsFacetGraph G F d) (hd : 3 ≤ d)
    (hs : Shells G (stars F) r) (L : V → ι → Bool)
    (hag : ∀ u v, G.Adj u v → ∀ x ∈ F u, x ∈ F v → ∀ y ∈ F u, y ∈ F v →
      (L u x = L u y ↔ L v x = L v y)) :
    ∃ c : ι → Bool, ∀ v, ∀ x ∈ F v, ∀ y ∈ F v, c x = c y ↔ L v x = L v y := by
  classical
  have step : ∀ n : ℕ, ∃ c : ι → Bool, ∀ v, r v < n →
      ∀ x ∈ F v, ∀ y ∈ F v, c x = c y ↔ L v x = L v y := by
    intro n
    induction n with
    | zero => exact ⟨fun _ => false, fun _ hv => (Nat.not_lt_zero _ hv).elim⟩
    | succ n ih =>
      obtain ⟨c, hc⟩ := ih
      by_cases he : ∃ v, r v = n
      · obtain ⟨v, hv⟩ := he
        let old := {x | x ∈ F v ∧ ∃ w, r w < n ∧ x ∈ F w}
        have hnb : ∀ x ∈ old, ∃ u, r u < n ∧ G.Adj v u ∧ x ∈ F u := by
          rintro x ⟨hx, w, hw, hxw⟩
          have hvx : v ∈ star F {x} := Finset.singleton_subset_iff.mpr hx
          obtain ⟨u, hu, hvu, hlt⟩ := hs.2 _ (mem_stars hvx) v hvx w
            (Finset.singleton_subset_iff.mpr hxw) (by omega)
          exact ⟨u, by omega, hvu, Finset.singleton_subset_iff.mp hu⟩
        have same : ∀ x ∈ old, ∀ y ∈ old, c x = c y ↔ L v x = L v y := by
          intro x hx y hy
          obtain ⟨u, hu, hvu, hxu⟩ := hnb x hx
          obtain ⟨w, hw, hvw, hyw⟩ := hnb y hy
          obtain ⟨z, hz, hzu, hzw⟩ := h.common_vertex hd hvu hvw
          exact bool_glue ((hc u hu _ hxu _ hzu).trans
            (hag v u hvu x hx.1 hxu z hz hzu).symm) ((hc w hw _ hyw _ hzw).trans
              (hag v w hvw y hy.1 hyw z hz hzw).symm)
        obtain ⟨f, hf, hfa⟩ : ∃ f : ι → Bool, (∀ x ∈ old, f x = c x) ∧
            (∀ x y, f x = f y ↔ L v x = L v y) := by
          by_cases ho : old.Nonempty
          · obtain ⟨x, hx⟩ := ho
            refine ⟨fun y => (L v y ^^ L v x) ^^ c x, ?_, ?_⟩
            · intro y hy
              have hxy := same y hy x hx
              dsimp only
              revert hxy
              generalize L v y = a, L v x = b, c y = e, c x = f
              revert a b e f
              decide
            intro y z
            simp
          exact ⟨L v, fun x hx => (ho ⟨x, hx⟩).elim, fun _ _ => Iff.rfl⟩
        refine ⟨fun x => if x ∈ F v then f x else c x, ?_⟩
        intro u hu x hx y hy
        dsimp only
        by_cases huv : u = v
        · subst u
          rw [ite_eq_left hx, ite_eq_left hy, hfa]
        have hut : r u < n := (Nat.le_of_lt_succ hu).lt_of_ne (fun e =>
          huv (hs.1 (e.trans hv.symm)))
        have ha : ∀ z ∈ F u, (if z ∈ F v then f z else c z) = c z := by
          intro z hz
          split
          · exact hf z ⟨‹_›, u, hut, hz⟩
          rfl
        rw [ha _ hx, ha _ hy]
        exact hc _ hut x hx y hy
      exact ⟨c, fun v hv => hc v ((Nat.le_of_lt_succ hv).lt_of_ne fun he' => he ⟨v, he'⟩)⟩
  by_cases hv : (univ : Set V).Nonempty
  · obtain ⟨v, -, hmax⟩ := (univ : Set V).toFinite.exists_maximalFor r _ hv
    obtain ⟨c, hc⟩ := step (r v + 1)
    exact ⟨c, fun w => hc w (Nat.lt_succ_of_le ((le_total _ _).elim id
      (hmax (mem_univ w))))⟩
  exact ⟨fun _ => false, fun w => (hv ⟨w, mem_univ w⟩).elim⟩

private theorem exists_triangle_colors (h : IsFacetGraph G F 3)
    (hS : ∀ x ∈ S, (G.neighborSet x ∩ S).ncard = 2) (v : V) :
    ∃ L : ι → Bool, (v ∉ S → ∀ x ∈ F v, ∀ y ∈ F v, L x = L y) ∧
    ∀ w, G.Adj v w → ∀ x ∈ F v, x ∈ F w → ∀ y ∈ F v, y ∈ F w → x ≠ y →
      (L x ≠ L y ↔ v ∈ S ∧ w ∈ S) := by
  classical
  by_cases hv : v ∈ S
  · obtain ⟨a, hva, he⟩ := h.exists_star_frame v _ (inter_subset_left :
      G.neighborSet v ∩ S ⊆ G.neighborSet v)
    have hcard : a.card = 1 := by
      have hc := h.ncard_neighbors hva
      rw [he, hS _ hv] at hc
      omega
    obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hcard
    refine ⟨fun x => decide (x = p), fun hn => (hn hv).elim, ?_⟩
    intro w hw x hx hxw y hy hyw hxy
    have hp : p ∈ F w ↔ w ∈ S := by
      have h' := Set.ext_iff.mp he w
      simp only [mem_inter_iff, mem_star, Finset.singleton_subset_iff,
        SimpleGraph.mem_neighborSet, hw, true_and] at h'
      exact h'
    have hI : F v ∩ F w = {x, y} := by
      symm
      refine Finset.eq_of_subset_of_card_le (Finset.insert_subset
        (Finset.mem_inter.mpr ⟨hx, hxw⟩) (Finset.singleton_subset_iff.mpr
        (Finset.mem_inter.mpr ⟨hy, hyw⟩))) ?_
      rw [h.inter_card hw, Finset.card_pair hxy]
    have he' : p ∈ F w ↔ x = p ∨ y = p := by
      have hh : p ∈ F v := Finset.singleton_subset_iff.mp hva
      have hpp : p ∈ F w ↔ p ∈ F v ∩ F w := by rw [Finset.mem_inter, and_iff_right hh]
      rw [hpp, hI, Finset.mem_insert, Finset.mem_singleton,
        eq_comm (a := p) (b := x), eq_comm (a := p) (b := y)]
    rw [and_iff_right hv, ← hp, he']
    by_cases hxp : x = p
    · subst p
      simp [hxy.symm]
    by_cases hyp : y = p <;> simp [hxp, hyp]
  exact ⟨fun _ => false, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ =>
    iff_of_false (fun hn => hn rfl) (fun hh => hv hh.1)⟩

/-- Every induced cycle in the facet-ridge graph of a shellable closed triangulated
surface prescribes a two-coloring. Exactly its facets contain both colors. -/
theorem IsFacetGraph.cycle_colors [Finite V] (h : IsFacetGraph G F 3) (hs : Shells G (stars F) r)
    (hS : ∀ x ∈ S, (G.neighborSet x ∩ S).ncard = 2) :
    ∃ c : ι → Bool, ∀ v, v ∈ S ↔ ∃ x ∈ F v, ∃ y ∈ F v, c x ≠ c y := by
  classical
  choose L hb hL using exists_triangle_colors h hS
  obtain ⟨c, hc⟩ := h.glue_colors (by decide) hs L (by
    intro u v huv x hxu hxv y hyu hyv
    by_cases hxy : x = y
    · subst x
      simp
    apply not_iff_not.mp
    change L u x ≠ L u y ↔ L v x ≠ L v y
    rw [hL u v huv x hxu hxv y hyu hyv hxy, hL v u huv.symm x hxv hxu y hyv hyu hxy, and_comm])
  refine ⟨c, fun v => ⟨fun hv => ?_, ?_⟩⟩
  · obtain ⟨w, hw, hw'⟩ := nonempty_of_ncard_ne_zero ((hS _ hv).trans_ne (by decide))
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp
      (show 1 < (F v ∩ F w).card by rw [h.inter_card hw]; decide)
    obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hx
    obtain ⟨h₃, h₄⟩ := Finset.mem_inter.mp hy
    exact ⟨x, h₁, y, h₃, fun he =>
      (hL v w hw x h₁ h₂ y h₃ h₄ hxy).mpr ⟨hv, hw'⟩ ((hc v x h₁ y h₃).mp he)⟩
  · rintro ⟨x, hx, y, hy, hxy⟩
    by_contra hn
    exact hxy ((hc v x hx y hy).mpr (hb v hn x hx y hy))

end TopComb.SphereReconstruction
