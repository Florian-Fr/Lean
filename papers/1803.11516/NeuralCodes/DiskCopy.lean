module

public import NeuralCodes.CellClones
public import NeuralCodes.CellStep
public import NeuralCodes.Polygon

/-!
# Copying two polygonal fillings onto a common simple boundary

A separate label for every position on the polygon lets both triangulations
use the same boundary, even when the original walk repeats vertices. Projecting
the copies to the original vertices recovers each signed chain.
-/

@[expose] public section

namespace NeuralCodes.Cells

open TopComb.SetChain Finset PreAbstractSimplicialComplex

private theorem fresh_labels (l : List ℕ) (S : Finset ℕ) :
    ∃ (r : List ℕ) (f : ℕ → ℕ), r.Nodup ∧ (∀ x ∈ r, x ∉ S) ∧
      (∀ x ∉ r, f x = x) ∧ r.map f = l := by
  induction l with
  | nil => exact ⟨[], id, by simp⟩
  | cons a l ih =>
    obtain ⟨r, f, hn, hs, hf, he⟩ := ih
    obtain ⟨x, hx⟩ := (S ∪ r.toFinset).exists_notMem
    simp only [mem_union, List.mem_toFinset, not_or] at hx
    refine ⟨x :: r, Function.update f x a, List.nodup_cons.mpr ⟨hx.2, hn⟩, ?_, ?_, ?_⟩
    · simpa using And.intro hx.1 hs
    · intro y hy
      simp only [List.mem_cons, not_or] at hy
      rw [Function.update_of_ne hy.1, hf _ hy.2]
    · rw [List.map_cons, Function.update_self, ← he]
      congr 1
      exact List.map_congr_left fun y hy =>
        Function.update_of_ne (fun e : y = x => hx.2 (e ▸ hy)) _ _

variable {V : Type} [LinearOrder V] {K : AbstractSimplicialComplex V}
  {a b : V} {p : List V} {z : Finset V →₀ ℤ}

private theorem lift_fill (hz : Fill K a b p z) (e : V ↪ ℕ) {B Y : Cx}
    (he : K.toPreAbstractSimplicialComplex.map e ≤ B) {f : ℕ → ℕ}
    (hl : ∀ t : Finset ℕ, t.Nonempty → t.card ≤ 3 → t.image f ∈ B → t ∈ Y)
    {u v : ℕ} {q : List ℕ} (hu : f u = e a) (hv : f v = e b) (hq : q.map f = p.map e) :
    ∃ c : Chains, Disk Y u v q c ∧ chainMap ℤ f c = chainMap ℤ e z := by
  induction hz generalizing u v q with
  | @edge a b h =>
    have eq : q = [] := List.map_eq_nil_iff.mp hq
    subst q
    refine ⟨0, .edge (hl _ (insert_nonempty _ _) ?_ ?_), by simp⟩
    · exact (card_insert_le _ _).trans (by simp)
    · obtain ⟨s, hs, ha, hb⟩ := K.isEdge_iff.mp h
      have hm : ({a, b} : Finset V) ∈ K :=
        (K.isRelLowerSet_faces hs).2 (by simp [insert_subset_iff, ha, hb]) (insert_nonempty _ _)
      exact he (mem_map_iff.mpr ⟨_, hm, by simp [hu, hv]⟩)
  | @split a b c l r s t _ _ h ih jh =>
    rw [List.map_append, List.map_cons] at hq
    obtain ⟨i, j, rfl, hi, hj⟩ := List.map_eq_append_iff.mp hq
    obtain ⟨w, j, rfl, hw, hj⟩ := List.map_eq_cons_iff.mp hj
    obtain ⟨d, hd, ed⟩ := ih hu hw hi
    obtain ⟨g, hg, eg⟩ := jh hw hv hj
    refine ⟨_, .split hd hg (hl _ (insert_nonempty _ _) ?_ ?_), ?_⟩
    · apply (card_insert_le _ _).trans
      apply Nat.succ_le_succ
      exact (card_insert_le _ _).trans (by simp)
    · obtain ⟨σ, hσ, ha, hb, hc⟩ := K.isTriangle_iff.mp h
      have hm : ({a, b, c} : Finset V) ∈ K :=
        (K.isRelLowerSet_faces hσ).2 (by simp [insert_subset_iff, ha, hb, hc])
          (insert_nonempty _ _)
      exact he (mem_map_iff.mpr ⟨_, hm, by simp [hu, hw, hv]⟩)
    · simp only [map_add, ed, eg, chainMap_oriented, List.map_cons, List.map_nil, hu, hw, hv]

/-- Lift two fillings to a common fresh boundary. The second has vanishing two-chain. -/
theorem copy_disks (hz : Fill K a a p z) (h0 : Fill K a a p 0) (hp : p ≠ [])
    (e : V ↪ ℕ) (B : Cx) (hb : Small B) (he : K.toPreAbstractSimplicialComplex.map e ≤ B) :
    ∃ (Y : Cx) (f : ℕ → ℕ) (u v : ℕ) (q : List ℕ) (c d : Chains), Small Y ∧
      Y.CollapsesTo B ∧ (∀ t ∈ Y, t.image f ∈ B) ∧ (∀ t ∈ B, ∀ x ∈ t, f x = x) ∧
      (u :: q ++ [v]).Nodup ∧ q ≠ [] ∧ Disk Y u v q c ∧ Disk Y u v q d ∧
      chainMap ℤ f c = chainMap ℤ e z ∧ chainMap ℤ f d = 0 := by
  let S := hb.1.toFinset.biUnion id
  obtain ⟨r, f, hn, hs, hf, hr⟩ := fresh_labels ((a :: p ++ [a]).map e) S
  have hS (t : Finset ℕ) (ht : t ∈ B) (x : ℕ) (hx : x ∈ t) : x ∈ S :=
    mem_biUnion.mpr ⟨t, hb.1.mem_toFinset.mpr ht, hx⟩
  have hmiss (x : ℕ) (hx : x ∈ r.toFinset) : ({x} : Finset ℕ) ∉ B :=
    fun h => hs x (List.mem_toFinset.mp hx) (hS _ h x (mem_singleton_self _))
  have hmap (x : ℕ) (hx : x ∈ r.toFinset) : ({f x} : Finset ℕ) ∈ B := by
    have hm : f x ∈ r.map f := List.mem_map_of_mem (List.mem_toFinset.mp hx)
    rw [hr] at hm
    obtain ⟨v, _, hv⟩ := List.mem_map.mp hm
    exact he (mem_map_iff.mpr ⟨_, K.singleton_mem v, by simp [hv]⟩)
  obtain ⟨Y, hfin, hd, hc, hproj, hl⟩ := clones B hb.1 hb.2 r.toFinset hmiss f hmap
    (fun x hx => hf x (fun h => hx (List.mem_toFinset.mpr h)))
  have hfix (t : Finset ℕ) (ht : t ∈ B) (x : ℕ) (hx : x ∈ t) : f x = x :=
    hf x (fun h => hs x h (hS t ht x hx))
  simp only [List.map_cons, List.map_append, List.map_nil] at hr
  obtain ⟨u, r, rfl, hu, hr⟩ := List.map_eq_cons_iff.mp hr
  obtain ⟨q, l, rfl, hq, hl'⟩ := List.map_eq_append_iff.mp hr
  obtain ⟨v, rfl, hv⟩ := List.map_eq_singleton_iff.mp hl'
  obtain ⟨c, hc', ec⟩ := lift_fill hz e he hl hu hv hq
  obtain ⟨d, hd', ed⟩ := lift_fill h0 e he hl hu hv hq
  refine ⟨Y, f, u, v, q, c, d, ⟨hfin, hd⟩, hc, hproj, hfix, hn, ?_, hc', hd', ec, ?_⟩
  · rintro rfl
    exact hp (List.map_eq_nil_iff.mp hq.symm)
  · simpa using ed

end NeuralCodes.Cells
