module

public import TopComb.TowerTraversal.Potential

/-!
# Component labels and spanning forest from the same traversal

The parent links give a path to the representative, hence a difference
of vertex rows in the selected span. The final labels distinguish the
components because a potential separating two labels vanishes on every
incidence column.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerTraversal

open TopComb.TowerBases TopComb.ForestResolution

variable {k : Type} [Field k] {I W E : Type u} [AddCommGroup W] [Module k W]
variable {D : Basis I k W} {c : E → W} {a b : E → Option I} {l : List E}

theorem Grew.paths {S : Set (Option I)} {f : Option I → Option I} {K : Set E}
    (hg : Grew (buckets a b l) S f K) (h : Encodes D c a b l) :
    ∀ x ∈ S, vertex D x - vertex D (f x) ∈ Submodule.span k (c '' K) := by
  let : DecidableEq (Option I) := fun x y => Classical.propDecidable (x = y)
  induction hg with
  | empty => simp
  | root h x hx ih =>
    rintro u (rfl | hu)
    · rw [Function.update_self,sub_self]
      exact Submodule.zero_mem _
    rw [Function.update_of_ne (show u ≠ x by rintro rfl; contradiction)]
    exact ih _ hu
  | @child _ _ H g x y e hx hy he ih =>
    have hold := Submodule.span_mono (R := k) (Set.image_mono (f := c)
      (Set.subset_insert e H))
    rintro u (rfl | hu)
    · rw [Function.update_self]
      have hnew := Submodule.span_mono (R := k) (Set.image_mono (f := c)
        (show ({e} : Set E) ⊆ insert e H from Set.singleton_subset_iff.mpr (.inl rfl)))
      simpa only [sub_add_sub_cancel] using
        Submodule.add_mem _ (hnew (h.along he)) (hold (ih y hy))
    rw [Function.update_of_ne (show u ≠ x by rintro rfl; contradiction)]
    exact hold (ih _ hu)

/-- The two outputs of graph search and their algebraic specifications. -/
structure Result (D : Basis I k W) (c : E → W) (S : Set E)
    (q : State (Option I) E) : Prop where
  sub : q.kept ⊆ S
  indep : LinearIndepOn k c q.kept
  spans : c '' S ⊆ Submodule.span k (c '' q.kept)
  component : ∀ x y, q.label x = q.label y ↔
    vertex D x - vertex D y ∈ Submodule.span k (c '' S)

variable [Fintype (Option I)]

theorem Encodes.result (h : Encodes D c a b l) :
    Result D c {e | e ∈ l} (search a b l none) := by
  let q := search a b l none
  obtain ⟨hv,_,_,hall⟩ := search_done a b l none
  have ha (x) : x ∈ q.seen := by
    unfold q
    rw [hall]
    exact Set.mem_univ _
  have hc (e) (he : e ∈ l) : q.label (a e) = q.label (b e) :=
    hv.closed _ (ha _) _ (ha _) e ((mem_buckets _ _ _ _ _ _).mpr ⟨he,.inl ⟨rfl,rfl⟩⟩)
  have hj (x y) (he : q.label x = q.label y) :
      vertex D x - vertex D y ∈ Submodule.span k (c '' q.kept) := by
    have hu := hv.grew.paths h x (ha x)
    have hw := hv.grew.paths h y (ha y)
    unfold q at he
    rw [he] at hu
    simpa only [sub_sub_sub_cancel_right] using Submodule.sub_mem _ hu hw
  have hsub : q.kept ⊆ {e | e ∈ l} := fun e he => (hv.grew.inside e he).1
  refine ⟨hsub,hv.grew.independent h,?_,?_⟩
  · rintro _ ⟨e,he,rfl⟩
    rw [h e he]
    exact hj _ _ (hc _ he)
  · intro x y
    exact ⟨fun eq => Submodule.span_mono (Set.image_mono hsub) (hj _ _ eq),
      h.potential q.label (fun e he => ⟨he,hc e he⟩)⟩

end TopComb.TowerTraversal
