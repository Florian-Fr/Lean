module

public import TopComb.TowerTraversal.Run

/-!
# Incidence span and forest independence

A potential normalized to vanish at the graveyard is constant along
the span of columns on which it vanishes. To prove independence,
separate a newly discovered vertex from the labels already reached.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerTraversal

open TopComb.TowerBases TopComb.ForestResolution

variable {k : Type} [Field k] {I W E : Type u} [AddCommGroup W] [Module k W]
variable (D : Basis I k W) (c : E → W) (a b : E → Option I)

/-- The list is allowed to reference a proper subset of the column labels. -/
def Encodes (l : List E) := ∀ e ∈ l, c e = vertex D (a e) - vertex D (b e)

variable {D c a b} {l : List E}

theorem Encodes.potential (h : Encodes D c a b l)
    {C : Type*} (f : Option I → C) {K : Set E}
    (hs : ∀ e ∈ K, e ∈ l ∧ f (a e) = f (b e))
    {x y : Option I} (hx : vertex D x - vertex D y ∈ Submodule.span k (c '' K)) :
    f x = f y := by
  let g (v : Option I) : k := if f x = f v then 1 else 0
  let L := D.constr k (fun i => g (some i) - g none)
  have he (v : Option I) : L (vertex D v) = g v - g none := by
    cases v
    · rw [vertex,map_zero,sub_self]
    · exact Basis.constr_basis _ _ _ _
  have hd (v w : Option I) : L (vertex D v - vertex D w) = g v - g w := by
    rw [map_sub,he,he,sub_sub_sub_cancel_right]
  have hk : Submodule.span k (c '' K) ≤ LinearMap.ker L := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨e,he,rfl⟩
    obtain ⟨hel,heq⟩ := hs e he
    apply LinearMap.mem_ker.mpr
    rw [h e hel,hd]
    simp [g,heq]
  have hz := LinearMap.mem_ker.mp (hk hx)
  by_contra hn
  rw [hd] at hz
  simp [g,hn] at hz

/-- Either orientation of a retained edge can be used in its span. -/
theorem Encodes.along (h : Encodes D c a b l) {x y : Option I} {e : E}
    (he : (e,x) ∈ buckets a b l y) :
    vertex D x - vertex D y ∈ Submodule.span k (c '' ({e} : Set E)) := by
  obtain ⟨hl,h'⟩ := (mem_buckets _ _ _ _ _ _).mp he
  have hu : c e ∈ Submodule.span k (c '' ({e} : Set E)) :=
    Submodule.subset_span ⟨_,rfl,rfl⟩
  rw [h e hl] at hu
  rcases h' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simpa only [neg_sub] using Submodule.neg_mem _ hu
  exact hu

variable {S : Set (Option I)} {f : Option I → Option I} {K : Set E}

theorem Grew.inside (hg : Grew (buckets a b l) S f K) :
    ∀ e ∈ K, e ∈ l ∧ a e ∈ S ∧ b e ∈ S := by
  induction hg with
  | empty => simp
  | root h x hx ih =>
    intro e he
    obtain ⟨hl,ha,hb⟩ := ih _ he
    exact ⟨hl,.inr ha,.inr hb⟩
  | child h x y e hx hy he ih =>
    rintro d (rfl|hd)
    · obtain ⟨hl,h'⟩ := (mem_buckets _ _ _ _ _ _).mp he
      rcases h' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨hl,.inr hy,.inl rfl⟩
      exact ⟨hl,.inl rfl,.inr hy⟩
    obtain ⟨hl,ha,hb⟩ := ih _ hd
    exact ⟨hl,.inr ha,.inr hb⟩

theorem Grew.independent (hg : Grew (buckets a b l) S f K) (h : Encodes D c a b l) :
    LinearIndepOn k c K := by
  induction hg with
  | empty => simp
  | root _ _ _ ih => exact ih
  | @child T _ H g x y e hx hy he ih =>
    apply ih.insert
    intro hm
    obtain ⟨hl,hr⟩ := (mem_buckets _ _ _ _ _ _).mp he
    rw [h e hl] at hm
    have hs (d) (hd : d ∈ H) : d ∈ l ∧ (a d ∈ T) = (b d ∈ T) := by
      obtain ⟨hd',ha,hb⟩ := g.inside d hd
      exact ⟨hd',by simp [ha,hb]⟩
    have hk := h.potential (fun v => v ∈ T) hs hm
    rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hx (hk.mp hy)
    exact hx (hk.mpr hy)

end TopComb.TowerTraversal
