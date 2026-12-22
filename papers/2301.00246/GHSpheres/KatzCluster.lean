module

public import GHSpheres.KatzBase
public import GHSpheres.KatzExchange
public import GHSpheres.KatzEdge

@[expose] public section

/-!
# The cluster relation for a simplex containing zero

For Remark 5.7 of arXiv:2301.00246, each vertex is close to a unique representative in
any tetrahedral subface about zero. Exchanging the vertex with that representative
preserves the tetrahedron condition. Thus closeness is transitive on the simplex.
-/

noncomputable section
namespace GHSpheres.Katz

open Finset
open scoped Classical RealInnerProductSpace

local notation "E" => EuclideanSpace ℝ (Fin 3)

variable {A T : Finset E}

theorem Close.symm {x y : E} (h : Close x y) : Close y x := by
  rwa [Close, real_inner_comm x y]

theorem Small.close_self (h : Small A) (x : E) (hx : x ∈ A) : Close x x := by
  rw [Close, real_inner_self_eq_norm_sq, h.unit x hx, one_pow]
  linarith [cutoff_lt_half]

theorem Small.of_subset (h : Small A) (hs : T ⊆ A) : Small T :=
  ⟨fun x hx => h.unit x (hs hx), fun x hx y hy => h.dot x (hs hx) y (hs hy)⟩

/-- Distinct vertices of a tetrahedron about zero lie in distinct clusters. -/
theorem Base.eq_of_close (b : Base A T) (h : Small A) {x y : E}
    (hx : x ∈ T) (hy : y ∈ T) (hxy : Close x y) : x = y := by
  by_contra hne
  have ht := h.of_subset b.sub
  have he := tetra_abs ht.unit ht.dot b.zero b.card x hx y hy hne
  exact (abs_lt.mp he).2.not_ge hxy

private theorem replacement (h : Small A) (b : Base A T) (x : E) (hx : x ∈ A) :
    ∃ a ∈ T, Base A (insert x (T.erase a)) := by
  by_cases he : x ∈ T
  · exact ⟨x, he, by rwa [insert_erase he]⟩
  have ht := h.of_subset b.sub
  obtain ⟨a, ha, hz⟩ := exchange ht.unit ht.half b.zero b.card x he
  refine ⟨a, ha, insert_subset hx ((erase_subset a T).trans b.sub), ?_, hz⟩
  have hn : x ∉ T.erase a := fun hm => he (mem_of_mem_erase hm)
  rw [card_insert_of_notMem hn, card_erase_of_mem ha, b.card]

variable (pack : ∀ B : Finset E, Small B → B.card = 5 →
    ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ Close x y)
    (h : Small A) (b : Base A T)

include pack h b

/-- Packing finds a close pair in the union with a vertex outside the tetrahedron. -/
private theorem close_exists (x : E) (hx : x ∈ A) : ∃ a ∈ T, Close a x := by
  by_cases hxt : x ∈ T
  · exact ⟨x, hxt, h.close_self x hx⟩
  have ht : insert x T ⊆ A := insert_subset hx b.sub
  obtain ⟨a, ha, c, hc, hn, he⟩ := pack (insert x T) (h.of_subset ht)
    (by rw [card_insert_of_notMem hxt, b.card])
  rcases mem_insert.mp ha with rfl | haT
  · exact ⟨c, (mem_insert.mp hc).resolve_left (Ne.symm hn), he.symm⟩
  rcases mem_insert.mp hc with hcx | hcT
  · exact ⟨a, haT, hcx ▸ he⟩
  exact (hn (b.eq_of_close h haT hcT he)).elim

omit pack in
/-- Exchanging a representative for any vertex in its own cluster preserves the base. -/
theorem base_replace (a x : E) (ha : a ∈ T) (hx : x ∈ A) (hax : Close a x) :
    Base A (insert x (T.erase a)) := by
  obtain ⟨c, hc, hr⟩ := replacement h b x hx
  by_cases he : a = c
  · rwa [he]
  have hm := mem_erase.mpr ⟨he, ha⟩
  have e := hr.eq_of_close h (mem_insert_of_mem hm) (mem_insert_self _ _) hax
  subst a
  have hu := congrArg Finset.card (insert_eq_of_mem hm)
  rw [hr.card, card_erase_of_mem hc, b.card] at hu
  contradiction

/-- A tetrahedron about zero meets the cluster of each vertex exactly once. -/
theorem close_unique (x : E) (hx : x ∈ A) : ∃! a : E, a ∈ T ∧ Close a x := by
  obtain ⟨a, ha, hax⟩ := close_exists pack h b x hx
  refine ⟨a, ⟨ha, hax⟩, ?_⟩
  rintro y ⟨hy, hyx⟩
  by_contra hn
  have hr := base_replace h b a x ha hx hax
  have hm := mem_erase.mpr ⟨hn, hy⟩
  have e := hr.eq_of_close h (mem_insert_of_mem hm) (mem_insert_self _ _) hyx
  subst y
  exact hn (b.eq_of_close h hy ha hax.symm)

/-- Closeness is transitive in a simplex containing a tetrahedron about zero. -/
theorem close_trans (x y z : E) (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hxy : Close x y) (hyz : Close y z) : Close x z := by
  obtain ⟨a, -, hb⟩ := replacement h b y hy
  have hmy := mem_insert_self y (T.erase a)
  have hc := base_replace h hb y x hmy hx hxy.symm
  obtain ⟨w, hw, hwz⟩ := close_exists pack h hc z hz
  rcases mem_insert.mp hw with rfl | hw
  · exact hwz
  obtain ⟨hn, hm⟩ := mem_erase.mp hw
  exact (hn ((close_unique pack h hb z hz).unique ⟨hm, hwz⟩ ⟨hmy, hyz⟩)).elim

end GHSpheres.Katz
