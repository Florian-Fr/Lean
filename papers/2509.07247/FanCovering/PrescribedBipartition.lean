module

public import FanCovering.Corollaries
public import TopComb.Index.BoxComplex

/-!
# Colorful complete bipartite subgraphs with prescribed shores

Theorem 3 of Simonyi and Tardos, *Colorful subgraphs in Kneser-like graphs*
(arXiv:math/0512019). In a point of the box complex, every coordinate attaining
the maximum is positive. For each color take the set on which a vertex of that
color attains the maximum on the left shore. Pull these sets back to the sphere
and apply Remark 3.10 of arXiv:2509.07247.
-/

@[expose] public section

open TopComb TopComb.Examples Finset

namespace FanCovering

variable {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}

/-- Choose one vertex of each color such that every pair of vertices of colors
on opposite sides of the prescribed bipartition is adjacent. -/
theorem prescribed_color_representatives (G : SimpleGraph V)
    (c : G.Coloring (Fin (d + 1))) (h : CoindexGE (BoxComplex.involution G) d)
    (S : Finset (Fin (d + 1))) :
    ∃ f : Fin (d + 1) ↪ V, (∀ i, c (f i) = i) ∧
      ∀ i ∈ S, ∀ j ∉ S, G.Adj (f i) (f j) := by
  classical
  obtain ⟨p, hp⟩ := h
  let A (i : Fin (d + 1)) : Set (Sphere d) :=
    ⋃ v : {v // c v = i}, {x | ∀ l, (p x).val l ≤ (p x).val (.inl v.val)}
  have hclosed (i) : IsClosed (A i) := by
    apply isClosed_iUnion_of_finite
    intro v
    simp only [Set.ofPred_forall]
    have hc (l : Signed.Label V) : Continuous fun x => (p x).val l :=
      (continuous_apply _).comp (continuous_subtype_val.comp p.continuous)
    exact isClosed_iInter fun l => isClosed_le (hc l) (hc _)
  have witness {x : Sphere d} {i} (hx : x ∈ A i) :
      ∃ v, c v = i ∧ (p x).val (.inl v) ≠ 0 := by
    obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hx
    refine ⟨v.val, v.property, ?_⟩
    intro hz
    have hall (l) : (p x).val l = 0 :=
      le_antisymm ((hv l).trans hz.le) ((p x).property.1.1 l)
    have := (p x).property.1.2
    simp [hall] at this
  have cross {x : Sphere d} {v w : V} (hv : (p x).val (.inl v) ≠ 0)
      (hw : (p (-x)).val (.inl w) ≠ 0) : G.Adj v w := by
    rw [hp, BoxComplex.flip_inl] at hw
    exact (p x).property.2 (.inl v) (.inr w) hv hw
  have hd (i) (x) (hx : x ∈ A i) : -x ∉ A i := by
    intro hn
    obtain ⟨v, hv, hv'⟩ := witness hx
    obtain ⟨w, hw, hw'⟩ := witness hn
    exact c.valid (cross hv' hw') (hv.trans hw.symm)
  have hcov (x) : ∃ i, x ∈ A i ∨ -x ∈ A i := by
    obtain ⟨v | v, _, hv⟩ := exists_max_image univ (p x).val univ_nonempty
    · exact ⟨c v, Or.inl (Set.mem_iUnion.mpr ⟨⟨v, rfl⟩, fun l => hv l (mem_univ _)⟩)⟩
    · refine ⟨c v, Or.inr (Set.mem_iUnion.mpr ⟨⟨v, rfl⟩, ?_⟩)⟩
      intro l
      rw [hp, BoxComplex.flip_inl]
      exact hv (Signed.flip V l) (mem_univ _)
  obtain ⟨y, hy, hy'⟩ := remark_3_10 (d := d) ⟨A, hclosed, hd, hcov⟩ S
  have hsel (i) : ∃ v, c v = i ∧ (p (if i ∈ S then y else -y)).val (.inl v) ≠ 0 := by
    split
    · exact witness (hy i ‹_›)
    · exact witness (hy' i ‹_›)
  choose f hf hpos using hsel
  have hfi : Function.Injective f := Function.LeftInverse.injective (g := c) hf
  refine ⟨⟨f, hfi⟩, hf, fun i hi j hj => ?_⟩
  exact cross (x := y) (by simpa [hi] using hpos i) (by simpa [hj] using hpos j)

/-- Theorem 3 of arXiv:math/0512019. For a proper coloring with d + 1 colors
and box complex of coindex at least d, every bipartition of the colors occurs
on a complete bipartite subgraph with each color represented once. -/
theorem prescribed_bipartition [DecidableEq V] (G : SimpleGraph V)
    (c : G.Coloring (Fin (d + 1))) (h : CoindexGE (BoxComplex.involution G) d)
    (S : Finset (Fin (d + 1))) :
    ∃ L R : Finset V, Disjoint L R ∧ L.card = S.card ∧ R.card = Sᶜ.card ∧
      L.image c = S ∧ R.image c = Sᶜ ∧ ∀ v ∈ L, ∀ w ∈ R, G.Adj v w := by
  obtain ⟨f, hc, hadj⟩ := prescribed_color_representatives G c h S
  have him (T : Finset (Fin (d + 1))) : (T.map f).image c = T := by
    ext i
    simp [hc]
  refine ⟨S.map f, Sᶜ.map f, ?_, card_map f, card_map f, him _, him _, ?_⟩
  · exact (disjoint_map f).mpr disjoint_compl_right
  · intro v hv w hw
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hv
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hw
    exact hadj i hi j (mem_compl.mp hj)

end FanCovering
