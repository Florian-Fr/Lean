module

public import TopComb.Leray.Basic
public import TopComb.Leray.VertexSequence

@[expose] public section

/-!
# Leray numbers and the links of the vertices

If the links of all vertices of a complex are `d`-Leray, the complex is `(d+1)`-Leray, by the
Mayer–Vietoris sequence of the deletion and the star of a vertex. This is the part on Leray numbers
of Lemma 2.4 of arXiv:2611.20820 (S. Selvaraja, *Collapsibility of Vietoris–Rips complexes of
hypercube graphs in codimension two*); for the theta-number see
`TopComb.Leray.thetaLE_of_forall_link`.

* `TopComb.Leray.IsLeray.of_forall_link`: the statement.
* `TopComb.Leray.lerayNumber_le_add_one_of_forall_link`: the same for the Leray numbers.
-/

open Finset TopComb.SetChain

namespace TopComb.Leray

variable {α : Type*} [LinearOrder α] {R : Type*} [CommRing R] {S : Set (Finset α)} {d : ℕ}

/-- If the links of all vertices are `d`-Leray, then the complex is `(d+1)`-Leray (Lemma 2.4 of
arXiv:2611.20820). -/
theorem IsLeray.of_forall_link (hS : IsLowerSet S)
    (h : ∀ v, {v} ∈ S → IsLeray R d (Leray.link S {v})) :
    IsLeray R (d + 1) S := by
  rw [isLeray_iff_acyc]
  intro W
  induction W using Finset.induction_on with
  | empty =>
    intro n hn z hz _
    refine ⟨0, by simp [supp_iff], ?_⟩
    have : z = 0 := by
      refine Finsupp.ext fun s => ?_
      by_contra hs
      obtain ⟨h1, h2⟩ := (supp_iff R).1 hz s hs
      rw [subset_empty.1 h1.2, card_empty] at h2
      omega
    rw [this, map_zero]
  | insert v W hv ih =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine acyc_of_boundsIn (v := v) (isLowerSet_induced hS _) ?_ (Acyc.boundsIn ?_ _)
    · have h1 : Leray.vertexDeletion (Leray.induced S (insert v W)) v = Leray.induced S W := by
        ext s
        simp only [mem_vertexDeletion, mem_induced]
        constructor
        · exact fun hs => ⟨hs.1.1, (subset_insert_iff_of_notMem hs.2).1 hs.1.2⟩
        · exact fun hs => ⟨⟨hs.1, hs.2.trans (subset_insert _ _)⟩, fun hc => hv (hs.2 hc)⟩
      rw [h1]
      exact ih (n + 1) hn
    · rw [vertexLink_induced_insert, vertexLink_eq_link]
      by_cases hvS : {v} ∈ S
      · exact (h v hvS).acyc W (by omega)
      · intro z hz _
        refine ⟨0, by simp [supp_iff], ?_⟩
        have : z = 0 := by
          refine Finsupp.ext fun s => ?_
          by_contra hs
          obtain ⟨h1, -⟩ := (supp_iff R).1 hz s hs
          exact hvS (hS subset_union_right (mem_link.1 h1.1).2)
        rw [this, map_zero]

/-- If the Leray numbers of the links of all vertices are at most `d`, the Leray number of the
complex is at most `d + 1`. -/
theorem lerayNumber_le_add_one_of_forall_link (hS : IsLowerSet S) {c : ℕ∞}
    (h : ∀ v, {v} ∈ S → lerayNumber R (link S {v}) ≤ c) : lerayNumber R S ≤ c + 1 := by
  rcases eq_or_ne c ⊤ with rfl | hc
  · simp
  · obtain ⟨d, rfl⟩ := ENat.ne_top_iff_exists.1 hc
    exact (IsLeray.of_forall_link hS fun v hv => lerayNumber_le_iff.1 (h v hv)).lerayNumber_le

end TopComb.Leray
