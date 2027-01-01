module

public import TopComb.SphereIndependence.Subdivision

/-!
# Joins of spheres with separated faces

Taking joins multiplies the number of selected faces that are pairwise in no
common simplex. This gives the base spheres for the lower bounds of arXiv:2608.05568.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex

namespace TopComb.SphereIndependence

variable {K L : PreAbstractSimplicialComplex ℕ} {a b : Finset ℕ}
  {A B : Finset (Finset ℕ)} {d e k l m n r s : ℕ}

private theorem vertex (ha : a ∈ K) {x : ℕ} (hx : x ∈ a) : {x} ∈ K :=
  (K.isRelLowerSet_faces ha).2 (singleton_subset_iff.2 hx) (singleton_nonempty _)

private theorem face_left (hd : Disjoint (Rigidity.vertices K) (Rigidity.vertices L))
    (ha : a ∈ disjJoin K L) (h : ∀ x ∈ a, {x} ∈ K) : a ∈ K := by
  have hdisj : ∀ s ∈ L, s ⊆ a → False := by
    intro s hs hsa
    obtain ⟨x, hx⟩ := (L.isRelLowerSet_faces hs).1
    exact Set.disjoint_left.1 hd (h x (hsa hx)) (vertex hs hx)
  rcases mem_disjJoin_iff.1 ha with ha | ha | ⟨u, _, v, hv, he⟩
  · exact ha
  · exact (hdisj _ ha Subset.rfl).elim
  exact (hdisj v hv (he ▸ subset_union_right)).elim

private theorem side (hd : Disjoint (Rigidity.vertices K) (Rigidity.vertices L))
    (hf : K.IsFlag) (h : ∀ ⦃t : Finset ℕ⦄, t.Nonempty → t ⊆ a → #t ≤ 2 → t ∈ disjJoin K L)
    [DecidablePred (fun x => ({x} : Finset ℕ) ∈ K)] :
    let t := a.filter fun x => ({x} : Finset ℕ) ∈ K
    t = ∅ ∨ t ∈ K := by
  intro t
  rcases t.eq_empty_or_nonempty with ht | ht
  · exact Or.inl ht
  refine Or.inr (isFlag_iff.1 hf ht fun u hu hut hc => ?_)
  exact face_left hd (h hu (hut.trans (filter_subset _ _)) hc)
    (fun x hx => (mem_filter.1 (hut hx)).2)

/-- The join of flag complexes on disjoint vertex sets is flag. -/
theorem flag_disjJoin (hd : Disjoint (Rigidity.vertices K) (Rigidity.vertices L))
    (hf : K.IsFlag) (hg : L.IsFlag) : (disjJoin K L).IsFlag := by
  classical
  refine isFlag_iff.2 fun a ha h => ?_
  have hl := side hd hf h
  have hr := side (a := a) hd.symm hg fun t ht hta hc => by
    rw [disjJoin_comm]
    exact h ht hta hc
  let u := a.filter fun x => ({x} : Finset ℕ) ∈ K
  let v := a.filter fun x => ({x} : Finset ℕ) ∈ L
  have huv : u ∪ v = a := by
    apply Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _))
    intro x hx
    have hx' := singleton_mem_disjJoin_iff.1
      (h (singleton_nonempty x) (singleton_subset_iff.2 hx) (by simp))
    exact mem_union.2 (hx'.imp (fun h => mem_filter.2 ⟨hx, h⟩) fun h => mem_filter.2 ⟨hx, h⟩)
  apply mem_disjJoin_iff.2
  change u = ∅ ∨ u ∈ K at hl
  change v = ∅ ∨ v ∈ L at hr
  rw [← huv]
  rcases hl with hl | hl <;> rcases hr with hr | hr
  · exact (ha.ne_empty (by rw [← huv, hl, hr, empty_union])).elim
  · rw [hl, empty_union]
    exact .inr (.inl hr)
  · rw [hr, union_empty]
    exact .inl hl
  exact .inr (.inr ⟨_, hl, _, hr, rfl⟩)

/-- A pair of separated families gives a product family in the join. -/
theorem Separated.join (hA : Separated K A k) (hB : Separated L B l)
    (hd : Disjoint (Rigidity.vertices K) (Rigidity.vertices L)) :
    ∃ C, Separated (disjJoin K L) C (k + l) ∧ #C = #A * #B := by
  let f := fun p : Finset ℕ × Finset ℕ => p.1 ∪ p.2
  have hf (p) (hp : p ∈ A ×ˢ B) : f p ∈ disjJoin K L :=
    mem_disjJoin_iff.2 (.inr (.inr ⟨_, hA.mem _ (mem_product.1 hp).1,
      _, hB.mem _ (mem_product.1 hp).2, rfl⟩))
  have he (p) (hp : p ∈ A ×ˢ B) (q) (hq : q ∈ A ×ˢ B)
      (h : f p ∪ f q ∈ disjJoin K L) : p = q := by
    obtain ⟨ha, hb⟩ := mem_product.1 hp
    obtain ⟨ha', hb'⟩ := mem_product.1 hq
    have haK := hA.mem _ ha
    have haK' := hA.mem _ ha'
    have hbL := hB.mem _ hb
    have hbL' := hB.mem _ hb'
    dsimp [f] at h
    rw [union_union_union_comm] at h
    apply Prod.ext
    · by_contra hne
      apply hA.apart _ ha _ ha' hne
      apply face_left hd ((isRelLowerSet_faces _ h).2 subset_union_left
        ((K.isRelLowerSet_faces haK).1.mono subset_union_left))
      exact fun _ hx => (mem_union.1 hx).elim (vertex haK) (vertex haK')
    · by_contra hne
      apply hB.apart _ hb _ hb' hne
      rw [disjJoin_comm] at h
      apply face_left hd.symm ((isRelLowerSet_faces _ h).2 subset_union_right
        ((L.isRelLowerSet_faces hbL).1.mono subset_union_left))
      exact fun _ hx => (mem_union.1 hx).elim (vertex hbL) (vertex hbL')
  refine ⟨(A ×ˢ B).image f, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro c hc
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hc
    exact hf p hp
  · intro c hc
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hc
    obtain ⟨ha, hb⟩ := mem_product.1 hp
    have hdis : Disjoint p.1 p.2 := disjoint_left.2 fun _ hx hy =>
      Set.disjoint_left.1 hd (vertex (hA.mem _ ha) hx) (vertex (hB.mem _ hb) hy)
    exact (card_union_of_disjoint hdis).trans (congrArg₂ (· + ·) (hA.size _ ha) (hB.size _ hb))
  · intro c hc t ht hne h
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hc
    obtain ⟨q, hq, rfl⟩ := mem_image.1 ht
    exact hne (congrArg f (he p hp q hq h))
  · exact (card_image_of_injOn fun p hp q hq heq =>
      he p hp q hq (by rw [heq, union_idempotent]; exact hf q hq)).trans (card_product _ _)

/-- A flag `(d-1)`-sphere on `n` vertices carrying `r` separated faces of size `k`.
The labels may be chosen outside any finite set. -/
def Supports (d n r k : ℕ) : Prop :=
  ∀ E, ∃ K : PreAbstractSimplicialComplex ℕ, K.IsCombinatorialSphere (d - 1) ∧
    Avoids K E ∧ K.IsFlag ∧ K.faceCount 0 = n ∧ ∃ A, Separated K A k ∧ #A = r

/-- A join adds the numbers of vertices. The faces can be taken from the first
factor alone or from the product of the two families. -/
theorem Supports.join (hx : Supports d n r k) (hy : Supports e m s l)
    (hd : 0 < d) (he : 0 < e) (keep : Bool := false) :
    Supports (d + e) (n + m) (if keep then r else r * s) (if keep then k else k + l) := by
  intro E
  obtain ⟨K, hK, hKE, hf, hn, A, hA, ha⟩ := hx E
  have hfK := Rigidity.finite_vertices hK.finite_faces
  obtain ⟨L, hL, hLE, hg, hm, B, hB, hb⟩ := hy (E ∪ hfK.toFinset)
  have hdis : Disjoint (Rigidity.vertices K) (Rigidity.vertices L) :=
    Set.disjoint_left.2 fun v hv => hLE v (mem_union_right E (hfK.mem_toFinset.2 hv))
  have hinf : K ⊓ L = ⊥ := by
    apply eq_bot_iff.2
    intro a ha'
    obtain ⟨x, hx⟩ := (K.isRelLowerSet_faces ha'.1).1
    exact (Set.disjoint_left.1 hdis (vertex ha'.1 hx) (vertex ha'.2 hx)).elim
  refine ⟨disjJoin K L, ?_, ?_, flag_disjJoin hdis hf hg, ?_, ?_⟩
  · rw [show d + e - 1 = d - 1 + (e - 1) + 1 by omega]
    exact hK.disjJoin_of_inf_eq_bot hinf hL
  · exact fun v hv h => (singleton_mem_disjJoin_iff.1 h).elim (hKE v hv)
      (hLE v (mem_union_left _ hv))
  · have hv : Rigidity.vertices (disjJoin K L) = Rigidity.vertices K ∪ Rigidity.vertices L :=
      Set.ext fun _ => singleton_mem_disjJoin_iff
    rw [← Rigidity.ncard_vertices, hv, Set.ncard_union_eq hdis hfK
      (Rigidity.finite_vertices hL.finite_faces), Rigidity.ncard_vertices,
      Rigidity.ncard_vertices, hn, hm]

  · cases keep
    · obtain ⟨C, hC, hc⟩ := hA.join hB hdis
      exact ⟨C, hC, by simp [hc, ha, hb]⟩
    · refine ⟨A, ⟨fun a h => left_le_disjJoin K L (hA.mem a h), hA.size, ?_⟩, ha⟩
      intro a ha b hb hn h
      exact hA.apart a ha b hb hn (face_left hdis h fun _ hx =>
        (mem_union.1 hx).elim (vertex (hA.mem a ha)) (vertex (hA.mem b hb)))

end TopComb.SphereIndependence
