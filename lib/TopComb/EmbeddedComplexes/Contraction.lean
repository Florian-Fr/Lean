module

public import TopComb.StellarMoves.ManifoldMoves
public import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.SideCollar

/-!
# The contraction of an edge

The contraction of the edge `av` of a simplicial complex `K` to `v` replaces the vertex `a` by `v`
in all faces.

If the link of `a` is a combinatorial sphere and every common face of the links of `a` and `v` is a
face of the link of the edge `av` (the *link condition*), then the contraction is stellar
equivalent to `K`. The proof does not use the union of the two closed stars. Let `D` be the ball
that is left of the link of `a` after the deletion of `v`; its boundary is the link of `av`. Then
`K` is the union of the faces without `a`, of the cone `a * D` and of `av * ∂D`, and the
contraction is the union of the faces without `a` and of the cone `v * D`. The collar theorem
`PreAbstractSimplicialComplex.sideCollar_stellarEquivalent` compares these two complexes.

* `TopComb.EmbeddedComplexes.edgeContraction K a v`: the contraction of the edge `av` to `v`.
* `TopComb.EmbeddedComplexes.stellarEquivalent_edgeContraction`: the comparison on an infinite
  vertex type, `stellarEquivalentUpToRelabeling_edgeContraction` on an arbitrary vertex type.
* `TopComb.EmbeddedComplexes.isCombinatorialSphere_edgeContraction`,
  `TopComb.EmbeddedComplexes.isClosedManifold_edgeContraction`: contractions of edges with the link
  condition preserve combinatorial spheres and closed combinatorial manifolds.

## References

* E. Nevo, *Higher minors and Van Kampen's obstruction*, arXiv:math/0602531, for closed piecewise
  linear manifolds.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TopComb.StellarMoves

namespace TopComb.EmbeddedComplexes

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {K : PreAbstractSimplicialComplex ι}
  {σ τ : Finset ι} {a v : ι} {m n : ℕ}

/-- The **contraction of the edge** `av` to `v`: the vertex `a` is replaced by `v`. -/
def edgeContraction (K : PreAbstractSimplicialComplex ι) (a v : ι) :
    PreAbstractSimplicialComplex ι :=
  K.map (Function.update id a v)

theorem image_update_of_notMem (ha : a ∉ σ) : σ.image (Function.update id a v) = σ := by
  conv_rhs => rw [← image_id (s := σ)]
  exact image_congr fun x hx => Function.update_of_ne (ne_of_mem_of_not_mem hx ha) _ _

theorem image_update_of_mem (ha : a ∈ σ) :
    σ.image (Function.update id a v) = insert v (σ.erase a) := by
  conv_lhs => rw [← insert_erase ha]
  rw [image_insert, Function.update_self, image_update_of_notMem (notMem_erase a σ)]

theorem mem_edgeContraction_iff (hav : a ≠ v) : τ ∈ edgeContraction K a v ↔
    a ∉ τ ∧ (τ ∈ K ∨ v ∈ τ ∧ insert a (τ.erase v) ∈ K) := by
  rw [edgeContraction, mem_map_iff]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    by_cases ha : a ∈ σ
    · rw [image_update_of_mem ha]
      refine ⟨by simp [hav], ?_⟩
      by_cases hv : v ∈ σ
      · have hv' : v ∈ σ.erase a := mem_erase.2 ⟨hav.symm, hv⟩
        rw [insert_eq_of_mem hv']
        exact .inl (mem_of_subset hσ (erase_subset _ _) ⟨v, hv'⟩)
      · refine .inr ⟨mem_insert_self _ _, ?_⟩
        rwa [erase_insert fun h => hv (mem_of_mem_erase h), insert_erase ha]
    · rw [image_update_of_notMem ha]
      exact ⟨ha, .inl hσ⟩
  · rintro ⟨ha, h | ⟨hv, h⟩⟩
    · exact ⟨τ, h, image_update_of_notMem ha⟩
    · refine ⟨_, h, ?_⟩
      rw [image_update_of_mem (mem_insert_self _ _),
        erase_insert fun h => ha (mem_of_mem_erase h), insert_erase hv]

/-- An injective relabeling of the vertices commutes with the contraction. -/
theorem map_edgeContraction {f : ι → κ} (hf : Function.Injective f) :
    (edgeContraction K a v).map f = edgeContraction (K.map f) (f a) (f v) := by
  rw [edgeContraction, edgeContraction, PreAbstractSimplicialComplex.map_map,
    PreAbstractSimplicialComplex.map_map]
  refine congrArg (K.map ·) (funext fun x => ?_)
  by_cases hx : x = a
  · simp [hx]
  · simp [Function.update_of_ne hx, Function.update_of_ne (hf.ne hx)]

/-- The boundary of the ball that is left of a combinatorial sphere after the deletion of a vertex
is the link of this vertex. -/
theorem ballBoundary_deletion (hK : IsCombinatorialSphere K n) (hv : ({v} : Finset ι) ∈ K) :
    ballBoundary (deletion K {v}) n = link K {v} := by
  cases n with
  | zero =>
    rw [ballBoundary_zero]
    refine (eq_bot_iff.2 fun ρ hρ => ?_).symm
    have hρ : ρ ∈ link K {v} := hρ
    obtain ⟨h1, h2, h3⟩ := mem_link.1 hρ
    obtain ⟨w, hw⟩ := dimension_le_zero_iff.1 hK.isCombinatorialManifold.dimension_le _ h3
    have h4 : v ∈ ({w} : Finset ι) := hw ▸ mem_union_right _ (mem_singleton_self v)
    obtain ⟨x, hx⟩ := nonempty_of_mem h1
    have h5 : x ∈ ({w} : Finset ι) := hw ▸ mem_union_left _ hx
    rw [mem_singleton] at h4 h5
    exact disjoint_singleton_right.1 h2 (h4.trans h5.symm ▸ hx)
  | succ n =>
    rw [ballBoundary_of_ne_zero _ n.succ_ne_zero, pseudomanifoldBoundary_eq_manifoldBoundary
      (isCombinatorialBall_deletion_singleton hK hv).isCombinatorialManifold (by omega)]
    exact IsConedManifold.manifoldBoundary_deletion ⟨hK.finite_faces, hv, fun w _ hw =>
      .inr ⟨n, rfl, hK.isCombinatorialSphere_link_singleton hw⟩⟩

theorem mem_disjJoin_point_iff {D : PreAbstractSimplicialComplex ι} (ha : ({a} : Finset ι) ∉ D) :
    τ ∈ disjJoin (point a) D ↔ τ = {a} ∨ τ ∈ D ∨ a ∈ τ ∧ τ.erase a ∈ D := by
  have ha' : ∀ {β}, β ∈ D → a ∉ β := fun hβ h =>
    ha (mem_of_subset hβ (singleton_subset_iff.2 h) (singleton_nonempty a))
  rw [mem_disjJoin_iff, mem_point]
  refine or_congr_right (or_congr_right ⟨?_, fun ⟨h1, h2⟩ => ?_⟩)
  · rintro ⟨α, hα, β, hβ, rfl⟩
    rw [mem_point] at hα
    subst hα
    rw [singleton_union, erase_insert (ha' hβ)]
    exact ⟨mem_insert_self _ _, hβ⟩
  · exact ⟨{a}, mem_point.2 rfl, _, h2, by rw [singleton_union, insert_erase h1]⟩

/-- **Contraction of an edge** (E. Nevo, arXiv:math/0602531). If the link of the vertex `a` is a
combinatorial sphere, and every common face of the links of `a` and `v` is a face of the link of the
edge `av`, then the contraction of `av` to `v` is stellar equivalent to `K`. -/
theorem stellarEquivalent_edgeContraction [Infinite ι] (hK : K.faces.Finite) (hav : a ≠ v)
    (he : ({a, v} : Finset ι) ∈ K) (ha : IsCombinatorialSphere (link K {a}) n)
    (hl : ∀ τ ∈ link K {a}, τ ∈ link K {v} → τ ∈ link K {a, v}) :
    StellarEquivalent K (edgeContraction K a v) := by
  have hvA : ({v} : Finset ι) ∈ link K {a} := by
    rw [mem_link, disjoint_singleton]
    refine ⟨mem_of_subset he (by simp) (singleton_nonempty v), hav.symm, ?_⟩
    rwa [union_comm, singleton_union]
  have hD := isCombinatorialBall_deletion_singleton ha hvA
  have hbd := ballBoundary_deletion ha hvA
  set D := deletion (link K {a}) {v} with hDdef
  have mD : ∀ {ρ : Finset ι}, ρ ∈ D ↔ a ∉ ρ ∧ v ∉ ρ ∧ ρ.Nonempty ∧ insert a ρ ∈ K := by
    intro ρ
    rw [hDdef, mem_deletion_singleton, mem_link, disjoint_singleton_right, union_comm,
      singleton_union]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h2, h4, nonempty_of_mem h1, h3⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨mem_of_subset h4 (subset_insert _ _) h3, h1, h4⟩, h2⟩
  have mB : ∀ {ρ : Finset ι}, ρ ∈ ballBoundary D n ↔
      a ∉ ρ ∧ v ∉ ρ ∧ ρ.Nonempty ∧ insert a (insert v ρ) ∈ K := by
    intro ρ
    rw [hbd, mem_link, disjoint_singleton_right, union_comm, singleton_union, mem_link, mem_link,
      disjoint_singleton_right, disjoint_singleton_right, union_comm, singleton_union, union_comm,
      singleton_union, mem_insert, not_or]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩; exact ⟨h2, h4, nonempty_of_mem h1, h7⟩
    · rintro ⟨h1, h2, h3, h4⟩
      have h5 : insert v ρ ∈ K := mem_of_subset h4 (subset_insert _ _) (insert_nonempty _ _)
      have h6 : insert a ρ ∈ K := mem_of_subset h4
        (insert_subset_insert _ (subset_insert _ _)) (insert_nonempty _ _)
      exact ⟨⟨mem_of_subset h5 (subset_insert _ _) h3, h1, h6⟩, h2, h5, ⟨hav, h1⟩, h4⟩
  have hDF : D ≤ deletion K {a} := fun ρ hρ => by
    have hρ := mD.1 hρ
    exact mem_deletion_singleton.2 ⟨mem_of_subset hρ.2.2.2 (subset_insert _ _) hρ.2.2.1, hρ.1⟩
  have haF : ({a} : Finset ι) ∉ deletion K {a} := fun h =>
    (mem_deletion_singleton.1 h).2 (mem_singleton_self a)
  have hvD : ({v} : Finset ι) ∉ D := fun h => (mD.1 h).2.1 (mem_singleton_self v)
  have key := sideCollar_stellarEquivalent (K₁ := ⊥) hD
    (hK.subset fun ρ (hρ : ρ ∈ deletion K {a}) => (mem_deletion_singleton.1 hρ).1)
    Set.finite_empty (by rwa [disjJoin_bot_left]) (bot_inf_eq _) (w := v) (q := a)
    (by rwa [bot_sup_eq]) (by rwa [sup_bot_eq]) hav.symm (fun τ hτ hvτ => by
      have h1 := mD.1 hτ
      rw [hbd]
      refine mem_link.2 ⟨(mem_deletion_singleton.1 hτ).1, disjoint_singleton_right.2 h1.2.1, ?_⟩
      have h2 : τ ∈ link K {a, v} := by
        refine hl τ (mem_deletion_singleton.1 hτ).1 (mem_link.2 ?_)
        have h3 := (mem_deletion_singleton.1 hvτ).1
        rw [union_comm, singleton_union]
        exact ⟨mem_of_subset h3 (subset_insert _ _) h1.2.2.1, disjoint_singleton_right.2 h1.2.1,
          h3⟩
      have h4 := (mem_link.1 h2).2.2
      have h5 : τ ∪ {a, v} = insert a (τ ∪ {v}) := by ext; simp
      rw [h5] at h4
      refine mem_link.2 ⟨mem_of_subset h4 (subset_insert _ _) (h1.2.2.1.mono subset_union_left),
        ?_, ?_⟩
      · simp [hav, h1.1]
      · rwa [union_comm _ ({a} : Finset ι), singleton_union])
  rw [disjJoin_bot_left, disjJoin_bot_left] at key
  have e1 : deletion K {a} ⊔ disjJoin (point v) D = edgeContraction K a v := by
    refine SetLike.ext fun ρ => ?_
    rw [PreAbstractSimplicialComplex.mem_sup, mem_disjJoin_point_iff hvD, mem_edgeContraction_iff
      hav, mem_deletion_singleton]
    constructor
    · rintro (h | rfl | h | ⟨h1, h2⟩)
      · exact ⟨h.2, .inl h.1⟩
      · exact ⟨by simpa using hav, .inl (mem_of_subset he (by simp) (singleton_nonempty v))⟩
      · exact (mem_deletion_singleton.1 (hDF h)).symm.imp_right .inl
      · have h3 := mD.1 h2
        exact ⟨fun h => h3.1 (mem_erase.2 ⟨hav, h⟩), .inr ⟨h1, h3.2.2.2⟩⟩
    · rintro ⟨h1, h2 | ⟨h2, h3⟩⟩
      · exact .inl ⟨h2, h1⟩
      · rcases (ρ.erase v).eq_empty_or_nonempty with h4 | h4
        · exact .inr (.inl (by rw [← insert_erase h2, h4]; rfl))
        · exact .inr (.inr (.inr ⟨h2, mD.2 ⟨fun h => h1 (mem_of_mem_erase h), notMem_erase _ _, h4,
            h3⟩⟩))
  have e2 : deletion K {a} ⊔ (disjJoin (point a) D ⊔
      disjJoin (simplex {a, v}) (ballBoundary D n)) = K := by
    refine SetLike.ext fun ρ => ?_
    have haD : ({a} : Finset ι) ∉ D := fun h => (mD.1 h).1 (mem_singleton_self a)
    have hsub : ∀ {α}, α ∈ simplex {a, v} → α ∈ K := fun h =>
      mem_of_subset he (mem_simplex.1 h).2 (mem_simplex.1 h).1
    rw [PreAbstractSimplicialComplex.mem_sup, PreAbstractSimplicialComplex.mem_sup,
      mem_disjJoin_point_iff haD, mem_disjJoin_iff, mem_deletion_singleton]
    constructor
    · rintro (h | (rfl | h | ⟨h1, h2⟩) | (h | h | ⟨α, hα, β, hβ, rfl⟩))
      · exact h.1
      · exact mem_of_subset he (by simp) (singleton_nonempty a)
      · exact (mem_deletion_singleton.1 (hDF h)).1
      · have := (mD.1 h2).2.2.2
        rwa [insert_erase h1] at this
      · exact hsub h
      · exact (mem_deletion_singleton.1 (hDF (ballBoundary_le D n h))).1
      · refine mem_of_subset (mB.1 hβ).2.2.2 (union_subset (fun x hx => ?_) fun x hx => ?_)
          ((mem_simplex.1 hα).1.mono subset_union_left)
        · have := (mem_simplex.1 hα).2 hx
          simp only [mem_insert, mem_singleton] at this ⊢
          tauto
        · exact mem_insert_of_mem (mem_insert_of_mem hx)
    · intro h
      by_cases h1 : a ∈ ρ
      swap
      · exact .inl ⟨h, h1⟩
      refine .inr ?_
      by_cases h2 : v ∈ ρ
      · refine .inr ?_
        have h3 : insert a (insert v ((ρ.erase a).erase v)) = ρ := by
          rw [insert_erase (mem_erase.2 ⟨hav.symm, h2⟩), insert_erase h1]
        rcases ((ρ.erase a).erase v).eq_empty_or_nonempty with h4 | h4
        · refine .inl (mem_simplex.2 ⟨⟨a, h1⟩, ?_⟩)
          rw [← h3, h4]
          rfl
        · refine .inr (.inr ⟨{a, v}, mem_simplex.2 ⟨insert_nonempty _ _, Subset.rfl⟩, _,
            mB.2 ⟨fun h => notMem_erase a ρ (mem_of_mem_erase h), notMem_erase _ _, h4, ?_⟩, ?_⟩)
          · rwa [h3]
          · rw [insert_union, singleton_union, h3]
      · refine .inl ?_
        rcases (ρ.erase a).eq_empty_or_nonempty with h4 | h4
        · exact .inl (by rw [← insert_erase h1, h4]; rfl)
        · exact .inr (.inr ⟨h1, mD.2 ⟨notMem_erase _ _, fun h => h2 (mem_of_mem_erase h), h4, by
            rwa [insert_erase h1]⟩⟩)
  rw [e1, e2] at key
  exact key.symm

/-- `stellarEquivalent_edgeContraction` on an arbitrary vertex type: the contraction of an edge with
the link condition does not change the stellar type. -/
theorem stellarEquivalentUpToRelabeling_edgeContraction (hK : K.faces.Finite) (hav : a ≠ v)
    (he : ({a, v} : Finset ι) ∈ K) (ha : IsCombinatorialSphere (link K {a}) n)
    (hl : ∀ τ ∈ link K {a}, τ ∈ link K {v} → τ ∈ link K {a, v}) :
    StellarEquivalentUpToRelabeling K (edgeContraction K a v) := by
  have hf : Function.Injective (Sum.inl : ι → ι ⊕ ℕ) := Sum.inl_injective
  refine .of_map hf ?_
  rw [map_edgeContraction hf]
  refine (stellarEquivalent_edgeContraction (n := n) (finite_faces_map hK _) (hf.ne hav) ?_ ?_
    ?_).stellarEquivalentUpToRelabeling
  · exact mem_map_iff.2 ⟨_, he, by simp⟩
  · have := (isCombinatorialSphere_map_iff (n := n) hf).2 ha
    rwa [map_link _ hf, image_singleton] at this
  · have h1 := map_link (K := K) _ hf (σ := {a})
    have h2 := map_link (K := K) _ hf (σ := {v})
    have h3 := map_link (K := K) _ hf (σ := {a, v})
    rw [image_singleton] at h1 h2
    rw [image_insert, image_singleton] at h3
    rw [← h1, ← h2, ← h3]
    rintro τ hτ hτ'
    obtain ⟨ρ, hρ, rfl⟩ := mem_map_iff.1 hτ
    obtain ⟨ρ', hρ', h⟩ := mem_map_iff.1 hτ'
    obtain rfl := image_injective hf h
    exact mem_map_iff.2 ⟨_, hl _ hρ hρ', rfl⟩

/-- Stellar equivalence up to relabeling preserves closed manifolds. -/
theorem isClosedManifold_iff_of_stellarEquivalentUpToRelabeling
    {L : PreAbstractSimplicialComplex ι} (h : StellarEquivalentUpToRelabeling K L) :
    IsClosedManifold K m ↔ IsClosedManifold L m := by
  obtain ⟨f, g, h⟩ := h.exists_stellarEquivalent_map
  rw [← isClosedManifold_map_iff f.injective, ← isClosedManifold_map_iff g.injective]
  exact isClosedManifold_iff_of_stellarEquivalent h

/-- The link of a vertex on an edge of a closed manifold is a sphere. -/
theorem exists_isCombinatorialSphere_link (hK : IsClosedManifold K m) (hav : a ≠ v)
    (he : ({a, v} : Finset ι) ∈ K) : ∃ n, IsCombinatorialSphere (link K {a}) n := by
  refine (hK.link_eq_bot_or (mem_of_subset he (by simp) (singleton_nonempty a))).resolve_left
    fun h => ?_
  have : ({v} : Finset ι) ∈ link K {a} := mem_link.2 ⟨mem_of_subset he (by simp)
    (singleton_nonempty v), disjoint_singleton.2 hav.symm, by
      rwa [union_comm, singleton_union]⟩
  rw [h] at this
  exact this.elim

/-- **Contractions of edges preserve closed combinatorial manifolds and their stellar type**, and
hence the piecewise linear homeomorphism type, if every common face of the links of `a` and `v` is a
face of the link of the edge `av` (E. Nevo, arXiv:math/0602531). -/
theorem isClosedManifold_edgeContraction (hK : IsClosedManifold K m) (hav : a ≠ v)
    (he : ({a, v} : Finset ι) ∈ K)
    (hl : ∀ τ ∈ link K {a}, τ ∈ link K {v} → τ ∈ link K {a, v}) :
    IsClosedManifold (edgeContraction K a v) m ∧
      StellarEquivalentUpToRelabeling K (edgeContraction K a v) := by
  obtain ⟨n, hn⟩ := exists_isCombinatorialSphere_link hK hav he
  have h := stellarEquivalentUpToRelabeling_edgeContraction hK.finite_faces hav he hn hl
  exact ⟨(isClosedManifold_iff_of_stellarEquivalentUpToRelabeling h).1 hK, h⟩

/-- **Contractions of edges preserve combinatorial spheres** if every common face of the links of
`a` and `v` is a face of the link of the edge `av`. For the boundary of a triangle this link
condition does not hold. -/
theorem isCombinatorialSphere_edgeContraction (hK : IsCombinatorialSphere K m) (hav : a ≠ v)
    (he : ({a, v} : Finset ι) ∈ K)
    (hl : ∀ τ ∈ link K {a}, τ ∈ link K {v} → τ ∈ link K {a, v}) :
    IsCombinatorialSphere (edgeContraction K a v) m :=
  (isClosedManifold_edgeContraction (isClosedManifold_of_isCombinatorialSphere hK) hav he
    hl).2.isCombinatorialSphere_iff.1 hK

end TopComb.EmbeddedComplexes
