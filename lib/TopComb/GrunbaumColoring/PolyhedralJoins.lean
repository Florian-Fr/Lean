module

public import TopComb.GrunbaumColoring.JoinedEmbeddings

/-!
# Joining embeddings: vertices of degree four, and star products

* `TopComb.GrunbaumColoring.RotationSystem.IsCyclicOrderAt`: a list of the neighbours of a vertex
  in their cyclic order.
* `TopComb.GrunbaumColoring.IsVertexJoin.exists_rotationSystem_next`: embeddings of two graphs
  can be joined at two vertices of the same degree along any bijection of the neighbours that
  respects the cyclic orders.
* `TopComb.GrunbaumColoring.exists_rotationSystem_of_degree_four`: **joining two embeddings at
  vertices of degree four** (Lemma 1 of arXiv:2612.12823).
* `TopComb.GrunbaumColoring.IsStarProduct.hasPolyhedralEmbedding`: **every star product of two cubic
  graphs with polyhedral embeddings in the orientable surfaces of genera `g` and `g'` has a
  polyhedral embedding in the surface of genus `g + g'`** (Lemma 3 of arXiv:2612.12823).

## References

* G. Brinkmann, T. Tucker, N. Van Cleemput, *On the genera of polyhedral embeddings of cubic
  graphs*, Discrete Math. Theor. Comput. Sci. 23 (2021), no. 3, Lemma 11.
* A. Ulrigg, *Grünbaum's Edge-Coloring Conjecture Fails in Every Orientable Genus at Least Three*,
  arXiv:2612.12823v1, Lemmas 1 and 3.
-/

@[expose] public section

open Equiv.Perm

namespace TopComb.GrunbaumColoring

variable {V W U : Type*}

namespace RotationSystem

variable {G : SimpleGraph V} {R : RotationSystem G}

/-- The different vertices `x 0, x 1, …, x (n - 1)` are the neighbours of `z` **in cyclic order**:
the edge to `x (k + 1)` follows the edge to `x k`, with indices modulo `n`. -/
structure IsCyclicOrderAt {n : ℕ} [NeZero n] (R : RotationSystem G) (z : V) (x : Fin n → V) :
    Prop where
  /-- The vertices are different. -/
  injective : Function.Injective x
  /-- The vertices are the neighbours of `z`. -/
  adj_iff : ∀ w, G.Adj z w ↔ ∃ k, x k = w
  /-- The vertices are in cyclic order. -/
  next : ∀ (d : G.Dart) (k : Fin n), d.fst = z → d.snd = x k → (R.next d).snd = x (k + 1)

theorem FacesMeetOnlyAt.mirror {z : V} (h : R.FacesMeetOnlyAt z) :
    R.mirror.FacesMeetOnlyAt z := by
  intro F F' hF hz hz' he
  obtain ⟨d, rfl⟩ := exists_face_eq F
  obtain ⟨d', rfl⟩ := exists_face_eq F'
  -- the boundaries of the faces of the mirror image are the reversed boundaries
  have h1 : ∀ d, R.mirror.faceEdges (R.mirror.face d) = R.faceEdges (R.face d.symm) := by
    intro d
    ext e
    constructor
    · rintro ⟨d₁, h2, rfl⟩
      exact ⟨d₁.symm, face_eq_iff.2 (sameFace_mirror.1 (face_eq_iff.1 h2)), d₁.edge_symm⟩
    · rintro ⟨d₁, h2, rfl⟩
      refine ⟨d₁.symm, face_eq_iff.2 (sameFace_mirror.2 ?_), d₁.edge_symm⟩
      rw [SimpleGraph.Dart.symm_symm]
      exact face_eq_iff.1 h2
  have h3 : ∀ d, z ∈ R.mirror.faceVertices (R.mirror.face d) →
      z ∈ R.faceVertices (R.face d.symm) := by
    rintro d ⟨d₁, h2, rfl⟩
    have h4 : d₁.edge ∈ R.faceEdges (R.face d.symm) := h1 d ▸ ⟨d₁, h2, rfl⟩
    exact mem_faceVertices_of_edge h4 (Sym2.mem_mk_left _ _)
  rw [h1, h1] at he ⊢
  refine h _ _ (fun h2 => hF ?_) (h3 d hz) (h3 d' hz') he
  exact face_eq_iff.2 (sameFace_mirror.2 (face_eq_iff.1 h2))

end RotationSystem

/-- **Joining two embeddings at a vertex.** Let `K` and `L` be graphs in orientable surfaces of
genera `g` and `g'` such that every face is bounded by a cycle and two faces have at most one common
edge. Let `x 0, x 1, …` and `a 0, a 1, …` be the neighbours of the vertices `z` and `z'` in cyclic
order. If two faces of `L` at `z'` with no common edge at `z'` have no common edge, then the graph
obtained from `K - z` and `L - z'` by adding the edges between `x k` and `a k` has such an embedding
in the orientable surface of genus `g + g'`. The cyclic orders at the vertices of `K - z` are those
of the embedding of `K`. -/
theorem IsVertexJoin.exists_rotationSystem_next [Finite V] [Finite W] {K : SimpleGraph V} {z : V}
    {L : SimpleGraph W} {z' : W} {p : V → W} {q : W → V} {D : SimpleGraph U} {i : V → U}
    {j : W → U} (h : IsVertexJoin K z L z' p q D i j) {R : RotationSystem K} {S : RotationSystem L}
    {g g' n : ℕ} [NeZero n] (hg : R.HasGenus g) (hg' : S.HasGenus g') (hR : R.FacesAreCycles)
    (hR' : R.FacesShareAtMostOneEdge) (hS : S.FacesAreCycles) (hS' : S.FacesShareAtMostOneEdge)
    {x : Fin n → V} {a : Fin n → W} (hx : R.IsCyclicOrderAt z x) (ha : S.IsCyclicOrderAt z' a)
    (hp : ∀ k, p (x k) = a k) (hz : S.FacesMeetOnlyAt z') :
    ∃ T : RotationSystem D, T.HasGenus (g + g') ∧ T.FacesAreCycles ∧ T.FacesShareAtMostOneEdge ∧
      ∀ d hd, T.next (h.dartI d hd) = h.dartI (R.next d) (by rwa [R.fst_next]) := by
  -- the tube joins the first surface to the mirror image of the second
  have hr : h.ReversesOrder R S.mirror := by
    intro d e hd he hde
    have h1 : K.Adj z d.snd := by rw [← hd]; exact d.adj
    obtain ⟨k, hk⟩ := (hx.adj_iff _).1 h1
    rw [hx.next d k hd hk.symm, hp] at hde
    have h2 : (S.next.symm e).fst = z' := (S.mirror.fst_next e).trans he
    have h3 : L.Adj z' (S.next.symm e).snd := by rw [← h2]; exact (S.next.symm e).adj
    obtain ⟨l, hl⟩ := (ha.adj_iff _).1 h3
    have h4 := ha.next _ l h2 hl.symm
    rw [Equiv.apply_symm_apply, hde] at h4
    have h5 : k = l := add_right_cancel (ha.injective h4)
    change (S.next.symm e).snd = _
    rw [← hl, ← hk, hp, h5]
  have h1 : (K.neighborSet z).Nonempty := ⟨x 0, (hx.adj_iff _).2 ⟨0, rfl⟩⟩
  exact ⟨h.rotationSystem R S.mirror, hasGenus hr hR hS.mirror h1 hg hg'.mirror,
    facesAreCycles hr hR hS.mirror,
    facesShareAtMostOneEdge hr hR hS.mirror hR' (hS'.mirror hS) hz.mirror,
    h.next_dartI R S.mirror⟩

/-- **Joining two embeddings at vertices of degree four** (Lemma 1 of arXiv:2612.12823). Let `K` and
`L` be graphs embedded in the orientable surfaces of genera `g` and `g'` so that every face is
bounded by a cycle and two faces have at most one common edge. Let `z` and `z'` be vertices of `K`
and `L` with the neighbours `u₁, v₁, u₂, v₂` and `a₁, b₁, a₂, b₂` in cyclic order. If two faces of
`L` at `z'` with no common edge at `z'` have no common edge at all, then the graph `D` obtained from
`K - z` and `L - z'` by adding the edges `a₁u₁`, `a₂u₂`, `b₁v₁`, `b₂v₂` has such an embedding in the
orientable surface of genus `g + g'`. -/
theorem exists_rotationSystem_of_degree_four [Finite V] [Finite W] {K : SimpleGraph V}
    {L : SimpleGraph W} {R : RotationSystem K} {S : RotationSystem L} {g g' : ℕ}
    (hg : R.HasGenus g) (hg' : S.HasGenus g') (hR : R.FacesAreCycles)
    (hR' : R.FacesShareAtMostOneEdge) (hS : S.FacesAreCycles) (hS' : S.FacesShareAtMostOneEdge)
    {z u₁ v₁ u₂ v₂ : V} {z' a₁ b₁ a₂ b₂ : W} (hz : R.IsCyclicOrderAt z ![u₁, v₁, u₂, v₂])
    (hz' : S.IsCyclicOrderAt z' ![a₁, b₁, a₂, b₂]) (hL : S.FacesMeetOnlyAt z')
    {p : V → W} {q : W → V} {D : SimpleGraph U} {i : V → U} {j : W → U}
    (hD : IsVertexJoin K z L z' p q D i j) (hu₁ : p u₁ = a₁) (hu₂ : p u₂ = a₂) (hv₁ : p v₁ = b₁)
    (hv₂ : p v₂ = b₂) :
    ∃ T : RotationSystem D, T.HasGenus (g + g') ∧ T.FacesAreCycles ∧
      T.FacesShareAtMostOneEdge := by
  have hk : ∀ k, p ((![u₁, v₁, u₂, v₂] : Fin 4 → V) k) = (![a₁, b₁, a₂, b₂] : Fin 4 → W) k := by
    intro k
    fin_cases k
    · exact hu₁
    · exact hv₁
    · exact hu₂
    · exact hv₂
  obtain ⟨T, h1, h2, h3, -⟩ := hD.exists_rotationSystem_next hg hg' hR hR' hS hS' hz hz' hk hL
  exact ⟨T, h1, h2, h3⟩

/-- At vertices of degree three, a bijection between the neighbours preserves or reverses the
cyclic order. -/
theorem IsVertexJoin.reversesOrder_or [Finite V] [Finite W] {G : SimpleGraph V} {v : V}
    {H : SimpleGraph W} {w : W} {p : V → W} {q : W → V} {D : SimpleGraph U} {i : V → U} {j : W → U}
    (h : IsVertexJoin G v H w p q D i j) (hG : IsCubic G) (hH : IsCubic H) (R : RotationSystem G)
    (S : RotationSystem H) : h.ReversesOrder R S ∨ h.ReversesOrder R S.mirror := by
  obtain ⟨x, hx⟩ : (G.neighborSet v).Nonempty := by
    rw [← Set.ncard_pos (hG.finite_neighborSet v), hG v]
    decide
  -- the image of a dart at `v`
  have hadj : ∀ d : G.Dart, d.fst = v → H.Adj w (p d.snd) := fun d hd =>
    (h.map_p _ (hd ▸ d.adj)).1
  have hext : ∀ d d' : G.Dart, d.fst = v → d'.fst = v → p d.snd = p d'.snd → d = d' := by
    intro d d' hd hd' he
    refine SimpleGraph.Dart.ext _ _ (Prod.ext (hd.trans hd'.symm) ?_)
    have h1 : G.Adj v d.snd := by rw [← hd]; exact d.adj
    have h2 : G.Adj v d'.snd := by rw [← hd']; exact d'.adj
    exact (h.map_p _ h1).2.symm.trans ((congrArg q he).trans (h.map_p _ h2).2)
  let e : ∀ d : G.Dart, d.fst = v → H.Dart := fun d hd => ⟨(w, p d.snd), hadj d hd⟩
  have he : ∀ d hd d' hd', e d hd = e d' hd' → d = d' := fun d hd d' hd' h1 =>
    hext d d' hd hd' (congrArg (fun d => d.snd) h1)
  let d₀ : G.Dart := ⟨(v, x), hx⟩
  let d₁ := R.next d₀
  let d₂ := R.next d₁
  have hd₀ : d₀.fst = v := rfl
  have hd₁ : d₁.fst = v := R.fst_next _
  have hd₂ : d₂.fst = v := (R.fst_next _).trans hd₁
  obtain ⟨h1, h2, h3, h4⟩ := R.cubic_darts hG d₀
  have h5 : d₂ ≠ d₁ := fun h6 => h1 (R.next.injective h6)
  obtain ⟨-, -, h3', h4'⟩ := S.cubic_darts hH (e d₀ hd₀)
  -- it suffices to consider the three darts at `v`
  have key : ∀ Q : RotationSystem H, Q.next (e d₁ hd₁) = e d₀ hd₀ → Q.next (e d₂ hd₂) = e d₁ hd₁ →
      Q.next (e d₀ hd₀) = e d₂ hd₂ → h.ReversesOrder R Q := by
    intro Q q1 q2 q0 d f hd hf hdf
    have h6 : ∀ d' hd', (R.next d).snd = d'.snd → f = e d' hd' := fun d' hd' h7 =>
      SimpleGraph.Dart.ext _ _ (Prod.ext hf (by rw [hdf, h7]))
    rcases h4 d hd with rfl | rfl | rfl
    · rw [h6 d₁ hd₁ rfl, q1]
    · rw [h6 d₂ hd₂ rfl, q2]
    · rw [h6 d₀ hd₀ (by rw [h3]), q0]
  have c1 := h4' (e d₁ hd₁) rfl
  have c2 := h4' (e d₂ hd₂) rfl
  have n01 : e d₁ hd₁ ≠ e d₀ hd₀ := fun h6 => h1 (he d₁ hd₁ d₀ hd₀ h6)
  have n02 : e d₂ hd₂ ≠ e d₀ hd₀ := fun h6 => h2 (he d₂ hd₂ d₀ hd₀ h6)
  have n12 : e d₂ hd₂ ≠ e d₁ hd₁ := fun h6 => h5 (he d₂ hd₂ d₁ hd₁ h6)
  replace c1 := c1.resolve_left n01
  replace c2 := c2.resolve_left n02
  rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2
  · exact absurd (c2.trans c1.symm) n12
  · refine .inr (key _ ?_ ?_ ?_) <;> rw [RotationSystem.mirror_next, Equiv.symm_apply_eq]
    · exact c1
    · rw [c1, c2]
    · rw [c2, h3']
  · refine .inl (key _ ?_ ?_ ?_)
    · rw [c1, h3']
    · rw [c1, c2]
    · exact c2.symm
  · exact absurd (c2.trans c1.symm) n12

/-- **Star products of polyhedral embeddings** (Lemma 3 of arXiv:2612.12823; G. Brinkmann,
T. Tucker, N. Van Cleemput). Let `G` and `H` be cubic graphs with polyhedral embeddings in the
orientable surfaces of genera `g` and `g'`. Then every star product of `G` and `H` has a polyhedral
embedding in the orientable surface of genus `g + g'`. -/
theorem IsStarProduct.hasPolyhedralEmbedding [Finite V] [Finite W] {G : SimpleGraph V} {v : V}
    {H : SimpleGraph W} {w : W} {D : SimpleGraph U} (h : IsStarProduct G v H w D) (hG : IsCubic G)
    (hH : IsCubic H) {g g' : ℕ} (hg : HasPolyhedralEmbedding G g)
    (hg' : HasPolyhedralEmbedding H g') : HasPolyhedralEmbedding D (g + g') := by
  have hD := h.isCubic hG hH
  obtain ⟨p, q, i, j, h⟩ := h
  have := h.finite
  obtain ⟨R, hR, hR'⟩ := hg
  obtain ⟨S, hS, hS'⟩ := hg'
  have hv : (G.neighborSet v).Nonempty := by
    rw [← Set.ncard_pos (hG.finite_neighborSet v), hG v]
    decide
  rcases h.reversesOrder_or hG hH R S with hr | hr
  · exact ⟨h.rotationSystem R S, IsVertexJoin.hasGenus hr hR'.1 hS'.1 hv hR hS,
      RotationSystem.isPolyhedral_of_isCubic hD (IsVertexJoin.facesAreCycles hr hR'.1 hS'.1)
        (IsVertexJoin.facesShareAtMostOneEdge hr hR'.1 hS'.1 hR'.shareAtMostOneEdge
          hS'.shareAtMostOneEdge (S.facesMeetOnlyAt_of_isCubic hH w))⟩
  · exact ⟨h.rotationSystem R S.mirror, IsVertexJoin.hasGenus hr hR'.1 hS'.1.mirror hv hR hS.mirror,
      RotationSystem.isPolyhedral_of_isCubic hD (IsVertexJoin.facesAreCycles hr hR'.1 hS'.1.mirror)
        (IsVertexJoin.facesShareAtMostOneEdge hr hR'.1 hS'.1.mirror hR'.shareAtMostOneEdge
          (hS'.shareAtMostOneEdge.mirror hS'.1) (S.mirror.facesMeetOnlyAt_of_isCubic hH w))⟩

end TopComb.GrunbaumColoring
