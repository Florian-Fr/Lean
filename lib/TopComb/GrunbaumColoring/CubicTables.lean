module

public import TopComb.GrunbaumColoring.RotationSystems

/-!
# Embeddings of cubic graphs given by tables

An embedding of a cubic graph with `n` vertices and `F` faces can be given by a list of the three
neighbours of each vertex in cyclic order. This file gives a finite test, with a number of steps
that is linear in `n` except for one comparison of all pairs of darts, for such a table to describe
a polyhedral embedding in the orientable surface of genus `g`.

* `TopComb.GrunbaumColoring.CubicTable`: the tables, with labels for the faces.
* `TopComb.GrunbaumColoring.CubicTable.IsValid`: the test.
* `TopComb.GrunbaumColoring.CubicTable.IsValid.isCubic`,
  `TopComb.GrunbaumColoring.CubicTable.IsValid.hasPolyhedralEmbedding`: the graph of a table that
  passes the test is cubic and has a polyhedral embedding.
-/

@[expose] public section

open Equiv.Perm

namespace TopComb.GrunbaumColoring

/-- The entry with the number `k` in the row `x` of a table of triples of numbers less than `m`. -/
def entry {n : ℕ} (m : ℕ) [NeZero m] (t : List (ℕ × ℕ × ℕ)) (x : Fin n) (k : Fin 3) : Fin m :=
  let r := t.getD x.val (0, 0, 0)
  Fin.ofNat m (if k.val = 0 then r.1 else if k.val = 1 then r.2.1 else r.2.2)

/-- A table for an embedding of a cubic graph on `Fin n` with `F` faces. The dart `(x, k)` is the
dart from `x` to its neighbour `nb x k`. -/
structure CubicTable (n F : ℕ) where
  /-- The neighbours `nb x 0, nb x 1, nb x 2` of the vertex `x` in cyclic order. -/
  nb : Fin n → Fin 3 → Fin n
  /-- The reversed dart of `(x, k)` is `(nb x k, back x k)`. -/
  back : Fin n → Fin 3 → Fin 3
  /-- The number of the face with the dart `(x, k)` on its boundary. -/
  label : Fin n → Fin 3 → Fin F
  /-- A dart on the boundary of each face. -/
  base : Fin F → Fin n × Fin 3
  /-- The number of steps from a dart to the dart `base` of its face. -/
  steps : Fin n → Fin 3 → ℕ
  /-- The distance of a vertex from the vertex `root`. -/
  rank : Fin n → ℕ
  /-- A vertex. -/
  root : Fin n

namespace CubicTable

variable {n F : ℕ} (M : CubicTable n F)

/-- The graph of a table. -/
def graph : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun x y => ∃ k, M.nb x k = y

instance : DecidableRel M.graph.Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ ((∃ k, M.nb x k = y) ∨ ∃ k, M.nb y k = x)))

/-- The reversed dart. -/
def rev (d : Fin n × Fin 3) : Fin n × Fin 3 := (M.nb d.1 d.2, M.back d.1 d.2)

/-- The next dart on the boundary of a face. -/
def step (d : Fin n × Fin 3) : Fin n × Fin 3 := (M.nb d.1 d.2, M.back d.1 d.2 + 1)

/-- The test for a table: the entries describe a connected cubic graph and the faces of an
embedding, the three faces at each vertex are different, and two faces have at most one common
edge. -/
structure IsValid : Prop where
  /-- The three neighbours are different. -/
  nb_injective : ∀ x k l, M.nb x k = M.nb x l → k = l
  /-- There are no loops. -/
  nb_ne : ∀ x k, M.nb x k ≠ x
  /-- The table `back` describes the reversed darts. -/
  nb_back : ∀ x k, M.nb (M.nb x k) (M.back x k) = x
  /-- The labels are constant along the boundary of a face. -/
  label_step : ∀ x k, M.label (M.step (x, k)).1 (M.step (x, k)).2 = M.label x k
  /-- Each step along the boundary reduces the distance to the dart `base`. -/
  steps_step : ∀ x k, M.steps x k = 0 ∧ M.base (M.label x k) = (x, k) ∨
    M.steps x k = M.steps (M.step (x, k)).1 (M.step (x, k)).2 + 1
  /-- Each label occurs. -/
  label_base : ∀ l, M.label (M.base l).1 (M.base l).2 = l
  /-- The three faces at a vertex are different. -/
  label_injective : ∀ x k l, M.label x k = M.label x l → k = l
  /-- Two faces have at most one common edge. -/
  share : ∀ x k y l, M.label x k = M.label y l →
    M.label (M.rev (x, k)).1 (M.rev (x, k)).2 = M.label (M.rev (y, l)).1 (M.rev (y, l)).2 →
      x = y ∧ k = l
  /-- Each vertex can be joined to the vertex `root`. -/
  rank_nb : ∀ x, x = M.root ∨ ∃ k, M.rank (M.nb x k) < M.rank x

namespace IsValid

variable {M} (h : M.IsValid)

include h

theorem adj_iff {x y : Fin n} : M.graph.Adj x y ↔ ∃ k, M.nb x k = y := by
  constructor
  · rintro ⟨-, h1 | ⟨k, rfl⟩⟩
    · exact h1
    · exact ⟨_, h.nb_back y k⟩
  · rintro ⟨k, rfl⟩
    exact ⟨(h.nb_ne x k).symm, .inl ⟨k, rfl⟩⟩

theorem isCubic : IsCubic M.graph := fun x => by
  have h1 : M.graph.neighborSet x = Set.range (M.nb x) := Set.ext fun y => h.adj_iff
  rw [h1, ← Set.image_univ, Set.ncard_image_of_injective _ fun k l => h.nb_injective x k l,
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem rev_rev (d : Fin n × Fin 3) : M.rev (M.rev d) = d := by
  have h1 := h.nb_back d.1 d.2
  refine Prod.ext h1 (h.nb_injective d.1 _ _ ?_)
  have h2 := h.nb_back (M.nb d.1 d.2) (M.back d.1 d.2)
  rwa [h1] at h2

/-- The darts of the graph of a table. -/
noncomputable def darts : Fin n × Fin 3 ≃ M.graph.Dart :=
  Equiv.ofBijective (fun d => ⟨(d.1, M.nb d.1 d.2), h.adj_iff.2 ⟨d.2, rfl⟩⟩) (by
    constructor
    · rintro ⟨x, k⟩ ⟨y, l⟩ he
      have h1 := congrArg (fun d => d.toProd) he
      obtain ⟨h2, h3⟩ := Prod.mk.inj h1
      obtain rfl : x = y := h2
      exact Prod.ext rfl (h.nb_injective _ _ _ h3)
    · rintro ⟨⟨x, y⟩, hxy⟩
      obtain ⟨k, hk⟩ := h.adj_iff.1 hxy
      exact ⟨(x, k), SimpleGraph.Dart.ext _ _ (Prod.ext rfl hk)⟩)

theorem darts_symm (d : Fin n × Fin 3) : (h.darts d).symm = h.darts (M.rev d) :=
  SimpleGraph.Dart.ext _ _ (Prod.ext rfl (h.nb_back d.1 d.2).symm)

/-- The rotation system of a table. -/
noncomputable def rotationSystem : RotationSystem M.graph where
  next := h.darts.permCongr ((Equiv.refl (Fin n)).prodCongr (Equiv.addRight (1 : Fin 3)))
  fst_next d := by
    obtain ⟨d, rfl⟩ := h.darts.surjective d
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rfl
  sameCycle d d' hd := by
    obtain ⟨⟨x, k⟩, rfl⟩ := h.darts.surjective d
    obtain ⟨⟨y, l⟩, rfl⟩ := h.darts.surjective d'
    obtain rfl : x = y := hd
    refine (sameCycle_congr h.darts (f := (Equiv.refl (Fin n)).prodCongr
      (Equiv.addRight (1 : Fin 3))) fun d => ?_).2 ?_
    · rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    · have h1 : ∀ k l : Fin 3, l = k ∨ l = k + 1 ∨ l = k + 1 + 1 := by decide
      rcases h1 k l with rfl | rfl | rfl
      · exact SameCycle.refl _ _
      · exact (SameCycle.refl _ (x, k)).apply_right
      · exact (SameCycle.refl _ (x, k)).apply_right.apply_right

theorem facePerm_darts (d : Fin n × Fin 3) :
    h.rotationSystem.facePerm (h.darts d) = h.darts (M.step d) := by
  rw [RotationSystem.facePerm_apply, h.darts_symm]
  change h.darts.permCongr _ (h.darts (M.rev d)) = _
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

/-- The faces of the rotation system are given by the labels. -/
theorem sameFace_iff (d d' : Fin n × Fin 3) :
    h.rotationSystem.SameFace (h.darts d) (h.darts d') ↔ M.label d.1 d.2 = M.label d'.1 d'.2 := by
  constructor
  · intro h1
    refine sameCycle_induction (P := fun e => M.label d.1 d.2 =
      M.label (h.darts.symm e).1 (h.darts.symm e).2) (fun e he => ?_) h1 (by
        rw [Equiv.symm_apply_apply]) |>.trans (by rw [Equiv.symm_apply_apply])
    obtain ⟨e, rfl⟩ := h.darts.surjective e
    rw [h.facePerm_darts, Equiv.symm_apply_apply]
    rw [Equiv.symm_apply_apply] at he
    exact he.trans (h.label_step e.1 e.2).symm
  · -- each dart is on the same face as the dart `base`
    have key : ∀ (m : ℕ) (d : Fin n × Fin 3), M.steps d.1 d.2 = m →
        h.rotationSystem.SameFace (h.darts d) (h.darts (M.base (M.label d.1 d.2))) := by
      intro m
      induction m with
      | zero =>
        intro d hd
        rcases h.steps_step d.1 d.2 with ⟨-, h1⟩ | h1
        · rw [h1]
          exact SameCycle.refl _ _
        · omega
      | succ m ih =>
        intro d hd
        rcases h.steps_step d.1 d.2 with ⟨h1, -⟩ | h1
        · omega
        · have h2 := ih (M.step d) (Nat.succ.inj (h1.symm.trans hd))
          have h3 : M.label (M.step d).1 (M.step d).2 = M.label d.1 d.2 := h.label_step d.1 d.2
          rw [h3, ← h.facePerm_darts] at h2
          exact sameCycle_apply_left.1 h2
    intro h1
    have h2 := key _ d rfl
    rw [h1] at h2
    exact h2.trans (key _ d' rfl).symm

theorem facesAreCycles : h.rotationSystem.FacesAreCycles := by
  constructor
  · intro d d' h1 h2
    obtain ⟨⟨x, k⟩, rfl⟩ := h.darts.surjective d
    obtain ⟨⟨y, l⟩, rfl⟩ := h.darts.surjective d'
    obtain rfl : x = y := h2
    rw [h.label_injective x k l ((h.sameFace_iff _ _).1 h1)]
  · intro d h1
    obtain ⟨⟨x, k⟩, rfl⟩ := h.darts.surjective d
    rw [h.darts_symm, h.sameFace_iff] at h1
    have h2 := h.label_injective _ _ _ ((h.label_step x k).trans h1)
    have h3 : M.back x k + 1 = M.back x k := h2
    generalize M.back x k = m at h3
    revert m
    decide

theorem facesShareAtMostOneEdge : h.rotationSystem.FacesShareAtMostOneEdge := by
  rw [h.facesAreCycles.shareAtMostOneEdge_iff]
  intro d d' h1 h2
  obtain ⟨⟨x, k⟩, rfl⟩ := h.darts.surjective d
  obtain ⟨⟨y, l⟩, rfl⟩ := h.darts.surjective d'
  rw [h.darts_symm, h.darts_symm, h.sameFace_iff] at h2
  obtain ⟨rfl, rfl⟩ := h.share x k y l ((h.sameFace_iff _ _).1 h1) h2
  rfl

theorem connected : M.graph.Connected := by
  have h1 : ∀ (m : ℕ) (x : Fin n), M.rank x = m → M.graph.Reachable x M.root := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro x hx
      rcases h.rank_nb x with rfl | ⟨k, hk⟩
      · exact .refl _
      · exact (h.adj_iff.2 ⟨k, rfl⟩).reachable.trans (ih _ (hx ▸ hk) _ rfl)
  have : Nonempty (Fin n) := ⟨M.root⟩
  exact ⟨fun x y => (h1 _ x rfl).trans (h1 _ y rfl).symm⟩

theorem card_face : Nat.card h.rotationSystem.Face = F := by
  let f : Fin F → h.rotationSystem.Face := fun l => h.rotationSystem.face (h.darts (M.base l))
  have hf : Function.Bijective f := by
    constructor
    · intro l l' h1
      have h2 := (h.sameFace_iff _ _).1 (RotationSystem.face_eq_iff.1 h1)
      rwa [h.label_base, h.label_base] at h2
    · intro G
      obtain ⟨d, rfl⟩ := RotationSystem.exists_face_eq G
      obtain ⟨d, rfl⟩ := h.darts.surjective d
      refine ⟨M.label d.1 d.2, RotationSystem.face_eq_iff.2 ((h.sameFace_iff _ _).2 ?_)⟩
      rw [h.label_base]
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **Polyhedral embeddings from tables.** The graph of a table that passes the test has a
polyhedral embedding in the orientable surface of genus `g`, where `n + 4 = 2 F + 4 g`. -/
theorem hasPolyhedralEmbedding {g : ℕ} (hg : n + 4 = 2 * F + 4 * g) :
    HasPolyhedralEmbedding M.graph g := by
  refine ⟨h.rotationSystem, ⟨h.connected, ?_⟩, RotationSystem.isPolyhedral_of_isCubic h.isCubic
    h.facesAreCycles h.facesShareAtMostOneEdge⟩
  have h1 := two_mul_card_edgeSet M.graph
  rw [h.isCubic.card_dart] at h1
  have h2 : Nat.card (Fin n) = n := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [RotationSystem.eulerChar, h.card_face, h2]
  rw [h2] at h1
  omega

end IsValid

end CubicTable

end TopComb.GrunbaumColoring
