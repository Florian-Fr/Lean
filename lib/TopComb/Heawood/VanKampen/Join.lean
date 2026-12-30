module

public import TopComb.EquivariantDiagonal.HomologicalEmbedding
public import TopComb.Heawood.VanKampen.JoinParity

/-!
# The octahedral matrix of a homological ℤ/2-embedding of a join

Let `J = [n]^{*(k+1)}` be the join of `k + 1` copies of the discrete set with `n` elements, and let
`a` be a homological `ℤ/2`-embedding of `J` in a manifold `M` of dimension `2k`. An octahedron `P`
in `J` is given by a pair of labels in each of the `k + 1` parts, and the sum of its `2^{k+1}` faces
of dimension `k` is a cycle. Let `A` be the matrix of the intersection numbers
`Ω_M(a_*[P], a_*[Q])`.

The theorem `TopComb.Heawood.VanKampen.octahedral` says that `A` is symmetric, additive in every
pair of labels of `P` and of `Q`, that `A P Q = 0` if `P` and `Q` have no common vertex, and that
the sum of the entries over the `2^k` unordered pairs of octahedra in a join of three-element sets
whose intersection is a given face is equal to one.
-/

@[expose] public section

noncomputable section

open Finset TopComb TopComb.InvolutionDegree TopComb.EquivariantDiagonal
open scoped BigOperators

namespace TopComb.Heawood.VanKampen

open TopComb.Heawood.Geometric

variable {k m n : ℕ} {M : Type} [TopologicalSpace M]

/-- The join `[n]^{*d}` of `d` copies of the discrete set with `n` elements. Its vertices are the
pairs `(i, v)` with `i < d` and `v < n`, and its faces are the nonempty sets of vertices with at
most one vertex in every part. -/
def discreteJoin (d n : ℕ) : PreAbstractSimplicialComplex (Fin d × Fin n) where
  faces := {s | s.Nonempty ∧ IsJoinFace s}
  isRelLowerSet_faces := fun _ hs ↦ ⟨hs.1, fun _ hts ht ↦
    ⟨ht, fun v hv w hw h ↦ hs.2 v (hts hv) w (hts hw) h⟩⟩

variable {f : ∀ q, Cochain (M × M) q} {a : ∀ q, Finset (Fin (k + 1) × Fin (m + 1)) → Chain M q}

theorem card_le_of_mem {d n : ℕ} {s : Finset (Fin d × Fin n)} (hs : s ∈ (discreteJoin d n).faces) :
    s.card ≤ d := card_le_of_joinFace hs.2

/-- The values of an equivariant diagonal cocycle on the products of the images of two faces. -/
theorem isPairing (hf : IsEquivDiagonal (k + k) f)
    (ha : IsHomologicalEmbedding (discreteJoin (k + 1) (m + 1)) k a) :
    IsPairing {s | IsJoinFace s} (2 * k) (pairValue f a) := by
  rw [two_mul]
  exact isPairing_of_embedding hf ha (fun _ ↦ card_le_of_mem) fun _ hs hs' ↦ ⟨hs', hs⟩

/-- The image of the octahedron `P`: the sum of the images of its faces of dimension `k`. -/
def octChain (a : ∀ q, Finset (Fin (k + 1) × Fin (m + 1)) → Chain M q) (P : Oct (k + 1) m) :
    Chain M k :=
  ∑ δ : Fin (k + 1) → Bool, a k (octFace P δ)

theorem octFace_mem (P : Oct (k + 1) m) (δ : Fin (k + 1) → Bool) :
    octFace P δ ∈ (discreteJoin (k + 1) (m + 1)).faces ∧ (octFace P δ).card = k + 1 :=
  ⟨⟨card_pos.1 (by rw [octFace, card_sectionFace]; omega), sectionFace_joinFace _⟩,
    card_sectionFace _⟩

theorem sum_flip {A : Type*} [AddCommGroup A] [Module (ZMod 2) A] {d : ℕ} (i : Fin d)
    (g : (Fin d → Bool) → A) (h : ∀ δ, g (Function.update δ i (!δ i)) = g δ) : ∑ δ, g δ = 0 := by
  refine sum_involution (fun δ _ ↦ Function.update δ i (!δ i)) (fun δ _ ↦ ?_) (fun δ _ _ h1 ↦ ?_)
    (fun _ _ ↦ mem_univ _) (fun δ _ ↦ ?_)
  · rw [h]
    exact SmithComplex.add_self (g δ)
  · have h2 := congrFun h1 i
    simp at h2
  · simp

/-- The image of an octahedron is a cycle. -/
theorem octChain_isCyc (ha : IsHomologicalEmbedding (discreteJoin (k + 1) (m + 1)) k a)
    (P : Oct (k + 1) m) : IsCyc k (octChain a P) := by
  cases k with
  | zero => trivial
  | succ k =>
    change bd M k (octChain a P) = 0
    rw [octChain, map_sum]
    have h1 : ∀ δ : Fin (k + 1 + 1) → Bool, bd M k (a (k + 1) (octFace P δ)) =
        ∑ i : Fin (k + 1 + 1), a k ((univ.erase i).image fun j ↦
          (j, if δ j then (P j).2 else (P j).1)) := by
      intro δ
      rw [ha.bd_eq k _ (octFace_mem P δ).1 (octFace_mem P δ).2, octFace, sectionFace,
        sum_image fun i _ j _ h ↦ congrArg Prod.fst h]
      refine sum_congr rfl fun i _ ↦ congrArg (a k) ?_
      rw [image_erase fun i j h ↦ congrArg Prod.fst h]
    simp only [h1]
    rw [sum_comm]
    refine sum_eq_zero fun i _ ↦ sum_flip i _ fun δ ↦ congrArg (a k) (image_congr fun j hj ↦ ?_)
    rw [Function.update_of_ne (mem_erase.1 hj).1]

/-- The matrix of the intersection numbers of the images of the octahedra. -/
def octMatrix (a : ∀ q, Finset (Fin (k + 1) × Fin (m + 1)) → Chain M q) :
    Matrix (Oct (k + 1) m) (Oct (k + 1) m) (ZMod 2) :=
  Matrix.of fun P Q ↦ intersectionNumber (octChain a P) (octChain a Q)

theorem octMatrix_eq (hf : IsEquivDiagonal (k + k) f) (P Q : Oct (k + 1) m) :
    octMatrix a P Q = ∑ δ, ∑ δ', pairValue f a (octFace P δ) (octFace Q δ') := by
  change ev (diagonalCocycle M (k + k)) (cross rfl (octChain a P) (octChain a Q)) = _
  rw [← hf.top_eq, octChain, octChain, map_sum (cross _), LinearMap.sum_apply, map_sum]
  refine sum_congr rfl fun δ _ ↦ ?_
  rw [map_sum, map_sum]
  exact sum_congr rfl fun δ' _ ↦ (pairValue_eq (octFace_mem P δ).2 (octFace_mem Q δ').2 rfl).symm

/-! ### The properties of the matrix -/

theorem octFace_update (P : Oct (k + 1) m) (j : Fin (k + 1)) (p : LabelPair m) (b : Bool)
    (δ : Fin (k + 1) → Bool) : octFace (Function.update P j p) (Function.update δ j b) =
      insert (j, if b then p.2 else p.1) ((univ.erase j).image fun i ↦
        (i, if δ i then (P i).2 else (P i).1)) := by
  rw [octFace, sectionFace, ← insert_erase (mem_univ j), image_insert]
  rw [erase_insert_eq_erase, erase_idem, Function.update_self, Function.update_self]
  congr 1
  refine image_congr fun i hi ↦ ?_
  rw [Function.update_of_ne (mem_erase.1 hi).1, Function.update_of_ne (mem_erase.1 hi).1]

theorem add_cancel_middle {A : Type*} [AddCommGroup A] [Module (ZMod 2) A] (u v w : A) :
    u + v + (v + w) = u + w := by
  rw [add_assoc, ← add_assoc v v w, SmithComplex.add_self, zero_add]

/-- The octahedra whose pairs in the part `j` are `{x, y}`, `{y, z}` and `{x, z}`, and which agree
in the other parts, have the sum zero. -/
theorem octChain_add (P : Oct (k + 1) m) (j : Fin (k + 1)) (x y z : Fin (m + 1)) :
    octChain a (Function.update P j (x, y)) + octChain a (Function.update P j (y, z)) =
      octChain a (Function.update P j (x, z)) := by
  have h1 : ∀ p : LabelPair m, octChain a (Function.update P j p) =
      ∑ δ : Fin (k + 1) → Bool, if δ j then 0 else
        (a k (insert (j, p.1) ((univ.erase j).image fun i ↦
          (i, if δ i then (P i).2 else (P i).1))) +
        a k (insert (j, p.2)
          ((univ.erase j).image fun i ↦ (i, if δ i then (P i).2 else (P i).1)))) := by
    intro p
    have h2 : ∀ δ : Fin (k + 1) → Bool, a k (octFace (Function.update P j p) δ) =
        (if δ j then 0 else a k (octFace (Function.update P j p) δ)) +
        if δ j then a k (octFace (Function.update P j p) δ) else 0 := fun δ ↦ by
      split_ifs <;> simp
    let r : (Fin (k + 1) → Bool) ≃ (Fin (k + 1) → Bool) :=
      { toFun := fun δ ↦ Function.update δ j (!δ j)
        invFun := fun δ ↦ Function.update δ j (!δ j)
        left_inv := fun δ ↦ by simp
        right_inv := fun δ ↦ by simp }
    rw [octChain, sum_congr rfl fun δ _ ↦ h2 δ, sum_add_distrib]
    conv_lhs => rw [← r.sum_comp fun δ ↦ if δ j then a k (octFace (Function.update P j p) δ) else 0]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun δ _ ↦ ?_
    have h3 : r δ j = !δ j := Function.update_self ..
    rw [h3]
    cases h4 : δ j with
    | true => simp
    | false =>
      have h5 := octFace_update P j p false δ
      rw [← h4, Function.update_eq_self] at h5
      have h6 : octFace (Function.update P j p) (r δ) = _ := octFace_update P j p (!δ j) δ
      rw [h5, h6, h4]
      simp
  rw [h1, h1, h1, ← sum_add_distrib]
  refine sum_congr rfl fun δ _ ↦ ?_
  split_ifs
  · exact add_zero _
  · exact add_cancel_middle _ _ _

/-- **The matrix of the intersection numbers of octahedra is octahedral.** It is additive in each
pair of labels, symmetric, zero on pairs of octahedra without common vertices, and the sum of the
entries over the pairs of octahedra in a join of three-element sets that intersect in a given face
is one. -/
theorem octahedral (hk : 1 ≤ k) (hf : IsEquivDiagonal (k + k) f)
    (ha : IsHomologicalEmbedding (discreteJoin (k + 1) (m + 1)) k a) :
    OctAdditive (octMatrix a) ∧ (∀ P Q, octMatrix a P Q = octMatrix a Q P) ∧
      (∀ P Q, (∀ j, Geometric.disjoint (P j) (Q j)) → octMatrix a P Q = 0) ∧
        anchoredNontrivial (octMatrix a) := by
  have hc := octChain_isCyc ha
  have hsym : ∀ P Q, octMatrix a P Q = octMatrix a Q P := by
    intro P Q
    obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    change ev _ _ = ev _ _
    rw [← hf.top_eq]
    exact ev_cross_comm rfl hf.equiv (hc P) (hc Q)
  refine ⟨⟨fun Q P j x y z ↦ ?_, fun P Q j x y z ↦ ?_⟩, hsym, fun P Q h ↦ ?_, fun j x y hxy ↦ ?_⟩
  · change ev _ (cross rfl _ _) + ev _ (cross rfl _ _) = ev _ (cross rfl _ _)
    rw [← octChain_add P j x y z, ← map_add, map_add (cross rfl), LinearMap.add_apply]
  · change ev _ (cross rfl _ _) + ev _ (cross rfl _ _) = ev _ (cross rfl _ _)
    rw [← octChain_add Q j x y z, map_add (cross rfl _), map_add]
  · rw [octMatrix_eq hf]
    refine sum_eq_zero fun δ _ ↦ sum_eq_zero fun δ' _ ↦ ?_
    refine pairValue_disjoint hf ha (fun _ ↦ card_le_of_mem) (octFace_mem P δ).1
      (octFace_mem Q δ').1
      (disjoint_left.2 fun v hv hv' ↦ ?_)
    obtain ⟨i, -, rfl⟩ := mem_image.1 hv
    obtain ⟨i', -, h1⟩ := mem_image.1 hv'
    obtain rfl : i' = i := congrArg Prod.fst h1
    have h2 := congrArg Prod.snd h1
    obtain ⟨h3, h4, h5, h6⟩ := h i'
    dsimp only at h2
    split_ifs at h2 <;> simp_all
  · simp only [octMatrix_eq hf]
    exact join_parity hk (isPairing hf ha) hxy j

end TopComb.Heawood.VanKampen
