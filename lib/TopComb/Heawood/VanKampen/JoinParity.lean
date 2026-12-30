module

public import TopComb.EquivariantDiagonal.DiagonalData
public import TopComb.BorelDiagonal.JoinGram.Enumeration
public import TopComb.Heawood.Rank.Main

/-!
# A parity equation for octahedra in a join of discrete sets

Let `J = [n]^{*d}` be the join of `d` copies of the discrete set with `n` elements. Its vertices are
the pairs `(i, v)` with `i < d` and `v < n`, and its faces are the sets of vertices with at most one
vertex in every part. Let `w` be a function on pairs of faces of `J` with values in `ℤ/2` that is
zero on pairs of disjoint faces, has the value one on every pair `(v, v)`, and satisfies the
cocycle equation `w(∂(s × t)) = w(s × t) + w(t × s)` for pairs `(s, t)` with at most `2d` vertices
(`TopComb.EquivariantDiagonal.IsPairing`). The theorem `TopComb.Heawood.VanKampen.join_parity` says
that the sum of the values `w(P, Q)` over the `2^{d-1}` unordered pairs of octahedra `P, Q` in a
join of three-element sets whose intersection is a given face is equal to one. Here `w(P, Q)` is the
sum of the values on pairs of `(d-1)`-dimensional faces of `P` and `Q`.

This is the evaluation of the van Kampen obstruction of `[3]^{*d}` on the sum of all cells of
dimension `2d - 2` of the quotient of the deleted product.
-/

@[expose] public section

noncomputable section

open Finset TopComb.BorelDiagonal TopComb.BorelDiagonal.JoinGram TopComb.BorelDiagonal.Pair
    TopComb.EquivariantDiagonal
open scoped BigOperators

namespace TopComb.Heawood.VanKampen

open TopComb.Heawood.Geometric

variable {d m k : ℕ}

/-- The set of vertices with exactly one vertex in every part. -/
def sectionFace {n : ℕ} (g : Fin d → Fin n) : Finset (Fin d × Fin n) :=
  univ.image fun i ↦ (i, g i)

/-- The faces of dimension `d - 1` of the octahedron with the vertices `(i, P i .1)` and
`(i, P i .2)`. -/
def octFace (P : Oct d m) (δ : Fin d → Bool) : Finset (Fin d × Fin (m + 1)) :=
  sectionFace fun i ↦ if δ i then (P i).2 else (P i).1

/-- A set of vertices of the join `[n]^{*d}` that contains at most one vertex of every part. -/
def IsJoinFace {n : ℕ} (s : Finset (Fin d × Fin n)) : Prop :=
  ∀ v ∈ s, ∀ w ∈ s, v.1 = w.1 → v = w

theorem sum_bool_cons {A : Type*} [AddCommMonoid A] (f : (Fin (d + 1) → Bool) → A) :
    ∑ ε, f ε = ∑ ε : Fin d → Bool, f (Fin.cons true ε) +
      ∑ ε : Fin d → Bool, f (Fin.cons false ε) := by
  rw [← (Fin.consEquiv fun _ : Fin (d + 1) ↦ Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool]
  rfl

theorem halfPatterns_sum {V : Type*} [LinearOrder V] :
    ∀ (k : ℕ) (T : Fin (k + 1) → Triple V) (H : List Bool × List Bool → ZMod 2),
      ((halfPatterns (List.ofFn T)).map H).sum = ∑ ε : Fin (k + 1) → Bool,
        if ε (Fin.last k) then 0 else H (List.ofFn ε, List.ofFn fun i ↦ !ε i) := by
  intro k
  induction k with
  | zero =>
    intro T H
    rw [sum_bool_cons]
    simp [halfPatterns, List.ofFn_succ]
  | succ k ih =>
    intro T H
    have h1 : halfPatterns (List.ofFn T) =
        (halfPatterns (List.ofFn fun i ↦ T i.succ)).map (fun p ↦ (true :: p.1, false :: p.2)) ++
          (halfPatterns (List.ofFn fun i ↦ T i.succ)).map
            (fun p ↦ (false :: p.1, true :: p.2)) := by
      rw [List.ofFn_succ, List.ofFn_succ (f := fun i ↦ T i.succ)]
      rfl
    rw [h1, List.map_append, List.sum_append, List.map_map, List.map_map, ih, ih,
      sum_bool_cons (d := k + 1)]
    refine congrArg₂ (fun u v : ZMod 2 ↦ u + v) (sum_congr rfl fun ε _ ↦ ?_)
      (sum_congr rfl fun ε _ ↦ ?_)
    · rw [List.ofFn_succ (f := (Fin.cons true ε : Fin (k + 2) → Bool)),
        List.ofFn_succ (f := fun i ↦ !(Fin.cons true ε : Fin (k + 2) → Bool) i)]
      rfl
    · rw [List.ofFn_succ (f := (Fin.cons false ε : Fin (k + 2) → Bool)),
        List.ofFn_succ (f := fun i ↦ !(Fin.cons false ε : Fin (k + 2) → Bool) i)]
      rfl

theorem octahedralCycle_sum {V : Type*} [LinearOrder V] :
    ∀ (d : ℕ) (T : Fin d → Triple V) (ε : Fin d → Bool),
      octahedralCycle (List.ofFn T) (List.ofFn ε) = ∑ δ : Fin d → Bool,
        e (univ.image fun i ↦ if δ i then (T i).select (ε i) else (T i).root) := by
  intro d
  induction d with
  | zero =>
    intro T ε
    simp [octahedralCycle]
  | succ d ih =>
    intro T ε
    have h1 : ∀ (b : Bool) (δ : Fin d → Bool),
        (univ.image fun i : Fin (d + 1) ↦
          if (Fin.cons b δ : Fin (d + 1) → Bool) i then (T i).select (ε i) else (T i).root) =
        insert (if b then (T 0).select (ε 0) else (T 0).root)
          (univ.image fun i : Fin d ↦
            if δ i then (T i.succ).select (ε i.succ) else (T i.succ).root) := by
      intro b δ
      ext v
      simp only [mem_image, mem_univ, true_and, mem_insert, Fin.exists_fin_succ, Fin.cons_zero,
        Fin.cons_succ]
      exact or_congr eq_comm Iff.rfl
    rw [List.ofFn_succ, List.ofFn_succ, octahedralCycle, ih, sum_bool_cons, map_sum, map_sum]
    simp only [cInsert_e, h1]
    simp

/-! ### The parity equation -/

/-- A linear order on the vertices of the join, in which the vertex `(i, 0)` is the smallest vertex
of the part `i`. -/
abbrev vertexOrder (d m : ℕ) : LinearOrder (Fin d × Fin (m + 1)) :=
  { LinearOrder.lift' (toLex : Fin d × Fin (m + 1) → Fin d ×ₗ Fin (m + 1)) toLex.injective with
    toDecidableEq := inferInstance }

theorem sectionFace_joinFace {n : ℕ} (g : Fin d → Fin n) : IsJoinFace (sectionFace g) := by
  intro v hv w hw h
  obtain ⟨i, -, rfl⟩ := mem_image.1 hv
  obtain ⟨j, -, rfl⟩ := mem_image.1 hw
  obtain rfl : i = j := h
  rfl

theorem card_sectionFace {n : ℕ} (g : Fin d → Fin n) : (sectionFace g).card = d := by
  rw [sectionFace, card_image_of_injective _ fun i j h ↦ congrArg Prod.fst h, card_univ,
    Fintype.card_fin]

theorem card_le_of_joinFace {n : ℕ} {s : Finset (Fin d × Fin n)} (hs : IsJoinFace s) :
    s.card ≤ d := by
  have h := card_le_card_of_injOn (s := s) (t := (univ : Finset (Fin d))) Prod.fst
    (fun _ _ ↦ mem_univ _) (fun v hv w hw h ↦ hs v hv w hw h)
  rwa [card_univ, Fintype.card_fin] at h

section Parity

variable {w : Finset (Fin (k + 1) × Fin (m + 1)) → Finset (Fin (k + 1) × Fin (m + 1)) → ZMod 2}
  {x y : Idx (k + 1) m}

/-- The triple of vertices `(i, 0)`, `(i, y i + 1)`, `(i, x i + 1)` in the part `i`. -/
def partTriple (hxy : ∀ i, x i ≠ y i) (i : Fin (k + 1)) :
    let _ := vertexOrder (k + 1) m
    Triple (Fin (k + 1) × Fin (m + 1)) :=
  let _ := vertexOrder (k + 1) m
  { root := (i, 0)
    left := (i, (y i).succ)
    right := (i, (x i).succ)
    left_ne := fun h ↦ Fin.succ_ne_zero _ (congrArg Prod.snd h)
    right_ne := fun h ↦ Fin.succ_ne_zero _ (congrArg Prod.snd h)
    distinct := fun h ↦ hxy i (Fin.succ_injective _ (congrArg Prod.snd h))
    root_le_left := Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨rfl, Fin.zero_le _⟩)
    root_le_right := Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨rfl, Fin.zero_le _⟩) }

theorem mem_labels (hxy : ∀ i, x i ≠ y i) {i : Fin (k + 1)} {v : Fin (k + 1) × Fin (m + 1)} :
    let _ := vertexOrder (k + 1) m
    v ∈ (partTriple hxy i).labels → v.1 = i := by
  intro _ h
  simp only [Triple.labels, partTriple, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl <;> rfl

theorem mem_blockCarrier {V : Type*} [DecidableEq V] {v : V} :
    ∀ {L : List (Finset V)}, v ∈ blockCarrier L → ∃ A ∈ L, v ∈ A
  | [], h => (notMem_empty v h).elim
  | A :: L, h => by
    rcases mem_union.1 h with h1 | h1
    · exact ⟨A, List.mem_cons_self, h1⟩
    · obtain ⟨B, hB, hv⟩ := mem_blockCarrier h1
      exact ⟨B, List.mem_cons_of_mem _ hB, hv⟩

theorem blockJoin_joinFace (hxy : ∀ i, x i ≠ y i) (π : Equiv.Perm (Fin (k + 1))) :
    let _ := vertexOrder (k + 1) m
    (blocks (List.ofFn fun i ↦ partTriple hxy (π i))).Pairwise Disjoint ∧
      ∀ s ∈ blockJoin (blocks (List.ofFn fun i ↦ partTriple hxy (π i))), IsJoinFace s := by
  intro _
  have hp : (blocks (List.ofFn fun i ↦ partTriple hxy (π i))).Pairwise Disjoint := by
    rw [blocks, List.map_ofFn, List.pairwise_ofFn]
    intro i j hij
    refine disjoint_left.2 fun v hv hv' ↦ hij.ne (π.injective ?_)
    rw [← mem_labels hxy hv, ← mem_labels hxy hv']
  refine ⟨hp, fun s hs v hv w hw h ↦ ?_⟩
  have key : ∀ v ∈ s, v ∈ (partTriple hxy v.1).labels ∧ (partTriple hxy v.1).labels ∈
      blocks (List.ofFn fun i ↦ partTriple hxy (π i)) := by
    intro v hv
    obtain ⟨A, hA, hvA⟩ := mem_blockCarrier (blockJoin_carrier _ s hs hv)
    obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hA
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hB
    rw [mem_labels hxy hvA]
    exact ⟨hvA, hA⟩
  have h1 := key v hv
  have h2 := key w hw
  rw [← h] at h2
  exact card_le_one.1 (face_block_card _ hp h1.2 hs) v (mem_inter.2 ⟨hv, h1.1⟩) w
    (mem_inter.2 ⟨hw, h2.1⟩)

/-- The parity equation, with the parts in the order given by a permutation. -/
theorem join_parity_aux (hk : 1 ≤ k) (hw : IsPairing {s | IsJoinFace s} (2 * k) w)
    (hxy : ∀ i, x i ≠ y i)
    (π : Equiv.Perm (Fin (k + 1))) :
    (∑ ε : Fin (k + 1) → Bool, if ε (Fin.last k) then 0 else
      ∑ δ : Fin (k + 1) → Bool, ∑ δ' : Fin (k + 1) → Bool,
        w (univ.image fun i ↦ (π i, if δ i then (if ε i then (y (π i)).succ else (x (π i)).succ)
            else 0))
          (univ.image fun i ↦ (π i, if δ' i then (if ε i then (x (π i)).succ else (y (π i)).succ)
            else 0))) = 1 := by
  let _ := vertexOrder (k + 1) m
  obtain ⟨hp, hJ⟩ := blockJoin_joinFace hxy π
  have hd := (hw.mono hJ).diagonalData
  have h1 := triple_standard_parity (partTriple hxy (π 0))
    (List.ofFn fun i : Fin k ↦ partTriple hxy (π i.succ)) k (by omega)
    (by rw [List.length_cons, List.length_ofFn])
    (by rw [← List.ofFn_succ (f := fun i ↦ partTriple hxy (π i))]; exact hp)
    (u := gradedPart (2 * k) w)
    (by rw [← List.ofFn_succ (f := fun i ↦ partTriple hxy (π i))]; exact hd)
  rw [← List.ofFn_succ (f := fun i ↦ partTriple hxy (π i))] at h1
  have h2 := standardHalf_eval_octahedra (List.ofFn fun i ↦ partTriple hxy (π i)) hp LinearMap.id
    (gradedPart (2 * k) w 0)
  rw [show joinGram (List.ofFn fun i ↦ partTriple hxy (π i)) LinearMap.id (gradedPart (2 * k) w 0) =
    pullback (joinP (blocks (List.ofFn fun i ↦ partTriple hxy (π i)))) (gradedPart (2 * k) w 0)
      from rfl,
    h1, octahedralHalfSum, halfPatterns_sum] at h2
  rw [h2]
  refine sum_congr rfl fun ε _ ↦ ?_
  split_ifs with h3
  · rfl
  change _ = linEval (gradedPart (2 * k) w 0) (octahedralCycle _ _) (octahedralCycle _ _)
  rw [octahedralCycle_sum, octahedralCycle_sum, map_sum (linEval (gradedPart (2 * k) w 0)),
    LinearMap.sum_apply]
  refine sum_congr rfl fun δ _ ↦ ?_
  rw [map_sum]
  refine sum_congr rfl fun δ' _ ↦ ?_
  rw [linEval_e]
  have h4 : ∀ (δ ε : Fin (k + 1) → Bool), (univ.image fun i ↦ if δ i then
      (partTriple hxy (π i)).select (ε i) else (partTriple hxy (π i)).root) =
      univ.image fun i ↦ (π i, if δ i then (if ε i then (y (π i)).succ else (x (π i)).succ)
        else 0) := by
    intro δ ε
    refine image_congr fun i _ ↦ ?_
    change (if δ i then (if ε i then (π i, (y (π i)).succ) else (π i, (x (π i)).succ)) else
      (π i, 0)) = _
    split_ifs <;> rfl
  have h5 : ∀ g : Fin (k + 1) → Fin (m + 1), (univ.image fun i ↦ (π i, g i)).card = k + 1 := by
    intro g
    rw [card_image_of_injective _ fun i j h ↦ π.injective (congrArg Prod.fst h), card_univ,
      Fintype.card_fin]
  rw [h4, h4, gradedPart, h5, h5, ite_eq_left (by omega)]
  refine congrArg (w _) (image_congr fun i _ ↦ ?_)
  cases ε i <;> simp

theorem basisOct_swapRow_fst (s : Finset (Fin d)) (x y : Idx d m) (i : Fin d) :
    (basisOct (swapRow s x y) i).1 = 0 := rfl

theorem image_perm {n : ℕ} (π : Equiv.Perm (Fin d)) (g : Fin d → Fin n) :
    (univ.image fun i ↦ (π i, g (π i))) = sectionFace g := by
  ext v
  simp only [sectionFace, mem_image, mem_univ, true_and]
  exact ⟨fun ⟨i, h⟩ ↦ ⟨π i, h⟩, fun ⟨i, h⟩ ↦ ⟨π.symm i, by rw [Equiv.apply_symm_apply, h]⟩⟩

/-- **The parity equation for octahedra.** Let `x i ≠ y i` for all `i`, and let `j` be a part. The
sum of the values of an equivariant pairing over the `2^k` pairs of octahedra `P, Q` such that in
every part `i` one of the pairs `P i`, `Q i` is `{0, x i + 1}` and the other one is `{0, y i + 1}`,
with `P j = {0, x j + 1}`, is equal to one. -/
theorem join_parity (hk : 1 ≤ k) (hw : IsPairing {s | IsJoinFace s} (2 * k) w)
    (hxy : ∀ i, x i ≠ y i)
    (j : Fin (k + 1)) :
    ∑ s ∈ (univ.erase j).powerset, ∑ δ : Fin (k + 1) → Bool, ∑ δ' : Fin (k + 1) → Bool,
      w (octFace (basisOct (swapRow s x y)) δ) (octFace (basisOct (swapRow s y x)) δ') = 1 := by
  classical
  let π : Equiv.Perm (Fin (k + 1)) := Equiv.swap j (Fin.last k)
  have hπ : π (Fin.last k) = j := Equiv.swap_apply_right _ _
  let r : (Fin (k + 1) → Bool) ≃ (Fin (k + 1) → Bool) := Equiv.arrowCongr π.symm (Equiv.refl _)
  have hr : ∀ ε i, r ε i = ε (π i) := fun _ _ ↦ rfl
  let c : (Fin (k + 1) → Bool) ≃ Finset (Fin (k + 1)) :=
    { toFun := fun ε ↦ univ.filter fun i ↦ ε i
      invFun := fun s i ↦ decide (i ∈ s)
      left_inv := fun ε ↦ by ext i; simp
      right_inv := fun s ↦ by ext i; simp }
  have hc : ∀ ε i, i ∈ c ε ↔ ε i := fun ε i ↦ by simp [c]
  have h1 := join_parity_aux hk hw hxy π
  rw [← r.sum_comp] at h1
  have h2 : ∀ s : Finset (Fin (k + 1)), s ∈ (univ.erase j).powerset ↔ j ∉ s := fun s ↦ by
    rw [mem_powerset, subset_erase]
    exact and_iff_right (subset_univ s)
  have h3 : (univ.erase j).powerset = univ.filter fun s : Finset (Fin (k + 1)) ↦ ¬ j ∈ s := by
    ext s
    rw [h2, mem_filter, and_iff_right (mem_univ s)]
  rw [← h1, h3, sum_filter, ← c.sum_comp]
  refine sum_congr rfl fun ε _ ↦ ?_
  rw [hr, hπ]
  by_cases h4 : ε j
  · rw [ite_eq_left h4, ite_eq_right (not_not_intro ((hc ε j).2 h4))]
  rw [ite_eq_right h4, ite_eq_left (mt (hc ε j).1 h4)]
  refine Eq.trans ?_ (r.sum_comp _)
  refine sum_congr rfl fun δ _ ↦ Eq.trans ?_ (r.sum_comp _)
  refine sum_congr rfl fun δ' _ ↦ ?_
  refine congrArg₂ w ((image_perm π _).symm.trans (image_congr fun i _ ↦ ?_))
    ((image_perm π _).symm.trans (image_congr fun i _ ↦ ?_))
  all_goals
    simp only [basisOct, basisPair, swapRow, hr, hc]
    split_ifs <;> rfl

end Parity

end TopComb.Heawood.VanKampen
