module

public import HypercubeRips.CodimensionTwo
public import TopComb.Leray.NonpureVertexDecomposable

@[expose] public section

/-!
# Vertex decomposability for `r = 1` and `n = r + 1`

The implication (iv) ⇒ (i) in Theorem 6.4 of arXiv:2611.20820.

* `HypercubeRips.isVertexDecomposable_codim_one`: `VR(I_{r+1}; r)`, the boundary of a
  cross-polytope, is vertex decomposable.
* `HypercubeRips.isVertexDecomposable_one`: `VR(I_n; 1)`, a connected graph, is vertex decomposable.
  The shedding vertices are the points of greatest weight.
* `HypercubeRips.card_of_maximal_codim_one`, `HypercubeRips.card_of_maximal_one`: the facets of
  these complexes have `2^r` elements.
-/

open Finset TopComb TopComb.Leray HypercubeRips.Point

namespace HypercubeRips

variable {n r : ℕ}

theorem mem_vertexDeletion_iff {S : Set (Finset (Point n))} {v : Point n} {σ : Finset (Point n)} :
    σ ∈ vertexDeletion S v ↔ σ ∈ S ∧ v ∉ σ := Iff.rfl

/-! ### Codimension one -/

theorem antipode_ne (x : Point (n + 1)) : antipode x ≠ x := fun h => by
  have h1 := hammingDist_antipode x
  rw [h, hammingDist_self] at h1
  omega

/-- The sets of points of `W` without antipodal pairs form a vertex decomposable complex. -/
theorem isVertexDecomposable_antipodeFree (W : Finset (Point (n + 1))) :
    IsVertexDecomposable {σ | σ ⊆ W ∧ ∀ x ∈ σ, antipode x ∉ σ} := by
  induction hk : #W using Nat.strong_induction_on generalizing W with
  | _ k ih =>
    by_cases h : ∃ v ∈ W, antipode v ∈ W
    · obtain ⟨v, hv, hv'⟩ := h
      have hlink : link {σ | σ ⊆ W ∧ ∀ x ∈ σ, antipode x ∉ σ} {v} =
          {σ | σ ⊆ (W.erase v).erase (antipode v) ∧ ∀ x ∈ σ, antipode x ∉ σ} := by
        ext σ
        simp only [mem_link, disjoint_singleton_right, Set.mem_ofPred_eq, union_singleton,
          subset_erase, insert_subset_iff, mem_insert, forall_eq_or_imp, not_or]
        constructor
        · rintro ⟨h1, ⟨-, h2⟩, ⟨-, h3⟩, h4⟩
          exact ⟨⟨⟨h2, h1⟩, h3⟩, fun x hx => (h4 x hx).2⟩
        · rintro ⟨⟨⟨h2, h1⟩, h3⟩, h4⟩
          refine ⟨h1, ⟨hv, h2⟩, ⟨antipode_ne v, h3⟩, fun x hx => ⟨fun h5 => h3 ?_, h4 x hx⟩⟩
          rw [← h5, antipode_antipode]
          exact hx
      have hdel : vertexDeletion {σ | σ ⊆ W ∧ ∀ x ∈ σ, antipode x ∉ σ} v =
          {σ | σ ⊆ W.erase v ∧ ∀ x ∈ σ, antipode x ∉ σ} := by
        ext σ
        rw [mem_vertexDeletion_iff]
        simp only [Set.mem_ofPred_eq, subset_erase]
        tauto
      have h1 := card_erase_lt_of_mem hv
      refine .step v ⟨singleton_subset_iff.2 hv, by simpa using antipode_ne v⟩ (fun σ hσ hmax => ?_)
        ?_ ?_
      · rw [hlink] at hσ
        rw [hdel] at hmax
        have h2 : antipode v ∉ σ := fun h => notMem_erase _ _ (hσ.1 h)
        refine h2 (hmax.le_of_ge (y := insert (antipode v) σ) ⟨?_, ?_⟩ (subset_insert _ _)
          (mem_insert_self _ _))
        · exact insert_subset (mem_erase.2 ⟨antipode_ne v, hv'⟩) (hσ.1.trans (erase_subset _ _))
        · have h3 : v ∉ σ := fun h => notMem_erase _ _ (mem_of_mem_erase (hσ.1 h))
          simp only [mem_insert, forall_eq_or_imp, antipode_antipode, not_or]
          refine ⟨⟨(antipode_ne v).symm, h3⟩, fun x hx => ⟨fun h4 => h3 ?_, hσ.2 x hx⟩⟩
          rwa [← antipode_antipode v, ← h4, antipode_antipode]
      · rw [hlink]
        exact ih _ (by have := card_erase_le (s := W.erase v) (a := antipode v); omega) _ rfl
      · rw [hdel]
        exact ih _ (by omega) _ rfl
    · push Not at h
      have h1 : {σ | σ ⊆ W ∧ ∀ x ∈ σ, antipode x ∉ σ} = {σ | σ ⊆ W} := by
        ext σ
        exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, fun x hx hx' => h x (h1 hx) (h1 hx')⟩⟩
      rw [h1]
      exact .simplex W

/-- The faces of `VR(I_{r+1}; r)` are the sets without antipodal pairs. -/
theorem cubeRips_codim_one (r : ℕ) :
    cubeRips (r + 1) r = {σ | σ ⊆ univ ∧ ∀ x ∈ σ, antipode x ∉ σ} := by
  ext σ
  rw [mem_cubeRips]
  refine ⟨fun h => ⟨subset_univ _, fun x hx hx' => ?_⟩, fun h x hx y hy => ?_⟩
  · have := h x hx _ hx'
    rw [hammingDist_antipode] at this
    omega
  · by_contra hcon
    exact h.2 x hx (eq_antipode_of_le (by omega : r + 1 ≤ hammingDist x y) ▸ hy)

/-- `VR(I_{r+1}; r)` is vertex decomposable. -/
theorem isVertexDecomposable_codim_one (r : ℕ) : IsVertexDecomposable (cubeRips (r + 1) r) := by
  rw [cubeRips_codim_one]
  exact isVertexDecomposable_antipodeFree univ

/-- All facets of `VR(I_{r+1}; r)` have `2^r` elements. -/
theorem card_of_maximal_codim_one {σ : Finset (Point (r + 1))}
    (hσ : Maximal (· ∈ cubeRips (r + 1) r) σ) : #σ = 2 ^ r := by
  rw [cubeRips_codim_one] at hσ
  have h1 : Disjoint σ (σ.image antipode) := disjoint_left.2 fun x hx hx' => by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx'
    exact hσ.prop.2 y hy hx
  have h2 : σ ∪ σ.image antipode = univ := eq_univ_of_forall fun x => by
    by_contra hx
    rw [mem_union, not_or, mem_image] at hx
    have hx2 : antipode x ∉ σ := fun h => hx.2 ⟨_, h, antipode_antipode x⟩
    refine hx.1 (hσ.le_of_ge (y := insert x σ) ⟨subset_univ _, ?_⟩ (subset_insert _ _)
      (mem_insert_self _ _))
    simp only [mem_insert, forall_eq_or_imp, not_or]
    refine ⟨⟨antipode_ne x, hx2⟩, fun y hy => ⟨fun h => hx2 ?_, hσ.prop.2 y hy⟩⟩
    rwa [← h, antipode_antipode]
  have h3 := congrArg card h2
  rw [card_union_of_disjoint h1, show σ.image antipode = σ.image (flip univ) from rfl,
    card_image_of_injective _ (flip_injective univ), card_univ] at h3
  simp only [Fintype.card_pi, Fintype.card_bool, prod_const, card_univ, Fintype.card_fin,
    pow_succ] at h3
  omega

/-! ### The graph `I_n` -/

/-- The sets with at most one element of a nonempty finite set form a vertex decomposable complex.
-/
theorem isVertexDecomposable_card_le_one {N : Finset (Point n)} (hN : N.Nonempty) :
    IsVertexDecomposable {σ | σ ⊆ N ∧ #σ ≤ 1} := by
  induction hN using Finset.Nonempty.cons_induction with
  | singleton a =>
    have h : {σ | σ ⊆ ({a} : Finset (Point n)) ∧ #σ ≤ 1} = {σ | σ ⊆ {a}} := by
      ext σ
      exact ⟨fun h => h.1, fun h => ⟨h, card_le_card h⟩⟩
    rw [h]
    exact .simplex _
  | cons a N ha hN ih =>
    rw [cons_eq_insert]
    have hlink : link {σ | σ ⊆ insert a N ∧ #σ ≤ 1} {a} = {σ | σ ⊆ ∅} := by
      ext σ
      simp only [mem_link, disjoint_singleton_right, Set.mem_ofPred_eq, union_singleton,
        subset_empty]
      constructor
      · rintro ⟨h1, -, h2⟩
        rw [card_insert_of_notMem h1] at h2
        exact card_eq_zero.1 (by omega)
      · rintro rfl
        simp
    have hdel : vertexDeletion {σ | σ ⊆ insert a N ∧ #σ ≤ 1} a = {σ | σ ⊆ N ∧ #σ ≤ 1} := by
      ext σ
      rw [mem_vertexDeletion_iff]
      constructor
      · exact fun h => ⟨(subset_insert_iff_of_notMem h.2).1 h.1.1, h.1.2⟩
      · exact fun h => ⟨⟨h.1.trans (subset_insert _ _), h.2⟩, fun h' => ha (h.1 h')⟩
    refine .step a ⟨by simp, by simp⟩ (fun σ hσ hmax => ?_) ?_ ?_
    · rw [hlink] at hσ
      rw [hdel] at hmax
      obtain rfl : σ = ∅ := subset_empty.1 hσ
      obtain ⟨b, hb⟩ := hN
      exact notMem_empty b (hmax.le_of_ge (y := {b}) ⟨singleton_subset_iff.2 hb, by simp⟩
        (empty_subset _) (mem_singleton_self b))
    · rw [hlink]
      exact .simplex ∅
    · rw [hdel]
      exact ih

/-- The set `Y` contains with a point all points that arise by changing a coordinate `1` to `0`. -/
def IsDown (Y : Finset (Point n)) : Prop := ∀ x ∈ Y, ∀ i, x i = true → flip {i} x ∈ Y

theorem hammingDist_origin_flip {x : Point n} {i : Fin n} (hi : x i = true) :
    hammingDist (origin n) (flip {i} x) + 1 = hammingDist (origin n) x := by
  have h1 : diff (origin n) x = insert i (diff (origin n) (flip {i} x)) := by
    ext j
    simp only [mem_insert, mem_diff, flip_apply, mem_singleton, origin]
    by_cases h : j = i
    · subst h
      simp [hi]
    · simp [h]
  rw [← card_diff, ← card_diff, h1, card_insert_of_notMem]
  simp [mem_diff, flip_apply, origin, hi]

/-- In a set `Y` with at least two points that is closed under changing coordinates to `0` every
point has a neighbour. -/
theorem IsDown.exists_hammingDist_eq_one {Y : Finset (Point n)} (hY : IsDown Y) (hcard : 2 ≤ #Y)
    {x : Point n} (hx : x ∈ Y) : ∃ y ∈ Y, hammingDist x y = 1 := by
  by_cases h : ∃ i, x i = true
  · obtain ⟨i, hi⟩ := h
    exact ⟨_, hY x hx i hi, by rw [hammingDist_flip, card_singleton]⟩
  · push Not at h
    obtain rfl : x = origin n := funext fun i => by simpa [origin] using h i
    obtain ⟨y, hy, hmin⟩ := exists_min_image (Y.erase (origin n)) (hammingDist (origin n))
      (card_pos.1 (by rw [card_erase_of_mem hx]; omega))
    obtain ⟨hy0, hyY⟩ := mem_erase.1 hy
    obtain ⟨i, hi⟩ : ∃ i, y i = true := by
      by_contra h1
      push Not at h1
      exact hy0 (funext fun i => by simpa [origin] using h1 i)
    have h1 := hammingDist_origin_flip hi
    have h2 : flip {i} y = origin n := by
      by_contra h2
      have := hmin _ (mem_erase.2 ⟨h2, hY y hyY i hi⟩)
      omega
    rw [h2, hammingDist_self] at h1
    exact ⟨y, hyY, h1.symm⟩

theorem card_le_two_of_mem_cubeRips_one {σ : Finset (Point n)} (hσ : σ ∈ cubeRips n 1) :
    #σ ≤ 2 := by
  by_contra! h
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := two_lt_card_iff.1 h
  have h1 := mem_cubeRips.1 hσ
  have h2 := h1 x hx y hy
  have h3 := h1 x hx z hz
  have h4 := h1 y hy z hz
  have h5 := even_hammingDist_add x y z
  have h6 := hammingDist_pos.2 hxy
  have h7 := hammingDist_pos.2 hxz
  have h8 := hammingDist_pos.2 hyz
  rw [show hammingDist x y = 1 by omega, show hammingDist x z = 1 by omega,
    show hammingDist y z = 1 by omega] at h5
  exact absurd h5 (by decide)

/-- The flag complex of the neighbourhood graph on a set of points that is closed under changing
coordinates to `0` is vertex decomposable. -/
theorem IsDown.isVertexDecomposable {Y : Finset (Point n)} (hY : IsDown Y) :
    IsVertexDecomposable (rips Y 1) := by
  induction hk : #Y using Nat.strong_induction_on generalizing Y with
  | _ k ih =>
    by_cases h2 : #Y ≤ 2
    · have h : rips Y 1 = {σ | σ ⊆ Y} := by
        ext σ
        refine ⟨fun h => h.1, fun h => ⟨h, fun x hx y hy => ?_⟩⟩
        rcases eq_or_ne x y with rfl | hxy
        · simp
        have hxyY : {x, y} ⊆ Y := insert_subset (h hx) (singleton_subset_iff.2 (h hy))
        have h3 : ({x, y} : Finset (Point n)) = Y := eq_of_subset_of_card_le hxyY (by
          rwa [card_pair hxy])
        obtain ⟨z, hz, hz1⟩ := hY.exists_hammingDist_eq_one
          (by rw [← h3, card_pair hxy]) (h hx)
        rw [← h3, mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · simp at hz1
        · exact hz1.le
      rw [h]
      exact .simplex Y
    · obtain ⟨v, hv, hmax⟩ := exists_max_image Y (hammingDist (origin n)) (card_pos.1 (by omega))
      have hcard := card_erase_of_mem hv
      have hdown : IsDown (Y.erase v) := fun x hx i hi => by
        refine mem_erase.2 ⟨fun h => ?_, hY x (mem_of_mem_erase hx) i hi⟩
        have h3 := hammingDist_origin_flip hi
        have h4 := hmax x (mem_of_mem_erase hx)
        rw [h] at h3
        omega
      have hdel : vertexDeletion (rips Y 1) v = rips (Y.erase v) 1 := by
        ext σ
        rw [mem_vertexDeletion_iff, mem_rips, mem_rips, subset_erase]
        tauto
      have hlink : link (rips Y 1) {v} = {σ | σ ⊆ {y ∈ Y | hammingDist v y = 1} ∧ #σ ≤ 1} := by
        ext σ
        rw [mem_link, disjoint_singleton_right, union_singleton]
        constructor
        · rintro ⟨h3, h4⟩
          refine ⟨fun x hx => mem_filter.2 ⟨h4.1 (mem_insert_of_mem hx), le_antisymm
            (h4.2 v (mem_insert_self _ _) x (mem_insert_of_mem hx))
            (hammingDist_pos.2 fun h => h3 (h ▸ hx))⟩, ?_⟩
          have h5 := card_le_two_of_mem_cubeRips_one (mem_cubeRips.2 h4.2)
          rw [card_insert_of_notMem h3] at h5
          omega
        · rintro ⟨h3, h4⟩
          have h5 : ∀ x ∈ σ, x ∈ Y ∧ hammingDist v x = 1 := fun x hx => mem_filter.1 (h3 hx)
          refine ⟨fun h => by simpa using (h5 v h).2, insert_subset hv fun x hx => (h5 x hx).1, ?_⟩
          simp only [mem_insert, forall_eq_or_imp, hammingDist_self, zero_le, true_and]
          refine ⟨fun x hx => (h5 x hx).2.le, fun x hx => ⟨?_, fun y hy => ?_⟩⟩
          · rw [hammingDist_comm, (h5 x hx).2]
          · rw [card_le_one.1 h4 x hx y hy, hammingDist_self]
            exact zero_le_one
      refine .step v (singleton_mem_rips.2 hv) (fun σ hσ hσmax => ?_) ?_ ?_
      · rw [hlink] at hσ
        rw [hdel] at hσmax
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hσ.2 with h3 | h3
        · obtain rfl := card_eq_zero.1 h3
          obtain ⟨w, hw⟩ := card_pos.1 (by omega : 0 < #(Y.erase v))
          exact notMem_empty w (hσmax.le_of_ge (singleton_mem_rips.2 hw) (empty_subset _)
            (mem_singleton_self w))
        · obtain ⟨w, rfl⟩ := card_eq_one.1 h3
          obtain ⟨y, hy, hy1⟩ := hdown.exists_hammingDist_eq_one (by omega)
            (singleton_mem_rips.1 hσmax.prop)
          have h4 : ({w, y} : Finset (Point n)) ∈ rips (Y.erase v) 1 := by
            refine ⟨insert_subset (singleton_mem_rips.1 hσmax.prop) (singleton_subset_iff.2 hy), ?_⟩
            simp [hy1, hammingDist_comm y w]
          have h5 := mem_singleton.1 (hσmax.le_of_ge h4 (by simp) (by simp : y ∈ _))
          rw [h5, hammingDist_self] at hy1
          omega
      · rw [hlink]
        obtain ⟨y, hy, hy1⟩ := hY.exists_hammingDist_eq_one (by omega) hv
        exact isVertexDecomposable_card_le_one ⟨y, mem_filter.2 ⟨hy, hy1⟩⟩
      · rw [hdel]
        exact ih _ (by omega) hdown rfl

/-- `VR(I_n; 1)`, the graph of the cube, is vertex decomposable. -/
theorem isVertexDecomposable_one (n : ℕ) : IsVertexDecomposable (cubeRips n 1) :=
  IsDown.isVertexDecomposable fun _ _ _ _ => mem_univ _

/-- For `n ≥ 1` all facets of `VR(I_n; 1)` have two elements. -/
theorem card_of_maximal_one (hn : 1 ≤ n) {σ : Finset (Point n)}
    (hσ : Maximal (· ∈ cubeRips n 1) σ) : #σ = 2 := by
  refine le_antisymm (card_le_two_of_mem_cubeRips_one hσ.prop) ?_
  by_contra! h
  obtain ⟨x, hx⟩ : ∃ x, σ ⊆ {x} := card_le_one_iff_subset_singleton.1 (by omega)
  have h1 : hammingDist x (flip {⟨0, hn⟩} x) = 1 := by rw [hammingDist_flip, card_singleton]
  have h2 : ({x, flip {⟨0, hn⟩} x} : Finset (Point n)) ∈ cubeRips n 1 := by
    rw [mem_cubeRips]
    simp [h1, hammingDist_comm _ x]
  have h3 := card_le_card (hσ.le_of_ge h2 (hx.trans (by simp)))
  rw [card_pair fun h => by rw [← h, hammingDist_self] at h1; omega] at h3
  omega

end HypercubeRips
