module

public import TopComb.FacetPaths.NonRevisiting

/-!
# Combinatorial segments in flag complexes

Let `S` be the family of the faces of a pure flag complex, with the empty face, such that the links
of the faces are connected (`TopComb.FacetPaths.IsFlagFamily`). A *combinatorial segment* follows a
shortest path of vertices `x₀, x₁, …` from a facet to a set `Y` of vertices. Between the vertices
`xᵢ` and `xᵢ₊₁` it is a combinatorial segment in the link of `xᵢ`, from a facet to the set of the
neighbors of `xᵢ` that are closer to `Y`.

* `TopComb.FacetPaths.IsFlagFamily.exists_walk_to_set`: the combinatorial segment from a facet to a
  set of vertices, with its properties.
* `TopComb.FacetPaths.IsFlagFamily.exists_isNonRevisiting`: **any two facets are joined by a
  non-revisiting path**.

## References

* K. A. Adiprasito, B. Benedetti, *The Hirsch conjecture holds for normal flag complexes*,
  arXiv:1303.3598, Section 4.
-/

@[expose] public section

open Finset TopComb.BannerComplexes

namespace TopComb.FacetPaths

variable {ι : Type*} [DecidableEq ι] {S : Set (Finset ι)} {m : ℕ}

/-- The faces of a pure flag complex with `m` vertices in each facet, such that the links of the
faces with at most `m - 2` vertices are connected. The empty face belongs to `S`. -/
structure IsFlagFamily (S : Set (Finset ι)) (m : ℕ) : Prop where
  down : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S
  exists_facet : ∀ s ∈ S, ∃ t ∈ S, s ⊆ t ∧ t.card = m
  flag : ∀ W : Finset ι, (∀ u ∈ W, ∀ v ∈ W, {u, v} ∈ S) → W ∈ S
  connected : ∀ s ∈ S, s.card + 2 ≤ m → ∀ x y, x ∉ s → y ∉ s → insert x s ∈ S → insert y s ∈ S →
    Relation.ReflTransGen (fun a b => a ∉ s ∧ b ∉ s ∧ insert a (insert b s) ∈ S) x y

theorem IsFlagFamily.card_le (hS : IsFlagFamily S m) {s : Finset ι} (hs : s ∈ S) : s.card ≤ m := by
  obtain ⟨t, -, hst, ht⟩ := hS.exists_facet s hs
  exact ht ▸ card_le_card hst

/-- The link of a vertex has the same properties. -/
theorem IsFlagFamily.vertexLink (hS : IsFlagFamily S (m + 1)) {v : ι} (hv : {v} ∈ S) :
    IsFlagFamily (vertexLink S v) m where
  down := vertexLink_down hS.down v
  exists_facet s hs := by
    obtain ⟨t, ht, hst, hc⟩ := hS.exists_facet _ hs.2
    have hvt : v ∈ t := hst (mem_insert_self v s)
    refine ⟨t.erase v, ⟨notMem_erase v t, by rwa [insert_erase hvt]⟩, fun a ha => mem_erase.mpr
      ⟨fun h => hs.1 (h ▸ ha), hst (mem_insert_of_mem ha)⟩, ?_⟩
    rw [card_erase_of_mem hvt, hc, Nat.add_sub_cancel]
  flag W hW := by
    have hvW : v ∉ W := fun h => (hW v h v h).1 (by simp)
    refine ⟨hvW, hS.flag _ fun a ha b hb => ?_⟩
    rcases mem_insert.mp ha with ha' | ha' <;> rcases mem_insert.mp hb with hb' | hb'
    · simpa [ha', hb'] using hv
    · exact hS.down _ (hW b hb' b hb').2 _ (by simp [ha'])
    · exact hS.down _ (hW a ha' a ha').2 _ (by simp [hb', insert_subset_iff])
    · exact hS.down _ (hW a ha' b hb').2 _ (subset_insert _ _)
  connected s hs hc x y hx hy hxs hys := by
    have hxv : x ≠ v := fun h => hxs.1 (h ▸ mem_insert_self x s)
    have hyv : y ≠ v := fun h => hys.1 (h ▸ mem_insert_self y s)
    have h := hS.connected (insert v s) hs.2 (by rw [card_insert_of_notMem hs.1]; omega) x y
      (by simp [hx, hxv]) (by simp [hy, hyv]) (by rw [insert_comm]; exact hxs.2)
      (by rw [insert_comm]; exact hys.2)
    refine Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ h
    obtain ⟨ha, hb, hab⟩ := hab
    rw [mem_insert, not_or] at ha hb
    refine ⟨ha.2, hb.2, ?_, ?_⟩
    · simp [Ne.symm ha.1, Ne.symm hb.1, hs.1]
    · rwa [insert_comm v a, insert_comm v b]

/-! ### The distance from a set of vertices -/

/-- The vertices that are joined to the set `Y` by a path with at most `k` edges. -/
def Near (S : Set (Finset ι)) (Y : Set ι) : ℕ → ι → Prop
  | 0, v => v ∈ Y
  | k + 1, v => ∃ w, Near S Y k w ∧ (w = v ∨ {v, w} ∈ S)

variable {Y : Set ι}

theorem Near.succ {k : ℕ} {v : ι} (h : Near S Y k v) : Near S Y (k + 1) v := ⟨v, h, .inl rfl⟩

theorem Near.mono {k l : ℕ} {v : ι} (h : Near S Y k v) (hkl : k ≤ l) : Near S Y l v := by
  induction hkl with
  | refl => exact h
  | step _ ih => exact ih.succ

theorem Near.of_edge {k : ℕ} {v w : ι} (h : Near S Y k w) (hvw : {v, w} ∈ S) :
    Near S Y (k + 1) v := ⟨w, h, .inr hvw⟩

/-- Some vertex of each facet is joined to `Y` by a path of edges. -/
theorem IsFlagFamily.exists_near (hS : IsFlagFamily S m) (hm : 2 ≤ m) {X : Finset ι} (hX : X ∈ S)
    (hXm : X.card = m) (hY : ∃ y ∈ Y, {y} ∈ S) : ∃ k, ∃ x ∈ X, Near S Y k x := by
  obtain ⟨y, hy, hyS⟩ := hY
  obtain ⟨x, hx⟩ : X.Nonempty := card_pos.mp (by omega)
  have hxS : {x} ∈ S := hS.down X hX _ (singleton_subset_iff.mpr hx)
  have h := hS.connected ∅ (hS.down X hX _ (empty_subset _)) (by simpa using hm) x y
    (notMem_empty x) (notMem_empty y) (by simpa using hxS) (by simpa using hyS)
  have key : ∀ a, Relation.ReflTransGen (fun a b => a ∉ (∅ : Finset ι) ∧ b ∉ (∅ : Finset ι) ∧
      insert a (insert b (∅ : Finset ι)) ∈ S) a y → ∃ k, Near S Y k a := by
    intro a ha
    induction ha using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, hy⟩
    | head hab _ ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, hk.of_edge (by simpa using hab.2.2)⟩
  obtain ⟨k, hk⟩ := key x h
  exact ⟨k, x, hx, hk⟩

/-! ### Combinatorial segments -/

/-- The conclusion on combinatorial segments: from the facet `X` there is a non-revisiting path to a
facet `Z` with a point `y ∈ Y`, such that `Z` contains each vertex of the path that belongs to `Y`
or is a neighbor of `y`. -/
def HasSegments (S : Set (Finset ι)) (m : ℕ) : Prop :=
  ∀ (Y : Set ι) (X : Finset ι), X ∈ S → X.card = m → (∃ y ∈ Y, {y} ∈ S) →
    ∃ (Z : Finset ι) (y : ι) (p : (facetPathGraph S m).Walk X Z), IsNonRevisiting p ∧
      (Z ∈ S ∧ Z.card = m) ∧ y ∈ Z ∧ y ∈ Y ∧
        ∀ A ∈ p.support, ∀ v ∈ A, (v ∈ Y ∨ {v, y} ∈ S) → v ∈ Z

/-- Combinatorial segments that begin at a vertex `x` of the facet `X` which is joined to `Y` by a
path with `l` edges, where no vertex of `X` is closer to `Y`. Each facet of the path contains `x` or
a vertex that is closer to `Y`. -/
theorem IsFlagFamily.exists_walk_of_near (hS : IsFlagFamily S (m + 1))
    (hL : ∀ v, {v} ∈ S → HasSegments (TopComb.BannerComplexes.vertexLink S v) m) :
    ∀ (l : ℕ) (X : Finset ι) (x : ι),
    X ∈ S → X.card = m + 1 → x ∈ X → Near S Y l x → (∀ v ∈ X, ∀ k < l, ¬ Near S Y k v) →
    ∃ (Z : Finset ι) (y : ι) (p : (facetPathGraph S (m + 1)).Walk X Z), IsNonRevisiting p ∧
      (Z ∈ S ∧ Z.card = m + 1) ∧ y ∈ Z ∧ y ∈ Y ∧
        (∀ A ∈ p.support, ∀ v ∈ A, (v ∈ Y ∨ {v, y} ∈ S) → v ∈ Z) ∧
        (∀ A ∈ p.support, x ∈ A ∨ ∃ w ∈ A, ∃ k < l, Near S Y k w) ∧ (l = 0 → y = x) := by
  intro l
  induction l with
  | zero =>
    intro X x hX hXm hxX hx _
    refine ⟨X, x, .nil, isNonRevisiting_nil, ⟨hX, hXm⟩, hxX, hx, fun A hA v hv _ => ?_,
      fun A hA => .inl ?_, fun _ => rfl⟩
    · rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hA
      exact hA ▸ hv
    · rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hA
      exact hA ▸ hxX
  | succ l ih =>
    intro X x hX hXm hxX hx hmin
    have hxS : {x} ∈ S := hS.down X hX _ (singleton_subset_iff.mpr hxX)
    have hxl : ¬ Near S Y l x := hmin x hxX l (Nat.lt_succ_self l)
    -- the neighbors of `x` that are closer to `Y`
    let N : Set ι := {w | w ≠ x ∧ {x, w} ∈ S ∧ Near S Y l w}
    have hNL : ∃ w ∈ N, {w} ∈ TopComb.BannerComplexes.vertexLink S x := by
      obtain ⟨w, hw, hwx⟩ := hx
      have hne : w ≠ x := fun h => hxl (h ▸ hw)
      have hedge := hwx.resolve_left hne
      exact ⟨w, ⟨hne, hedge, hw⟩, by simpa using hne.symm, hedge⟩
    obtain ⟨Z', x', p', hp', hZ', hx'Z, hx'N, hend'⟩ := hL x hxS N (X.erase x)
      ⟨notMem_erase x X, by rwa [insert_erase hxX]⟩ (by rw [card_erase_of_mem hxX, hXm]; rfl) hNL
    have hX1 : insert x Z' ∈ S := hZ'.1.2
    have hX1m : (insert x Z').card = m + 1 := by rw [card_insert_of_notMem hZ'.1.1, hZ'.2]
    obtain ⟨p₀, hp₀, hsupp⟩ := exists_walk_of_vertexLink hp' (insert_erase hxX) rfl
    have hsuppS := mem_of_mem_support p₀ ⟨hX1, hX1m⟩
    -- which vertices of the first part belong to its last facet
    have key : ∀ A ∈ p₀.support, ∀ v ∈ A, (Near S Y l v ∨ {v, x'} ∈ S) → v ∈ insert x Z' := by
      intro A hA v hv hv'
      have hAS := (hsuppS A hA).1
      obtain ⟨A', hA', rfl⟩ := hsupp A hA
      by_cases hvx : v = x
      · exact hvx ▸ mem_insert_self _ _
      have hvA' : v ∈ A' := (mem_insert.mp hv).resolve_left hvx
      have hxv : {x, v} ∈ S := hS.down _ hAS _
        (insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr hv))
      refine mem_insert_of_mem (hend' A' hA' v hvA' ?_)
      rcases hv' with h | h
      · exact .inl ⟨hvx, hxv, h⟩
      · refine .inr ⟨by simp [hx'N.1.symm, Ne.symm hvx], hS.flag _ fun a ha b hb => ?_⟩
        have h1 := hx'N.2.1
        simp only [mem_insert, mem_singleton] at ha hb
        have hs : ∀ {c d}, {c, d} ∈ S → {d} ∈ S := fun h => hS.down _ h _ (by simp)
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          first
          | assumption
          | (rwa [pair_comm])
          | (simpa using hs h)
          | (simpa using hs hxv)
          | simpa using hxS
    have hnear : ∀ v ∈ insert x Z', ∀ k < l, ¬ Near S Y k v := by
      intro v hv k hk hkv
      refine hxl (Near.mono (hkv.of_edge (hS.down _ hX1 _ ?_)) hk)
      exact insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr hv)
    obtain ⟨Z, y, q, hq, hZ, hyZ, hyY, hend, hclose, hzero⟩ :=
      ih (insert x Z') x' hX1 hX1m (mem_insert_of_mem hx'Z) hx'N.2.2 hnear
    refine ⟨Z, y, p₀.append q, hp₀.append hq ?_, hZ, hyZ, hyY, ?_, ?_, fun h => absurd h (by omega)⟩
    · intro A hA B hB v hvA hvB
      have hBS := (mem_of_mem_support q hZ B hB).1
      rcases hclose B hB with h | ⟨w, hw, k, hk, hkw⟩
      · exact key A hA v hvA (.inr (hS.down _ hBS _
          (insert_subset hvB (singleton_subset_iff.mpr h))))
      · exact key A hA v hvA (.inl (Near.mono (hkw.of_edge (hS.down _ hBS _
          (insert_subset hvB (singleton_subset_iff.mpr hw)))) hk))
    · intro A hA v hvA hv
      rcases SimpleGraph.Walk.mem_support_append_iff _ _ |>.mp hA with hA | hA
      · refine hend _ q.start_mem_support v (key A hA v hvA ?_) hv
        rcases hv with hv | hv
        · exact .inl (Near.mono (k := 0) hv (Nat.zero_le l))
        · rcases Nat.eq_zero_or_pos l with h | h
          · exact .inr (hzero h ▸ hv)
          · exact .inl (Near.mono (Near.of_edge (k := 0) hyY hv) h)
      · exact hend A hA v hvA hv
    · intro A hA
      rcases SimpleGraph.Walk.mem_support_append_iff _ _ |>.mp hA with hA | hA
      · obtain ⟨A', -, rfl⟩ := hsupp A hA
        exact .inl (mem_insert_self _ _)
      · rcases hclose A hA with h | ⟨w, hw, k, hk, hkw⟩
        · exact .inr ⟨x', h, l, Nat.lt_succ_self l, hx'N.2.2⟩
        · exact .inr ⟨w, hw, k, by omega, hkw⟩

/-- **Combinatorial segments** (Section 4 of arXiv:1303.3598). In a pure flag complex with connected
links there is, for each facet `X` and each set `Y` that contains a vertex, a non-revisiting path
from `X` to a facet `Z` with a point `y ∈ Y`. The facet `Z` contains each vertex of the path that
belongs to `Y` or is a neighbor of `y`. -/
theorem IsFlagFamily.exists_walk_to_set : ∀ {m : ℕ} {S : Set (Finset ι)}, 1 ≤ m →
    IsFlagFamily S m → HasSegments S m := by
  intro m
  induction m with
  | zero => intro S h; omega
  | succ m ih =>
    intro S _ hS Y X hX hXm hY
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain ⟨x, rfl⟩ := card_eq_one.mp hXm
      by_cases hx : x ∈ Y
      · refine ⟨{x}, x, .nil, isNonRevisiting_nil, ⟨hX, hXm⟩, mem_singleton_self x, hx,
          fun A hA v hv _ => ?_⟩
        rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hA
        exact hA ▸ hv
      · obtain ⟨y, hy, hyS⟩ := hY
        have hxy : x ≠ y := fun h => hx (h ▸ hy)
        have hadj : (facetPathGraph S (0 + 1)).Adj {x} {y} := facetPathGraph_adj.mpr
          ⟨⟨hX, hXm⟩, ⟨hyS, card_singleton y⟩, by simp [hxy]⟩
        refine ⟨{y}, y, hadj.toWalk, isNonRevisiting_of_length_le_one (by simp),
          ⟨hyS, card_singleton y⟩, mem_singleton_self y, hy, fun A hA v hv hv' => ?_⟩
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hA
        rcases hA with rfl | rfl
        · obtain rfl := mem_singleton.mp hv
          rcases hv' with h | h
          · exact absurd h hx
          · have := hS.card_le h
            rw [card_pair hxy] at this
            omega
        · exact hv
    · classical
      have hex := hS.exists_near (by omega) hX hXm hY
      obtain ⟨x, hxX, hx⟩ := Nat.find_spec hex
      obtain ⟨Z, y, p, h1, h2, h3, h4, h5, -⟩ := hS.exists_walk_of_near
        (fun v hv => ih hm (hS.vertexLink hv)) (Nat.find hex) X x hX hXm hxX hx
        fun v hv k hk hkv => Nat.find_min hex hk ⟨v, hv, hkv⟩
      exact ⟨Z, y, p, h1, h2, h3, h4, h5⟩

/-- **Non-revisiting paths in flag complexes** (Theorem 1.4 of arXiv:1303.3598, for families of
sets). Any two facets of a pure flag complex with connected links are joined by a non-revisiting
path. -/
theorem IsFlagFamily.exists_isNonRevisiting : ∀ {m : ℕ} {S : Set (Finset ι)}, IsFlagFamily S m →
    ∀ X ∈ S, ∀ Y ∈ S, X.card = m → Y.card = m →
      ∃ p : (facetPathGraph S m).Walk X Y, IsNonRevisiting p := by
  intro m
  induction m with
  | zero =>
    intro S _ X _ Y _ hXm hYm
    obtain rfl := card_eq_zero.mp hXm
    obtain rfl := card_eq_zero.mp hYm
    exact ⟨.nil, isNonRevisiting_nil⟩
  | succ m ih =>
    intro S hS X hX Y hY hXm hYm
    obtain ⟨y₀, hy₀⟩ : Y.Nonempty := card_pos.mp (by omega)
    obtain ⟨Z, y, p, hp, hZ, hyZ, hyY, hend⟩ := hS.exists_walk_to_set (by omega) (Y : Set ι) X hX
      hXm ⟨y₀, hy₀, hS.down Y hY _ (singleton_subset_iff.mpr hy₀)⟩
    have hyY' : y ∈ Y := hyY
    have hyS : {y} ∈ S := hS.down Y hY _ (singleton_subset_iff.mpr hyY')
    obtain ⟨q', hq'⟩ := ih (hS.vertexLink hyS) (Z.erase y)
      ⟨notMem_erase y Z, by rw [insert_erase hyZ]; exact hZ.1⟩ (Y.erase y)
      ⟨notMem_erase y Y, by rwa [insert_erase hyY']⟩
      (by rw [card_erase_of_mem hyZ, hZ.2]; rfl) (by rw [card_erase_of_mem hyY', hYm]; rfl)
    obtain ⟨q, hq, hsupp⟩ := exists_walk_of_vertexLink hq' (insert_erase hyZ) (insert_erase hyY')
    refine ⟨p.append q, hp.append hq fun A hA B hB v hvA hvB => hend A hA v hvA ?_⟩
    have hBS := (mem_of_mem_support q ⟨hY, hYm⟩ B hB).1
    obtain ⟨B', -, rfl⟩ := hsupp B hB
    exact .inr (hS.down _ hBS _
      (insert_subset hvB (singleton_subset_iff.mpr (mem_insert_self _ _))))

end TopComb.FacetPaths
