module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TopComb.CohenMacaulay.TopHomology
public import TopComb.Leray.Basic
public import TopComb.Simplicial.Homology.FlagVanishing

/-!
# Chordal graphs and Leray numbers of clique complexes

A graph is chordal if it has no induced cycle with at least four vertices. A finite graph is chordal
if and only if its clique complex is `1`-Leray, that is, if the clique complexes of all induced
subgraphs have no reduced homology in positive degrees.

* `TopComb.MonomialIdeals.IsChordal`: chordal graphs.
* `TopComb.MonomialIdeals.IsChordal.isLeray`: the clique complex of a chordal graph is `1`-Leray
  over every commutative ring.
* `TopComb.MonomialIdeals.isLeray_one_cliqueFaces_iff`: over a field, the converse is also true.

The theorem goes back to C. Lekkerkerker and J. Boland, *Representation of a finite graph by a set
of intervals on the real line*, Fund. Math. 51 (1962); in the form with Leray numbers it is in G.
Wegner, *d-collapsing and nerves of families of convex sets*, Arch. Math. 26 (1975).
-/

@[expose] public section

open Finset TopComb.SetChain

namespace TopComb.MonomialIdeals

variable {V : Type*}

/-- A graph is **chordal** if it has no induced cycle with at least four vertices. -/
def IsChordal (G : SimpleGraph V) : Prop :=
  ∀ n, 4 ≤ n → IsEmpty (SimpleGraph.cycleGraph n ↪g G)

/-- The vertices of a cycle are adjacent if they are consecutive in the cyclic order. -/
theorem cycleGraph_adj_iff_val {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    (SimpleGraph.cycleGraph n).Adj u v ↔ u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 ∨
      (u.1 = 0 ∧ v.1 + 1 = n) ∨ (v.1 = 0 ∧ u.1 + 1 = n) := by
  rw [SimpleGraph.cycleGraph_adj', Fin.sub_def, Fin.sub_def]
  have hu := u.2
  have hv := v.2
  have key : ∀ a b : ℕ, a < n → b < n →
      ((n - b + a) % n = 1 ↔ b + 1 = a ∨ (a = 0 ∧ b + 1 = n)) := by
    intro a b ha hb
    rcases lt_or_ge a b with h | h
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [show n - b + a = (a - b) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  dsimp only
  rw [key _ _ hu hv, key _ _ hv hu]
  tauto

/-! ### Shortest walks -/

section Walks

variable (r : V → V → Prop) (A B : V → Prop)

/-- The vertices `f 0, …, f m` form a walk from `A` to `B`. -/
def IsWalkFromTo (f : ℕ → V) (m : ℕ) : Prop :=
  A (f 0) ∧ B (f m) ∧ ∀ i < m, r (f i) (f (i + 1))

variable {r A B} {f : ℕ → V} {m : ℕ}

theorem IsWalkFromTo.exists_shorter (h : IsWalkFromTo r A B f m) {i j : ℕ} (hij : i < j)
    (hj : j ≤ m) (hf : f i = f j ∨ (r (f i) (f j) ∧ i + 1 < j)) :
    ∃ g, ∃ m' < m, IsWalkFromTo r A B g m' := by
  obtain ⟨h0, h1, h2⟩ := h
  rcases hf with hf | ⟨hf, hij'⟩
  · refine ⟨fun t => if t ≤ i then f t else f (t + (j - i)), m - (j - i), by omega, by simpa,
      ?_, fun t ht => ?_⟩
    · dsimp only
      split_ifs with h
      · rw [show m - (j - i) = i by omega, hf, show j = m by omega]
        exact h1
      · rwa [show m - (j - i) + (j - i) = m by omega]
    · dsimp only
      split_ifs with h h' h'
      · exact h2 t (by omega)
      · rw [show t = i by omega, hf, show i + 1 + (j - i) = j + 1 by omega]
        exact h2 j (by omega)
      · omega
      · rw [show t + 1 + (j - i) = t + (j - i) + 1 by omega]
        exact h2 _ (by omega)
  · refine ⟨fun t => if t ≤ i then f t else f (t + (j - i - 1)), m - (j - i - 1), by omega,
      by simpa, ?_, fun t ht => ?_⟩
    · dsimp only
      rw [ite_eq_right (by omega), show m - (j - i - 1) + (j - i - 1) = m by omega]
      exact h1
    · dsimp only
      split_ifs with h h' h'
      · exact h2 t (by omega)
      · rw [show t = i by omega, show i + 1 + (j - i - 1) = j by omega]
        exact hf
      · omega
      · rw [show t + 1 + (j - i - 1) = t + (j - i - 1) + 1 by omega]
        exact h2 _ (by omega)

theorem exists_isWalkFromTo {a b : V} (ha : A a) (hb : B b) (h : Relation.ReflTransGen r a b) :
    ∃ f m, IsWalkFromTo r A B f m := by
  suffices h' : ∀ c, Relation.ReflTransGen r a c → ∃ f m, IsWalkFromTo r A (· = c) f m by
    obtain ⟨f, m, h0, h1, h2⟩ := h' b h
    exact ⟨f, m, h0, h1 ▸ hb, h2⟩
  intro c hc
  induction hc with
  | refl => exact ⟨fun _ => a, 0, ha, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | @tail c d _ hcd ih =>
    obtain ⟨f, m, h0, h1, h2⟩ := ih
    refine ⟨fun t => if t ≤ m then f t else d, m + 1, by simpa, by simp, fun t ht => ?_⟩
    dsimp only
    split_ifs with h h' h'
    · exact h2 t (by omega)
    · rw [show t = m by omega, h1]
      exact hcd
    · omega
    · omega

end Walks

/-! ### The clique complex of a chordal graph -/

section Leray

variable [LinearOrder V] [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- In a chordal graph, let `a` and `b` be neighbours of `v` in `W` that are joined by a walk in
`W ∖ v`. Then they are joined by a walk in the set of the neighbours of `v` in `W`. -/
theorem IsChordal.reach_neighbors (hG : IsChordal G) {W N : Finset V} {v a b : V}
    (hN : ∀ x, x ∈ N ↔ x ∈ W ∧ G.Adj v x) (ha : a ∈ N) (hb : b ∈ N)
    (h : Relation.ReflTransGen (fun x y => G.Adj x y ∧ x ∈ W.erase v ∧ y ∈ W.erase v) a b) :
    Relation.ReflTransGen (fun x y => ({x, y} : Finset V) ∈ cliqueFaces G N) a b := by
  classical
  by_contra hcon
  set s : V → V → Prop := fun x y => ({x, y} : Finset V) ∈ cliqueFaces G N with hs
  let r : V → V → Prop := fun x y => G.Adj x y ∧ x ∈ W.erase v ∧ y ∈ W.erase v
  let A : V → Prop := fun x => x ∈ N ∧ Relation.ReflTransGen s a x
  let B : V → Prop := fun x => x ∈ N ∧ ¬ Relation.ReflTransGen s a x
  have hex : ∃ m, ∃ f, IsWalkFromTo r A B f m := by
    obtain ⟨f, m, hf⟩ := exists_isWalkFromTo (A := A) (B := B) ⟨ha, .refl⟩ ⟨hb, hcon⟩ h
    exact ⟨m, f, hf⟩
  obtain ⟨f, hf⟩ := Nat.find_spec hex
  set m := Nat.find hex with hm
  have hmin : ∀ m' < m, ∀ g, ¬ IsWalkFromTo r A B g m' := fun m' hm' g hg =>
    Nat.find_min hex hm' ⟨g, hg⟩
  have hsAdj : ∀ x ∈ N, ∀ y ∈ N, G.Adj x y → s x y := fun x hx y hy hxy =>
    ⟨insert_subset hx (singleton_subset_iff.mpr hy), by
      rw [coe_pair, SimpleGraph.isClique_pair]
      exact fun _ => hxy⟩
  -- the vertices of the walk
  have hW : ∀ t ≤ m, f t ∈ W.erase v := fun t ht => by
    rcases ht.lt_or_eq with h1 | h1
    · exact (hf.2.2 t h1).2.1
    · have := (hN _).mp hf.2.1.1
      rw [h1]
      exact mem_erase.mpr ⟨this.2.ne', this.1⟩
  have hint : ∀ t, 0 < t → t < m → f t ∉ N := fun t h0 h1 h2 => by
    by_cases h3 : Relation.ReflTransGen s a (f t)
    · exact hmin (m - t) (by omega) (fun u => f (u + t)) ⟨⟨by simpa, by simpa⟩, by
        simpa [show m - t + t = m by omega] using hf.2.1, fun u hu => by
        dsimp only
        rw [show u + 1 + t = u + t + 1 by omega]
        exact hf.2.2 _ (by omega)⟩
    · exact hmin t h1 f ⟨hf.1, ⟨h2, h3⟩, fun u hu => hf.2.2 u (by omega)⟩
  have hm2 : 2 ≤ m := by
    by_contra! hlt
    have h3 := hf.1
    have h4 := hf.2.1
    interval_cases h5 : m
    · exact h4.2 h3.2
    · exact h4.2 (h3.2.tail (hsAdj _ h3.1 _ h4.1 (hf.2.2 0 one_pos).1))
  have hinj : ∀ i j, i < j → j ≤ m → f i ≠ f j := fun i j hij hj he => by
    obtain ⟨g, m', hm', hg⟩ := hf.exists_shorter hij hj (.inl he)
    exact hmin m' hm' g hg
  have hchord : ∀ i j, i + 1 < j → j ≤ m → ¬ G.Adj (f i) (f j) := fun i j hij hj he => by
    obtain ⟨g, m', hm', hg⟩ := hf.exists_shorter (i := i) (j := j) (by omega) hj
      (.inr ⟨⟨he, hW i (by omega), hW j hj⟩, hij⟩)
    exact hmin m' hm' g hg
  have hv : ∀ t ≤ m, (G.Adj v (f t) ↔ t = 0 ∨ t = m) := fun t ht => by
    constructor
    · intro h1
      by_contra! h2
      exact hint t (by omega) (by omega) ((hN _).mpr ⟨mem_of_mem_erase (hW t ht), h1⟩)
    · rintro (rfl | rfl)
      · exact ((hN _).mp hf.1.1).2
      · exact ((hN _).mp hf.2.1.1).2
  -- the induced cycle
  let g : ℕ → V := fun t => if t = 0 then v else f (t - 1)
  have hg0 : g 0 = v := rfl
  have hg : ∀ t, g (t + 1) = f t := fun t => rfl
  have hadj : ∀ i j, i < j → j < m + 2 →
      (G.Adj (g i) (g j) ↔ i + 1 = j ∨ (i = 0 ∧ j + 1 = m + 2)) := by
    intro i j hij hj
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rcases i with _ | i
    · rw [hg0, hg, hv j (by omega)]
      omega
    · rw [hg, hg]
      constructor
      · intro h1
        by_contra h2
        exact hchord i j (by omega) (by omega) h1
      · intro h1
        obtain rfl : j = i + 1 := by omega
        exact (hf.2.2 i (by omega)).1
  have hne : ∀ i j, i < j → j < m + 2 → g i ≠ g j := by
    intro i j hij hj
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rcases i with _ | i
    · rw [hg0, hg]
      exact (ne_of_mem_erase (hW j (by omega))).symm
    · rw [hg, hg]
      exact hinj i j (by omega) (by omega)
  refine (hG (m + 2) (by omega)).false ⟨⟨fun i => g i, fun i j hij => ?_⟩, ?_⟩
  · by_contra hc
    rcases lt_or_gt_of_ne (fun h => hc (Fin.ext h) : i.1 ≠ j.1) with h1 | h1
    · exact hne _ _ h1 j.2 hij
    · exact hne _ _ h1 i.2 hij.symm
  · intro i j
    change G.Adj (g i) (g j) ↔ _
    rw [cycleGraph_adj_iff_val (by omega)]
    have hi := i.2
    have hj := j.2
    rcases lt_trichotomy i.1 j.1 with h1 | h1 | h1
    · rw [hadj _ _ h1 hj]
      omega
    · rw [h1]
      refine iff_of_false (G.irrefl) (by omega)
    · rw [G.adj_comm, hadj _ _ h1 hi]
      omega

/-- The clique complexes of the induced subgraphs of a chordal graph have no reduced homology in
positive degrees. -/
theorem IsChordal.acyc_cliqueFaces (R : Type*) [CommRing R] (hG : IsChordal G) (W : Finset V) :
    ∀ n, 1 ≤ n → HZero R (cliqueFaces G W) n := by
  classical
  induction W using Finset.strongInduction with
  | H W ih =>
  intro n hn
  rcases W.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · exact hZero_cliqueFaces_empty R G n
  by_cases hcase : ∃ C ⊆ W.erase v, C.Nonempty ∧ (∃ b ∈ W.erase v, b ∉ C) ∧
      ∀ x ∈ C, ∀ y ∈ W.erase v, G.Adj x y → y ∈ C
  · -- the vertex `v` separates `W`
    obtain ⟨C, hCW, ⟨a, ha⟩, ⟨b, hb, hbC⟩, hC⟩ := hcase
    have hU : cliqueFaces G W = cliqueFaces G (insert v C) ∪ cliqueFaces G (W \ C) := by
      ext σ
      constructor
      · intro hσ
        by_cases h : ∃ x ∈ σ, x ∈ C
        · obtain ⟨x, hx, hxC⟩ := h
          refine .inl ⟨fun y hy => ?_, hσ.2⟩
          by_cases hyv : y = v
          · exact hyv ▸ mem_insert_self _ _
          · by_cases hyx : x = y
            · exact mem_insert_of_mem (hyx ▸ hxC)
            · exact mem_insert_of_mem
                (hC x hxC y (mem_erase.mpr ⟨hyv, hσ.1 hy⟩) (hσ.2 hx hy hyx))
        · push Not at h
          exact .inr ⟨fun y hy => mem_sdiff.mpr ⟨hσ.1 hy, h y hy⟩, hσ.2⟩
      · rintro (hσ | hσ)
        · exact cliqueFaces_mono G (insert_subset hv (hCW.trans (erase_subset _ _))) hσ
        · exact cliqueFaces_mono G sdiff_subset hσ
    have hvC : v ∉ C := fun h => ne_of_mem_erase (hCW h) rfl
    have hI : cliqueFaces G (insert v C) ∩ cliqueFaces G (W \ C) = cliqueFaces G {v} := by
      ext σ
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun x hx => mem_singleton.mpr ?_, h1.2⟩
        exact (mem_insert.mp (h1.1 hx)).resolve_right (mem_sdiff.mp (h2.1 hx)).2
      · intro h
        exact ⟨cliqueFaces_mono G (singleton_subset_iff.mpr (mem_insert_self _ _)) h,
          cliqueFaces_mono G (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hv, hvC⟩)) h⟩
    rw [hU]
    refine acyc_union R (cliqueFaces_down G _) (cliqueFaces_down G _) (ih _ ?_ n hn)
      (ih _ ?_ n hn) ?_
    · refine ssubset_of_subset_of_ne (insert_subset hv (hCW.trans (erase_subset _ _))) fun h => ?_
      have := h ▸ mem_of_mem_erase hb
      exact (mem_insert.mp this).elim (ne_of_mem_erase hb) hbC
    · refine ssubset_of_subset_of_ne sdiff_subset fun h => ?_
      have := h.symm ▸ mem_of_mem_erase (hCW ha)
      exact (mem_sdiff.mp this).2 ha
    · rw [hI]
      refine acyc_of_cone R (S := cliqueFaces G {v}) (v := v)
        (fun s hs => ⟨insert_subset (mem_singleton_self v) hs.1, ?_⟩) n
      refine (G.isClique_singleton v).subset ?_
      rw [← coe_singleton, coe_subset]
      exact insert_subset (mem_singleton_self v) hs.1
  · -- the neighbours of `v` are connected
    refine hZero_cliqueFaces_step R G hv (ih _ (erase_ssubset hv) n hn) fun N hNW hN1 hN2 => ?_
    have hN : ∀ x, x ∈ N ↔ x ∈ W ∧ G.Adj v x := fun x =>
      ⟨fun h => ⟨hNW h, hN1 x h⟩, fun h => hN2 x h.1 h.2⟩
    have hNs : N ⊂ W := ssubset_of_subset_of_ne hNW fun h =>
      G.irrefl ((hN v).mp (h ▸ hv)).2
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj
    swap
    · exact ih N hNs j hj
    rcases N.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact hZero_cliqueFaces_empty R G 0
    refine acyc_one_of_reach R (r := a) fun b hb => ?_
    have hbN : b ∈ N := hb.1 (mem_singleton_self b)
    refine hG.reach_neighbors hN ha hbN ?_
    by_contra hcon
    have hmem : ∀ {x}, x ∈ N → x ∈ W.erase v := fun h =>
      mem_erase.mpr ⟨((hN _).mp h).2.ne', hNW h⟩
    refine hcase ⟨(W.erase v).filter fun x => Relation.ReflTransGen
      (fun x y => G.Adj x y ∧ x ∈ W.erase v ∧ y ∈ W.erase v) a x, filter_subset _ _,
      ⟨a, mem_filter.mpr ⟨hmem ha, .refl⟩⟩,
      ⟨b, hmem hbN, fun h => hcon (mem_filter.mp h).2⟩, fun x hx y hy hxy => ?_⟩
    exact mem_filter.mpr ⟨hy, (mem_filter.mp hx).2.tail ⟨hxy, (mem_filter.mp hx).1, hy⟩⟩

omit [LinearOrder V] in
theorem induced_cliqueFaces (G : SimpleGraph V) (W : Finset V) :
    Leray.induced (cliqueFaces G univ) W = cliqueFaces G W :=
  Set.ext fun _ => ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨subset_univ _, h.2⟩, h.1⟩⟩

/-- **The clique complex of a chordal graph is `1`-Leray**, over every commutative ring. -/
theorem IsChordal.isLeray (R : Type*) [CommRing R] (hG : IsChordal G) :
    Leray.IsLeray R 1 (cliqueFaces G univ) := fun W i hi => by
  rw [induced_cliqueFaces]
  exact hG.acyc_cliqueFaces R W i hi

/-! ### Induced cycles have homology -/

/-- The clique complex of an induced cycle with at least four vertices has nonzero reduced homology
in degree one. -/
theorem not_hZero_one_of_embedding (k : Type*) [Field k] {n : ℕ} (hn : 4 ≤ n)
    (e : SimpleGraph.cycleGraph n ↪g G) :
    ¬ HZero k (cliqueFaces G (univ.map e.toEmbedding)) 1 := by
  classical
  intro h
  set S := cliqueFaces G (univ.map e.toEmbedding) with hS
  have hadj := cycleGraph_adj_iff_val (n := n) (by omega)
  -- there is no triangle
  have h3 : ∀ s ∈ S, s.card ≠ 3 := by
    rintro s ⟨hs, hs'⟩ h3
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp h3
    simp only [insert_subset_iff, singleton_subset_iff, mem_map, mem_univ, true_and] at hs
    obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩, ⟨z, rfl⟩⟩ := hs
    have h1 := (hadj _ _).mp (e.map_rel_iff.mp (hs' (by simp) (by simp) hxy))
    have h2 := (hadj _ _).mp (e.map_rel_iff.mp (hs' (by simp) (by simp) hxz))
    have h3 := (hadj _ _).mp (e.map_rel_iff.mp (hs' (by simp) (by simp) hyz))
    omega
  -- the boundary is injective on the edges
  have hinj : Function.Injective ((bd k).domRestrict (Finsupp.supported k k (faces S 2))) := by
    refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
    obtain ⟨y, hy, hyz⟩ := h z.1 z.2 hz
    have hy0 : y = 0 := by
      ext s
      by_contra hs
      obtain ⟨h1, h2⟩ := (supp_iff k).mp hy s hs
      exact h3 s h1 h2
    exact Subtype.ext (by rw [← hyz, hy0, map_zero]; rfl)
  -- the image consists of cycles on the vertices
  have hle : LinearMap.range ((bd k).domRestrict (Finsupp.supported k k (faces S 2))) ≤
      cyclesOfCard k S 1 := by
    rintro _ ⟨z, rfl⟩
    refine ⟨?_, bd_bd k z.1⟩
    exact supp_bd k (cliqueFaces_down G _) z.2
  let i₀ : Fin n := ⟨0, by omega⟩
  have hv : ({e i₀} : Finset V) ∈ faces S 1 := ⟨⟨singleton_subset_iff.mpr
    (mem_map_of_mem _ (mem_univ _)), by rw [coe_singleton]; exact G.isClique_singleton _⟩, rfl⟩
  have hlt : cyclesOfCard k S 1 < Finsupp.supported k k (faces S 1) := by
    refine lt_of_le_of_ne inf_le_left fun h1 => ?_
    have h2 : Finsupp.single {e i₀} (1 : k) ∈ cyclesOfCard k S 1 := by
      rw [h1]
      exact Finsupp.single_mem_supported k 1 hv
    have h4 := DFunLike.congr_fun h2.2 ∅
    rw [bd_single, bdFace, sum_singleton, erase_singleton, one_smul, Finsupp.smul_single] at h4
    simp [sgn] at h4
  have hd1 : Module.finrank k (Finsupp.supported k k (faces S 2)) <
      Module.finrank k (Finsupp.supported k k (faces S 1)) := by
    rw [← LinearMap.finrank_range_of_inj hinj]
    exact (Submodule.finrank_mono hle).trans_lt (Submodule.finrank_lt_finrank_of_lt hlt)
  rw [finrank_supported, finrank_supported] at hd1
  have hc1 : (faces S 1).ncard ≤ n := by
    have hsub : faces S 1 ⊆ Set.range fun i : Fin n => ({e i} : Finset V) := by
      rintro s ⟨hs, hs1⟩
      obtain ⟨x, rfl⟩ := card_eq_one.mp hs1
      obtain ⟨i, -, hi⟩ := mem_map.mp (singleton_subset_iff.mp hs.1)
      exact ⟨i, congrArg _ hi⟩
    refine (Set.ncard_le_ncard hsub (Set.finite_range _)).trans ?_
    rw [← Set.image_univ]
    refine (Set.ncard_image_le Set.finite_univ).trans ?_
    rw [Set.ncard_univ, Nat.card_fin]
  have hc2 : n ≤ (faces S 2).ncard := by
    let nx : Fin n → Fin n := fun i =>
      if h : i.1 + 1 < n then ⟨i.1 + 1, h⟩ else i₀
    have hnx : ∀ i, (i.1 + 1 < n ∧ (nx i).1 = i.1 + 1) ∨ (i.1 + 1 = n ∧ (nx i).1 = 0) := fun i => by
      have := i.2
      by_cases h : i.1 + 1 < n
      · exact .inl ⟨h, by simp only [nx, dite_eq_left h]⟩
      · exact .inr ⟨by omega, by simp only [nx, dite_eq_right h, i₀]⟩
    have hf : ∀ i, ({e i, e (nx i)} : Finset V) ∈ faces S 2 := fun i => by
      have h1 : G.Adj (e i) (e (nx i)) := by
        rw [e.map_adj_iff, hadj]
        have := hnx i
        omega
      refine ⟨⟨insert_subset (mem_map_of_mem _ (mem_univ _)) (singleton_subset_iff.mpr
        (mem_map_of_mem _ (mem_univ _))), ?_⟩, card_pair h1.ne⟩
      rw [coe_pair, SimpleGraph.isClique_pair]
      exact fun _ => h1
    have hfi : Function.Injective fun i => ({e i, e (nx i)} : Finset V) := fun i j hij => by
      have h1 : e i ∈ ({e j, e (nx j)} : Finset V) := by
        rw [← show ({e i, e (nx i)} : Finset V) = {e j, e (nx j)} from hij]
        exact mem_insert_self _ _
      have h2 : e j ∈ ({e i, e (nx i)} : Finset V) := by
        rw [show ({e i, e (nx i)} : Finset V) = {e j, e (nx j)} from hij]
        exact mem_insert_self _ _
      rw [mem_insert, mem_singleton, e.injective.eq_iff, e.injective.eq_iff] at h1 h2
      rcases h1 with h1 | h1
      · exact h1
      rcases h2 with h2 | h2
      · exact h2.symm
      have h4 := hnx i
      have h5 := hnx j
      rw [← h1] at h5
      rw [← h2] at h4
      omega
    calc n = (Set.range fun i => ({e i, e (nx i)} : Finset V)).ncard := by
          rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hfi, Nat.card_fin]
      _ ≤ _ := Set.ncard_le_ncard (Set.range_subset_iff.mpr hf) (Set.toFinite _)
  omega

/-- **Chordal graphs and Leray numbers.** Let `k` be a field. A finite graph is chordal if and only
if its clique complex is `1`-Leray over `k`. -/
theorem isLeray_one_cliqueFaces_iff (k : Type*) [Field k] :
    Leray.IsLeray k 1 (cliqueFaces G univ) ↔ IsChordal G := by
  refine ⟨fun h n hn => ⟨fun e => not_hZero_one_of_embedding k hn e ?_⟩, fun h => h.isLeray k⟩
  rw [← induced_cliqueFaces]
  exact h _ 1 le_rfl

end Leray

end TopComb.MonomialIdeals
