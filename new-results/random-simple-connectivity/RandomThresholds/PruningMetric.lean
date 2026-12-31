import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Shortcut-tree interval estimates

The tree is an actual simple graph with unique simple paths. The graph vertices
may project to other tree vertices (the tree of bounded-diameter pieces case).
The endpoint interval-coverage hypothesis is preserved by two-edge shortcut additions.
-/

namespace RandomThresholds.Pruning

open SimpleGraph

section Tree

variable {T : Type*} {A : SimpleGraph T}

/-- The unique simple walk between two vertices of a tree. -/
noncomputable def treeWalk (hA : A.IsTree) (x y : T) : A.Walk x y :=
  (hA.existsUnique_path x y).choose

theorem treeWalk_isPath (hA : A.IsTree) (x y : T) :
    (treeWalk hA x y).IsPath :=
  (hA.existsUnique_path x y).choose_spec.1

theorem treeWalk_eq (hA : A.IsTree) {x y : T} (p : A.Walk x y) (hp : p.IsPath) :
    p = treeWalk hA x y :=
  (hA.existsUnique_path x y).choose_spec.2 p hp

/-- The vertex interval of the unique tree path. -/
def treeInterval (hA : A.IsTree) (x y : T) : Set T :=
  { t | t ∈ (treeWalk hA x y).support }

theorem mem_treeInterval_left (hA : A.IsTree) (x y : T) :
    x ∈ treeInterval hA x y := (treeWalk hA x y).start_mem_support

theorem mem_treeInterval_right (hA : A.IsTree) (x y : T) :
    y ∈ treeInterval hA x y := (treeWalk hA x y).end_mem_support

/-- Every tree walk between x and y contains their interval. -/
theorem treeInterval_subset_walk (hA : A.IsTree) {x y : T} (p : A.Walk x y) :
    ∀ ⦃z⦄, z ∈ treeInterval hA x y → z ∈ p.support := by
  classical
  intro z hz
  have heq := treeWalk_eq hA p.toPath.val p.toPath.isPath
  have hm : z ∈ p.toPath.val.support := by
    rw [heq]
    exact hz
  exact p.support_toPath_subset_support hm

theorem treeInterval_triangle (hA : A.IsTree) (x y z : T) :
    treeInterval hA x y ⊆ treeInterval hA x z ∪ treeInterval hA z y := by
  intro t ht
  have hmem := treeInterval_subset_walk hA ((treeWalk hA x z).append (treeWalk hA z y)) ht
  exact (Walk.mem_support_append_iff _ _).mp hmem

theorem treeInterval_comm (hA : A.IsTree) (x y : T) :
    treeInterval hA x y = treeInterval hA y x := by
  ext t
  have h := treeWalk_eq hA (treeWalk hA x y).reverse (treeWalk_isPath hA x y).reverse
  have hh : (treeWalk hA y x).support = (treeWalk hA x y).support.reverse := by
    rw [← h, Walk.support_reverse]
  change t ∈ (treeWalk hA x y).support ↔ t ∈ (treeWalk hA y x).support
  rw [hh, List.mem_reverse]

/-- Turning at a vertex of a tree interval gives a subinterval. -/
theorem treeInterval_prefix (hA : A.IsTree) {x y z : T} (hz : z ∈ treeInterval hA x y) :
    treeInterval hA x z ⊆ treeInterval hA x y := by
  obtain ⟨p, q, hp, hq, hcat⟩ :=
    (treeWalk_isPath hA x y).mem_support_iff_exists_append.mp hz
  have heq := treeWalk_eq hA p hp
  intro t ht
  change t ∈ (treeWalk hA x y).support
  rw [hcat]
  exact Walk.support_subset_support_append_left p q (by rw [heq]; exact ht)

/-- There is no edge crossing from the exclusive part of one rooted tree
interval to the exclusive part of another. -/
theorem interval_cross (hA : A.IsTree) {o x y u v : T}
    (hu : u ∈ treeInterval hA o x) (hn : u ∉ treeInterval hA o y)
    (hv : v ∈ treeInterval hA o y) (hadj : A.Adj u v) :
    v ∈ treeInterval hA o x := by
  have hnp : u ∉ (treeWalk hA o v).support := fun hm =>
    hn (treeInterval_prefix hA hv hm)
  have hmem : v ∈ (treeWalk hA o u).support :=
    hA.2.mem_support_of_ne_mem_support_of_adj_of_isPath
      (treeWalk_isPath hA o u) (treeWalk_isPath hA o v) hadj hnp
  exact treeInterval_prefix hA hu hmem

/-- A path covered by two vertex sets and with no exclusive crossing
between them must meet their intersection if it starts in the first
and ends in the second. -/
theorem walk_meets_intersection {x y : T} (p : A.Walk x y) (U V : Set T)
    (hx : x ∈ U) (hy : y ∈ V)
    (hcover : ∀ z ∈ p.support, z ∈ U ∨ z ∈ V)
    (hcross : ∀ ⦃u v⦄, A.Adj u v → u ∈ U → u ∉ V → v ∈ V → v ∈ U) :
    ∃ z ∈ p.support, z ∈ U ∧ z ∈ V := by
  induction p with
  | nil =>
    exact ⟨_, Walk.start_mem_support _, hx, hy⟩
  | @cons x t y hxt p ih =>
    by_cases hxV : x ∈ V
    · exact ⟨x, Walk.start_mem_support _, hx, hxV⟩
    have htmem : t ∈ (Walk.cons hxt p).support := by
      simp [Walk.support_cons]
    have htU : t ∈ U := by
      rcases hcover t htmem with ht | ht
      · exact ht
      · exact hcross hxt hx hxV ht
    obtain ⟨z, hz, hzU, hzV⟩ := ih htU hy (fun z hz =>
      hcover z (by simp [Walk.support_cons, hz]))
    exact ⟨z, by simp [Walk.support_cons, hz], hzU, hzV⟩

/-- A vertex belongs to all three pairwise tree intervals. -/
theorem treeInterval_median (hA : A.IsTree) (x y z : T) :
    ∃ t, t ∈ treeInterval hA x y ∧ t ∈ treeInterval hA x z ∧
      t ∈ treeInterval hA z y := by
  obtain ⟨t, ht, htU, htV⟩ := walk_meets_intersection (treeWalk hA x y)
    (treeInterval hA z x) (treeInterval hA z y)
    (mem_treeInterval_right hA z x) (mem_treeInterval_right hA z y)
    (fun t ht => by
      have hh := treeInterval_triangle hA x y z ht
      rwa [treeInterval_comm hA x z] at hh)
    (by intro u v h hx hn hy; exact interval_cross hA hx hn hy h)
  exact ⟨t, ht, by rwa [treeInterval_comm hA x z], htV⟩

end Tree

#print axioms treeInterval_triangle
#print axioms treeInterval_median


section Shortcuts

variable {T V : Type*} {A : SimpleGraph T} (hA : A.IsTree)
variable (φ : V → T) (rep : T → V)

/-- For every edge, representatives of the tree interval between the
projected endpoints are within m of at least one endpoint. The graph of
bounded-diameter sphere pieces satisfies this with m their diameter. -/
def CoversIntervals (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → ∀ ⦃t : T⦄,
    t ∈ treeInterval hA (φ u) (φ v) →
      G.dist (rep t) u ≤ m ∨ G.dist (rep t) v ≤ m

/-- The two possible edge types of the terminal tree of spaces. In the
second case the intermediate tree node is the sphere-piece node, whose
representative is near an endpoint. -/
theorem coversIntervals_piece_edges (G : SimpleGraph V)
    (hrep : ∀ x, rep (φ x) = x) (K : ℕ)
    (hpiece : ∀ ⦃u v : V⦄, G.Adj u v →
      A.Adj (φ u) (φ v) ∨ ∃ w : T,
        A.Adj (φ u) w ∧ A.Adj w (φ v) ∧
          (G.dist (rep w) u ≤ K ∨ G.dist (rep w) v ≤ K)) :
    CoversIntervals hA φ rep G K := by
  intro u v huv t ht
  rcases hpiece huv with h | ⟨w, huw, hwv, hw⟩
  · have hm := treeInterval_subset_walk hA (Walk.cons h Walk.nil) ht
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> simp [hrep]
  · have hm := treeInterval_subset_walk hA
      (Walk.cons huw (Walk.cons hwv Walk.nil)) ht
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · simp [hrep]
    · exact hw
    · simp [hrep]

/-- Adding shortcuts whose endpoints are joined by an old two-edge path
increases the interval coverage bound by at most one. -/
theorem coversIntervals_shortcut {G H : SimpleGraph V} (hG : G.Connected)
    (hH : H.Connected) (hGH : G ≤ H)
    (hadd : ∀ ⦃u v : V⦄, H.Adj u v → G.Adj u v ∨
      ∃ z, G.Adj u z ∧ G.Adj z v)
    {m : ℕ} (hcov : CoversIntervals hA φ rep G m) :
    CoversIntervals hA φ rep H (m+1) := by
  intro u v huv t ht
  have hmono (a b : V) : H.dist a b ≤ G.dist a b :=
    (hG a b).dist_anti hGH
  rcases hadd huv with hold | ⟨z, huz, hzv⟩
  · rcases hcov hold ht with h | h
    · left
      exact le_trans (hmono _ _) (by omega)
    · right
      exact le_trans (hmono _ _) (by omega)
  · have hinterval := treeInterval_triangle hA (φ u) (φ v) (φ z) ht
    rcases hinterval with ht₁ | ht₂
    · rcases hcov huz ht₁ with hu | hz
      · left
        exact le_trans (hmono _ _) (by omega)
      · left
        have ht := hH.dist_triangle (u := rep t) (v := z) (w := u)
        have hzu : H.dist z u = 1 :=
          dist_eq_one_iff_adj.mpr (hGH huz).symm
        have hm := hmono (rep t) z
        omega
    · rcases hcov hzv ht₂ with hz | hv
      · right
        have ht := hH.dist_triangle (u := rep t) (v := z) (w := v)
        have hzv' : H.dist z v = 1 :=
          dist_eq_one_iff_adj.mpr (hGH hzv)
        have hm := hmono (rep t) z
        omega
      · right
        exact le_trans (hmono _ _) (by omega)

/-- Exact depth bound after any finite sequence of shortcut rounds. -/
theorem coversIntervals_iterate (G : ℕ → SimpleGraph V)
    (hconn : ∀ n, (G n).Connected)
    (hmono : ∀ n, G n ≤ G (n+1))
    (hadd : ∀ n, ∀ ⦃u v : V⦄, (G (n+1)).Adj u v → (G n).Adj u v ∨
      ∃ z, (G n).Adj u z ∧ (G n).Adj z v)
    {m : ℕ} (hbase : CoversIntervals hA φ rep (G 0) m) (n : ℕ) :
    CoversIntervals hA φ rep (G n) (m+n) := by
  induction n with
  | zero => simpa using hbase
  | succ n ih =>
    exact coversIntervals_shortcut hA φ rep (hconn n) (hconn (n+1))
      (hmono n) (hadd n) ih

/-- Every projected interval representative is near some vertex of any
walk between its endpoints. -/
theorem walk_coversIntervals (G : SimpleGraph V) (hrep : ∀ x, rep (φ x) = x)
    {m : ℕ} (hcov : CoversIntervals hA φ rep G m)
    {x y : V} (p : G.Walk x y) {t : T}
    (ht : t ∈ treeInterval hA (φ x) (φ y)) :
    ∃ z ∈ p.support, G.dist (rep t) z ≤ m := by
  induction p with
  | @nil x =>
    have heq := treeWalk_eq hA (Walk.nil : A.Walk (φ x) (φ x)) (by simp)
    change t ∈ (treeWalk hA (φ x) (φ x)).support at ht
    rw [← heq] at ht
    simp only [Walk.support_nil, List.mem_singleton] at ht
    subst t
    exact ⟨_, Walk.start_mem_support _, by simp [hrep]⟩
  | @cons x z y h_xz p ih =>
    rcases treeInterval_triangle hA (φ x) (φ y) (φ z) ht with h₁ | h₂
    · rcases hcov h_xz h₁ with h | h
      · exact ⟨x, Walk.start_mem_support _, h⟩
      · exact ⟨z, by simp [Walk.support_cons], h⟩
    · obtain ⟨v, hv, hdist⟩ := ih h₂
      exact ⟨v, by simp [Walk.support_cons, hv], hdist⟩

/-- The tree representative of the median is within twice the edge
interval coverage bound of any vertex on a shortest graph walk. -/
theorem geodesic_near_interval (G : SimpleGraph V) (hconn : G.Connected)
    (hrep : ∀ x, rep (φ x) = x)
    {m : ℕ} (hcov : CoversIntervals hA φ rep G m)
    {x y : V} (p : G.Walk x y) (hp : p.length = G.dist x y)
    {a : V} (ha : a ∈ p.support) :
    ∃ t ∈ treeInterval hA (φ x) (φ y), G.dist a (rep t) ≤ 2*m := by
  obtain ⟨t, ht, hta, htb⟩ := treeInterval_median hA (φ x) (φ y) (φ a)
  obtain ⟨p₁, p₂, hsplit⟩ := Walk.mem_support_iff_exists_append.mp ha
  obtain ⟨u, hu, hdu⟩ := walk_coversIntervals hA φ rep G hrep hcov p₁ hta
  obtain ⟨v, hv, hdv⟩ := walk_coversIntervals hA φ rep G hrep hcov p₂ htb
  obtain ⟨q₁,q₂,hq⟩ := Walk.mem_support_iff_exists_append.mp hu
  obtain ⟨r₁,r₂,hr⟩ := Walk.mem_support_iff_exists_append.mp hv
  have hsub : (q₂.append r₁).IsSubwalk p := by
    refine ⟨q₁,r₂,?_⟩
    rw [hsplit, hq, hr]
    simp [Walk.append_assoc]
  have hgeo := G.length_eq_dist_of_subwalk hp hsub
  have hsum : q₂.length + r₁.length = G.dist u v := by
    simpa [Walk.length_append] using hgeo
  have huv := hconn.dist_triangle (u := u) (v := rep t) (w := v)
  rw [G.dist_comm (u := u) (v := rep t)] at huv
  have hua := G.dist_le q₂
  have hav := G.dist_le r₁
  have htua := hconn.dist_triangle (u := a) (v := u) (w := rep t)
  have htav := hconn.dist_triangle (u := a) (v := v) (w := rep t)
  rw [G.dist_comm (u := a) (v := u), G.dist_comm (u := u) (v := rep t)] at htua
  rw [G.dist_comm (u := v) (v := rep t)] at htav
  refine ⟨t, ht, ?_⟩
  omega

/-- Three shortest walks are vertexwise 3m-slim. This is the combinatorial
shortcut-tree metric estimate used in the local coarse globalization. -/
theorem shortcut_thin_triangle (G : SimpleGraph V) (hconn : G.Connected)
    (hrep : ∀ x, rep (φ x) = x)
    {m : ℕ} (hcov : CoversIntervals hA φ rep G m)
    {x y z : V}
    (p : G.Walk x y) (hp : p.length = G.dist x y)
    (q : G.Walk x z) (r : G.Walk z y)
    {a : V} (ha : a ∈ p.support) :
    ∃ b, (b ∈ q.support ∨ b ∈ r.support) ∧ G.dist a b ≤ 3*m := by
  obtain ⟨t, ht, had⟩ := geodesic_near_interval hA φ rep G hconn hrep hcov p hp ha
  rcases treeInterval_triangle hA (φ x) (φ y) (φ z) ht with h₁ | h₂
  · obtain ⟨b,hb,hdb⟩ := walk_coversIntervals hA φ rep G hrep hcov q h₁
    refine ⟨b, Or.inl hb, ?_⟩
    have hh := hconn.dist_triangle (u := a) (v := rep t) (w := b)
    omega
  · obtain ⟨b,hb,hdb⟩ := walk_coversIntervals hA φ rep G hrep hcov r h₂
    refine ⟨b, Or.inr hb, ?_⟩
    have hh := hconn.dist_triangle (u := a) (v := rep t) (w := b)
    omega

/-- Combined bound for a tree-of-pieces graph after D inverse collapse
rounds. No cardinality or finiteness assumption on the covered graph is used. -/
theorem thin_triangle_after_piece_shortcuts (hTree : A.IsTree) (G : ℕ → SimpleGraph V)
    (hconn : ∀ n, (G n).Connected)
    (hmono : ∀ n, G n ≤ G (n+1))
    (hadd : ∀ n, ∀ ⦃u v : V⦄, (G (n+1)).Adj u v → (G n).Adj u v ∨
      ∃ z, (G n).Adj u z ∧ (G n).Adj z v)
    (hrep : ∀ x, rep (φ x) = x) (K D : ℕ)
    (hpiece : ∀ ⦃u v : V⦄, (G 0).Adj u v →
      A.Adj (φ u) (φ v) ∨ ∃ w : T,
        A.Adj (φ u) w ∧ A.Adj w (φ v) ∧
          ((G 0).dist (rep w) u ≤ K ∨ (G 0).dist (rep w) v ≤ K))
    {x y z : V} (p : (G D).Walk x y)
    (hp : p.length = (G D).dist x y)
    (q : (G D).Walk x z) (r : (G D).Walk z y)
    {a : V} (ha : a ∈ p.support) :
    ∃ b, (b ∈ q.support ∨ b ∈ r.support) ∧ (G D).dist a b ≤ 3*(K+D) := by
  have hbase := coversIntervals_piece_edges hTree φ rep (G 0) hrep K hpiece
  have hcov := coversIntervals_iterate hTree φ rep G hconn hmono hadd hbase D
  exact shortcut_thin_triangle hTree φ rep (G D) (hconn D) hrep hcov p hp q r ha

end Shortcuts

#print axioms coversIntervals_shortcut
#print axioms coversIntervals_iterate
#print axioms geodesic_near_interval
#print axioms shortcut_thin_triangle
#print axioms thin_triangle_after_piece_shortcuts

end RandomThresholds.Pruning
