import RandomThresholds.PruningBlockTree

/-! Contract connected clusters in a spanning tree (in particular disjoint
connector stars of the lifted graph of spaces). The quotient remains a
tree; interval coverage and graph distance bounds descend. -/
namespace RandomThresholds.Pruning

open SimpleGraph

variable {V W : Type*} (π : V → W)

/-- The simple quotient graph, suppressing edges whose endpoints coincide
after contraction. Multiple crossing lifts may become one quotient edge. -/
def quotientGraph (G : SimpleGraph V) : SimpleGraph W where
  Adj a b := a ≠ b ∧ ∃ x y : V, π x = a ∧ π y = b ∧ G.Adj x y
  symm := ⟨fun {_a _b} h => ⟨h.1.symm,by
    obtain ⟨x,y,hx,hy,hxy⟩ := h.2
    exact ⟨y,x,hy,hx,hxy.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {G : SimpleGraph V}

theorem quotientGraph_adj {u v : V} (h : G.Adj u v) (hne : π u ≠ π v) :
    (quotientGraph π G).Adj (π u) (π v) := ⟨hne,u,v,rfl,rfl,h⟩

theorem quotientGraph_mono {A B : SimpleGraph V} (h : A ≤ B) :
    quotientGraph π A ≤ quotientGraph π B := by
  intro a b hab
  obtain ⟨hne,x,y,hx,hy,hxy⟩ := hab
  exact ⟨hne,x,y,hx,hy,h hxy⟩

/-- Project an actual walk, skipping exactly those edges contracted to a
point. The construction works without any finite vertex hypothesis. -/
noncomputable def quotientWalk (π : V → W) (G : SimpleGraph V) :
    ∀ {x y : V}, G.Walk x y → (quotientGraph π G).Walk (π x) (π y)
  | _, _, .nil => .nil
  | x, _, .cons (v := z) e p => by
    classical
    exact if h : π x = π z then (quotientWalk π G p).copy h.symm rfl
      else .cons (quotientGraph_adj π e h) (quotientWalk π G p)

theorem quotientWalk_length_le {x y : V} (p : G.Walk x y) :
    (quotientWalk π G p).length ≤ p.length := by
  classical
  induction p with
  | nil => simp [quotientWalk]
  | @cons x z y e p ih =>
    by_cases h : π x = π z
    · simp [quotientWalk,h,Walk.length_copy]
      omega
    · simp [quotientWalk,h,ih]

/-- Every vertex of the projected walk is the image of an actual vertex
of the original walk, including endpoints of collapsed edges. -/
theorem quotientWalk_support {x y : V} (p : G.Walk x y) {w : W}
    (hw : w ∈ (quotientWalk π G p).support) :
    ∃ v ∈ p.support, π v = w := by
  classical
  induction p with
  | nil =>
    simp [quotientWalk] at hw
    exact ⟨_,by simp,hw.symm⟩
  | @cons x z y e p ih =>
    by_cases h : π x = π z
    · simp [quotientWalk,h,Walk.support_copy] at hw
      obtain ⟨v,hv,hvw⟩ := ih hw
      exact ⟨v,by simp [Walk.support_cons,hv],hvw⟩
    · simp [quotientWalk,h,Walk.support_cons] at hw
      rcases hw with hw|hw
      · exact ⟨x,by simp [Walk.support_cons],hw.symm⟩
      · obtain ⟨v,hv,hvw⟩ := ih hw
        exact ⟨v,by simp [Walk.support_cons,hv],hvw⟩

theorem quotientGraph_connected (hc : G.Connected) (hsurj : Function.Surjective π) :
    (quotientGraph π G).Connected := by
  let _ : Nonempty W := hc.nonempty.map π
  refine ⟨?_⟩
  intro a b
  obtain ⟨x,rfl⟩ := hsurj a
  obtain ⟨y,rfl⟩ := hsurj b
  obtain ⟨p⟩ := hc x y
  exact ⟨quotientWalk π G p⟩

theorem quotientGraph_dist_le (hc : G.Connected) (x y : V) :
    (quotientGraph π G).dist (π x) (π y) ≤ G.dist x y := by
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist x y
  rw [← hp]
  exact (dist_le (quotientWalk π G p)).trans (quotientWalk_length_le π p)

/-- A general walk-lifting lemma for graph quotients with connected fibers.
The target may be an edge-deleted quotient; its crossing edges need only
have some retained actual lift. -/
theorem lift_reachable {H : SimpleGraph W}
    (hfiber : ∀ x y : V, π x = π y → G.Reachable x y)
    (hlift : ∀ ⦃a b : W⦄, H.Adj a b → ∃ x y : V, π x = a ∧ π y = b ∧ G.Adj x y)
    {a b : W} (p : H.Walk a b) :
    ∀ x y : V, π x = a → π y = b → G.Reachable x y := by
  induction p with
  | nil => exact fun x y hx hy => hfiber x y (hx.trans hy.symm)
  | @cons a c b e p ih =>
    intro x y hx hy
    obtain ⟨u,v,hu,hv,huv⟩ := hlift e
    exact (hfiber x u (hx.trans hu.symm)).trans (huv.reachable.trans (ih v y hv hy))

/-- Any connected-cluster tree contraction remains acyclic. The proof
lifts a hypothetical path bypassing a quotient edge back to a path
bypassing a genuine tree edge, which is impossible. -/
theorem quotientTree_acyclic (hG : G.IsTree)
    (hfiber : ∀ x y : V, π x = π y →
      ∃ p : G.Walk x y, ∀ z ∈ p.support, π z = π x) :
    (quotientGraph π G).IsAcyclic := by
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  intro a b hab
  apply isBridge_iff.mpr
  obtain ⟨hne,u,v,hu,hv,huv⟩ := hab
  rintro ⟨p⟩
  have hb := isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic huv
  apply (isBridge_iff.mp hb)
  apply lift_reachable (G := G.deleteEdges {s(u,v)})
    (H := (quotientGraph π G).deleteEdges {s(a,b)}) π _ _ p u v hu hv
  · intro x y hxy
    obtain ⟨q,hq⟩ := hfiber x y hxy
    apply reachable_deleteEdges_iff_exists_walk.mpr
    refine ⟨q,?_⟩
    intro he
    have hu' := hq u (q.fst_mem_support_of_mem_edges he)
    have hv' := hq v (q.snd_mem_support_of_mem_edges he)
    exact hne (hu.symm.trans (hu'.trans (hv'.symm.trans hv)))
  · intro c d hcd
    obtain ⟨hcd,hne'⟩ := deleteEdges_adj.mp hcd
    obtain ⟨_,x,y,hx,hy,hxy⟩ := hcd
    refine ⟨x,y,hx,hy,deleteEdges_adj.mpr ⟨hxy,?_⟩⟩
    intro he
    apply hne'
    apply Set.mem_singleton_iff.mpr
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Sym2.eq_iff.mpr (Or.inl ⟨hx.symm.trans hu,hy.symm.trans hv⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨hx.symm.trans hv,hy.symm.trans hu⟩)

theorem quotientTree_isTree (hG : G.IsTree) (hsurj : Function.Surjective π)
    (hfiber : ∀ x y : V, π x = π y →
      ∃ p : G.Walk x y, ∀ z ∈ p.support, π z = π x) :
    (quotientGraph π G).IsTree :=
  ⟨quotientGraph_connected π hG.connected hsurj,quotientTree_acyclic π hG hfiber⟩

/-- The contracted tree interval is covered by images of the original
tree interval, since the original tree walk projects to a quotient walk. -/
theorem quotientInterval_lift (hG : G.IsTree) (hQ : (quotientGraph π G).IsTree)
    {x y : V} {w : W} (hw : w ∈ treeInterval hQ (π x) (π y)) :
    ∃ v ∈ treeInterval hG x y, π v = w := by
  have hm := treeInterval_subset_walk hQ (quotientWalk π G (treeWalk hG x y)) hw
  obtain ⟨v,hv,he⟩ := quotientWalk_support π _ hm
  exact ⟨v,hv,he⟩

/-- Contract connected clusters simultaneously in both a graph and its
controlling spanning tree. Exact interval coverage descends, without
increasing the constant. -/
theorem coverage_descends {S : SimpleGraph V} (hS : S.IsTree)
    (hG : G.Connected) (hQ : (quotientGraph π S).IsTree) (K : ℕ)
    (hcov : CoversIntervals hS id id G K) :
    CoversIntervals hQ id id (quotientGraph π G) K := by
  intro a b hab w hw
  obtain ⟨_,x,y,hx,hy,hxy⟩ := hab
  change w ∈ treeInterval hQ a b at hw
  rw [← hx,← hy] at hw
  obtain ⟨z,hz,hzw⟩ := quotientInterval_lift π hS hQ hw
  rcases hcov hxy hz with h|h
  · left
    have hh := quotientGraph_dist_le π hG z x
    rw [hzw,hx] at hh
    exact hh.trans h
  · right
    have hh := quotientGraph_dist_le π hG z y
    rw [hzw,hy] at hh
    exact hh.trans h

section ConnectorContraction

variable {T : Type*} (φ : V → T) {A : SimpleGraph T}
variable [∀ t, Finite (Fiber φ t)]

/-- The connector contraction proof, as used for the residual lifted
graph of spaces: every cluster is joined by crossing edges only, so the
chosen global spanning tree necessarily retains its entire connector
paths. Contracting the clusters produces the actual terminal graph
with the same interval-coverage constant. -/
theorem terminal_connector_contraction_coverage
    (hA : A.IsTree) (hG : G.Connected)
    (hconn : ∀ t, (G.induce {v : V | φ v = t}).Connected)
    (hcross : ∀ ⦃u v : V⦄, G.Adj u v → φ u ≠ φ v → A.Adj (φ u) (φ v))
    (hunique : ∀ ⦃u v a b : V⦄, G.Adj u v → G.Adj a b →
      φ u ≠ φ v → φ u = φ a → φ v = φ b → u = a ∧ v = b)
    (K : ℕ) (hK : ∀ t, Nat.card (Fiber φ t) ≤ K+1)
    (hsurj : Function.Surjective π)
    (hcluster : ∀ x y : V, π x = π y →
      ∃ p : G.Walk x y, (∀ z ∈ p.support, π z = π x) ∧
        ∀ e ∈ p.edges, ∃ u v : V, e = s(u,v) ∧ φ u ≠ φ v) :
    ∃ S : SimpleGraph W, ∃ hS : S.IsTree,
      S ≤ quotientGraph π G ∧ CoversIntervals hS id id (quotientGraph π G) K := by
  obtain ⟨S,hS,hSG,hcov⟩ := spanning_tree_coverage_from_fibers φ hA hG hconn
    hcross hunique K hK
  have hfib (x y : V) (heq : π x = π y) :
      ∃ q : S.Walk x y, ∀ z ∈ q.support, π z = π x := by
    obtain ⟨p,hp,hp'⟩ := hcluster x y heq
    have hmem (e : Sym2 V) (he : e ∈ p.edges) : e ∈ S.edgeSet := by
      obtain ⟨u,v,rfl,hne⟩ := hp' e he
      have huv := G.mem_edgeSet.mp (p.edges_subset_edgeSet he)
      exact S.mem_edgeSet.mpr (bridge_mem_spanning hSG hS.connected
        (crossing_isBridge φ hA hcross hunique huv hne))
    refine ⟨p.transfer S hmem,?_⟩
    intro z hz
    rw [Walk.support_transfer] at hz
    exact hp z hz
  have hquot := quotientTree_isTree π hS hsurj hfib
  exact ⟨quotientGraph π S,hquot,quotientGraph_mono π hSG,
    coverage_descends π hS hG hquot K hcov⟩

/-- Complete combinatorial terminal-graph and inverse-shortcut metric
bound, with genuinely contracted connector paths. It leaves only the
geometric construction of the lifted graph of spaces as input. -/
theorem thin_triangle_after_connector_contraction
    (hA : A.IsTree) (hG : G.Connected)
    (hconn : ∀ t, (G.induce {v : V | φ v = t}).Connected)
    (hcross : ∀ ⦃u v : V⦄, G.Adj u v → φ u ≠ φ v → A.Adj (φ u) (φ v))
    (hunique : ∀ ⦃u v a b : V⦄, G.Adj u v → G.Adj a b →
      φ u ≠ φ v → φ u = φ a → φ v = φ b → u = a ∧ v = b)
    (K : ℕ) (hK : ∀ t, Nat.card (Fiber φ t) ≤ K+1)
    (hsurj : Function.Surjective π)
    (hcluster : ∀ x y : V, π x = π y →
      ∃ p : G.Walk x y, (∀ z ∈ p.support, π z = π x) ∧
        ∀ e ∈ p.edges, ∃ u v : V, e = s(u,v) ∧ φ u ≠ φ v)
    (Gseq : ℕ → SimpleGraph W) (hbase : Gseq 0 = quotientGraph π G)
    (hseq : ∀ n, (Gseq n).Connected)
    (hmono : ∀ n, Gseq n ≤ Gseq (n+1))
    (hadd : ∀ n, ∀ ⦃u v : W⦄, (Gseq (n+1)).Adj u v → (Gseq n).Adj u v ∨
      ∃ z, (Gseq n).Adj u z ∧ (Gseq n).Adj z v)
    (D : ℕ) {x y z : W} (p : (Gseq D).Walk x y)
    (hp : p.length = (Gseq D).dist x y)
    (q : (Gseq D).Walk x z) (r : (Gseq D).Walk z y) {a : W} (ha : a ∈ p.support) :
    ∃ b, (b ∈ q.support ∨ b ∈ r.support) ∧ (Gseq D).dist a b ≤ 3*(K+D) := by
  obtain ⟨S,hS,_,hc⟩ := terminal_connector_contraction_coverage π φ hA hG hconn
    hcross hunique K hK hsurj hcluster
  have hcov : CoversIntervals hS id id (Gseq 0) K := hbase ▸ hc
  have hcov' := coversIntervals_iterate hS id id Gseq hseq hmono hadd hcov D
  exact shortcut_thin_triangle hS id id (Gseq D) (hseq D) (fun _ => rfl) hcov' p hp q r ha

end ConnectorContraction

#print axioms quotientWalk_length_le
#print axioms quotientWalk_support
#print axioms quotientTree_isTree
#print axioms quotientInterval_lift
#print axioms coverage_descends
#print axioms terminal_connector_contraction_coverage
#print axioms thin_triangle_after_connector_contraction

end RandomThresholds.Pruning
