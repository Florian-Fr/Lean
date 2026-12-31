import RandomThresholds.PoolMomentsTransfer

set_option autoImplicit false
noncomputable section
open Finset MeasureTheory ProbabilityTheory SimpleGraph Filter Topology
open scoped BigOperators Classical
namespace RandomThresholds
open ActualWitnessPaths WitnessCounting WitnessTransport RootRelabel RootAggregate

/-- Local geometric soundness required of the actual disk template:
the unknown edge tests plus the exposed pole incidences suffice to
identify the two genuine edge-path classes. The verified quadrangle
catalogue supplies this for each actual disk. -/
def DiskTemplateSound {D : DiskType} (T : Template D) : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (r x : Fin n)
    (φ : Role D ↪ Fin n), r ≠ x →
    (∀ v, φ v ≠ r ∧ φ v ≠ x) →
    (∀ j : Fin 2, G.Adj r (φ (Sum.inl j)) ∧ G.Adj (φ (Sum.inl j)) x) →
    (∀ j : Fin D.a, G.Adj r (φ (Sum.inr (Sum.inl j)))) →
    (∀ j : Fin D.b, G.Adj (φ (Sum.inr (Sum.inr (Sum.inl j)))) x) →
    (∀ e ∈ T.edges, Sym2.map φ e ∈ G.edgeSet) →
    ∃ (hrz : G.Adj r (φ (Sum.inl 0))) (hzx : G.Adj (φ (Sum.inl 0)) x)
      (hrw : G.Adj r (φ (Sum.inl 1))) (hwx : G.Adj (φ (Sum.inl 1)) x),
      twoEdgeClass G r (φ (Sum.inl 0)) x hrz hzx =
        twoEdgeClass G r (φ (Sum.inl 1)) x hrw hwx

def PolePool.stateEmbedding {n : ℕ} {r x : Fin n} {O : Finset (Sym2 (Fin n))}
    (P : PolePool r x O) : Fin (P.m+2) ↪ Fin n :=
  ⟨fun u => P.embed (Sum.inl u),fun _ _ h => Sum.inl.inj (P.embed.injective h)⟩

theorem polePool_state_adj {n : ℕ} (G : SimpleGraph (Fin n)) (r x : Fin n)
    (P : PolePool r x (observedEdges (twoPoleTests r x) G)) (u : Fin (P.m+2)) :
    G.Adj r (P.stateEmbedding u) ∧ G.Adj (P.stateEmbedding u) x := by
  have h := P.state_mem u
  rw [poleClass_graph] at h
  have hh := (mem_filter.mp h).2
  change G.Adj r (P.embed (Sum.inl u)) ∧ G.Adj (P.embed (Sum.inl u)) x
  simpa [adj_comm G x] using hh

def polePoolClass {n : ℕ} (G : SimpleGraph (Fin n)) (r x : Fin n)
    (P : PolePool r x (observedEdges (twoPoleTests r x) G)) (u : Fin (P.m+2)) :
    G.cliqueComplex.EdgePathClass r x :=
  twoEdgeClass G r (P.stateEmbedding u) x (polePool_state_adj G r x P u).1 (polePool_state_adj G r x P u).2

theorem rootBlock_endpoint_zero {K : Type*} (typ : K → DiskType) {k m A B D : ℕ}
    (r : Fin (m+1)) (f : Candidates typ k (m+1) A B D) (j : Fin k) :
    rootPoolEquiv r (blockMap typ f.1 f.2 j (Sum.inl 0)) =
      Sum.inl (candidateStateMap typ r f j.castSucc) := by
  change Sum.inl (rootStateEquiv r (stateSlot f.2.1 j 0)) =
    Sum.inl (rootStateEquiv r (stateMap f.2.1 j.castSucc))
  rfl

theorem rootBlock_endpoint_one {K : Type*} (typ : K → DiskType) {k m A B D : ℕ}
    (r : Fin (m+1)) (f : Candidates typ k (m+1) A B D) (j : Fin k) :
    rootPoolEquiv r (blockMap typ f.1 f.2 j (Sum.inl 1)) =
      Sum.inl (candidateStateMap typ r f j.succ) := by
  rfl

/-- Each actual counted block is a true homotopy witness on the original
graph, using only the required tests plus pole-star incidences. -/
theorem polePool_block_sound {K : Type*} [Fintype K] (typ : K → DiskType)
    (T : ∀ h, BalancedTemplate (typ h)) (hSound : ∀ h, DiskTemplateSound (Tp typ T h))
    {n : ℕ} (G : SimpleGraph (Fin n)) (r x : Fin n) (hne : r≠x)
    (P : PolePool r x (observedEdges (twoPoleTests r x) G)) {k : ℕ}
    (u : Fin (P.m+2)) (f : Candidates typ k (P.m+2) P.A P.B P.D) (j : Fin k)
    (htests : ∀ e ∈ blockTests typ (Tp typ T) f.1 f.2 j,
      Sym2.map (rootPoolEquiv u) e ∈ (G.comap P.embed).edgeSet) :
    polePoolClass G r x P (candidateStateMap typ u f j.castSucc) =
      polePoolClass G r x P (candidateStateMap typ u f j.succ) := by
  let φ := (blockMap typ f.1 f.2 j).trans ((rootPoolEquiv u).toEmbedding.trans P.embed)
  have hfree : ∀ v, φ v ≠ r ∧ φ v ≠ x := by
    intro v
    have hv := P.embed_poleFree ((rootPoolEquiv u) (blockMap typ f.1 f.2 j v))
    exact ⟨(mem_erase.mp (mem_erase.mp hv).2).1,(mem_erase.mp hv).1⟩
  have hs : ∀ t : Fin 2, G.Adj r (φ (Sum.inl t)) ∧ G.Adj (φ (Sum.inl t)) x := by
    intro t
    change G.Adj r (P.stateEmbedding (rootStateEquiv u (stateSlot f.2.1 j t))) ∧
      G.Adj (P.stateEmbedding (rootStateEquiv u (stateSlot f.2.1 j t))) x
    exact polePool_state_adj G r x P _
  have hL : ∀ t : Fin (typ (f.1 j)).a, G.Adj r (φ (Sum.inr (Sum.inl t))) := by
    intro t
    have hh := P.left_mem (f.2.2.1 (slotEquivA typ f.1 ⟨j,t⟩))
    rw [poleClass_graph] at hh
    exact of_decide_eq_true (mem_filter.mp hh).2.1
  have hR : ∀ t : Fin (typ (f.1 j)).b, G.Adj (φ (Sum.inr (Sum.inr (Sum.inl t)))) x := by
    intro t
    have hh := P.right_mem (f.2.2.2.1 (slotEquivB typ f.1 ⟨j,t⟩))
    rw [poleClass_graph] at hh
    exact (of_decide_eq_true (mem_filter.mp hh).2.2).symm
  have htest : ∀ e ∈ (Tp typ T (f.1 j)).edges, Sym2.map φ e ∈ G.edgeSet := by
    intro e he
    have hh := htests (Sym2.map (blockMap typ f.1 f.2 j) e) (mem_image.mpr ⟨e,he,rfl⟩)
    induction e using Sym2.inductionOn with
    | hf a b =>
      simp only [Sym2.map_mk,mem_edgeSet] at hh ⊢
      exact hh
  obtain ⟨ha,hb,hc,hd,he⟩ := hSound (f.1 j) G r x φ hne hfree hs hL hR htest
  have he0 : φ (Sum.inl 0) = P.stateEmbedding (candidateStateMap typ u f j.castSucc) := by
    exact congrArg P.embed (rootBlock_endpoint_zero typ u f j)
  have he1 : φ (Sum.inl 1) = P.stateEmbedding (candidateStateMap typ u f j.succ) := by
    exact congrArg P.embed (rootBlock_endpoint_one typ u f j)
  unfold polePoolClass
  simp only [he0,he1] at he
  exact he

theorem polePool_active_mass {K : Type*} [Fintype K] (typ : K → DiskType)
    (T : ∀ h, BalancedTemplate (typ h)) (hSound : ∀ h, DiskTemplateSound (Tp typ T h))
    {n : ℕ} (G : SimpleGraph (Fin n)) (r x : Fin n) (hne : r≠x)
    (P : PolePool r x (observedEdges (twoPoleTests r x) G)) (k : ℕ) :
    (univ.filter (fun u => 0 < rootCount typ (Tp typ T) (k:=k) u (G.comap P.embed).edgeSet)).card ≤
      (mergeUnion (largeReachableBlocks (sameClassGraph (polePoolClass G r x P)) univ (k+1))).card :=
  rootCount_active_mass typ (Tp typ T) (G.comap P.embed).edgeSet (polePoolClass G r x P)
    (fun u f j ht => polePool_block_sound typ T hSound G r x hne P u f j ht)

end RandomThresholds
