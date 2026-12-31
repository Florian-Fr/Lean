import RandomThresholds.GiantProbability
import RandomThresholds.RootRelabel

set_option autoImplicit false
noncomputable section
open Finset MeasureTheory ProbabilityTheory SimpleGraph Filter Topology
open scoped BigOperators Classical
namespace RandomThresholds
open ActualWitnessPaths WitnessCounting RootRelabel UpperPathMoments

theorem positive_pathCount_exists {ι X : Type*} [DecidableEq ι] [Fintype X]
    (T : X → Finset ι) (ω : Set ι) (h : 0 < pathCount T ω) :
    ∃ x, ∀ e ∈ T x, e ∈ ω := by
  by_contra H
  have H0 (x : X) : ω ∉ testEvent (T x) := fun hx => H ⟨x,hx⟩
  unfold pathCount at h
  simp [Set.indicator_of_notMem,H0] at h

/-- State labels of a witnessed path are genuinely distinct and start
at its specified root. -/
def candidateStateMap {K : Type*} (typ : K → DiskType) {k m A B D : ℕ}
    (r : Fin (m+1)) (f : Candidates typ k (m+1) A B D) : Fin (k+1) ↪ Fin (m+1) :=
  (stateMap f.2.1).trans (rootStateEquiv r).toEmbedding

@[simp] theorem candidateStateMap_zero {K : Type*} (typ : K → DiskType) {k m A B D : ℕ}
    (r : Fin (m+1)) (f : Candidates typ k (m+1) A B D) :
    candidateStateMap typ r f 0 = r := by
  change rootStateEquiv r (Sum.inl ()) = r
  simp

/-- Every required block test is present in the full rooted path event. -/
theorem rootTests_block_present {K : Type*} [Fintype K] (typ : K → DiskType)
    (T : ∀ h, Template (typ h)) {k m A B D : ℕ} (r : Fin (m+1))
    (f : Candidates typ k (m+1) A B D) (ω : Set (Sym2 (FullPool m A B D)))
    (h : ∀ e ∈ rootTests typ T r f, e ∈ ω)
    (j : Fin k) (e : Sym2 (Pool (m+1) A B D)) (he : e ∈ blockTests typ T f.1 f.2 j) :
    Sym2.map (rootPoolEquiv r) e ∈ ω := by
  apply h
  unfold rootTests pathTests candidateTests
  exact mem_image.mpr ⟨e,mem_biUnion.mpr ⟨j,mem_univ _,he⟩,rfl⟩

/-- A positive actual path count gives a large fiber of the state-class
map whenever each actual block witness identifies its two endpoint classes.
The implication is quantified per block, not assumed for entire paths. -/
theorem rootCount_positive_large_class {K : Type*} [Fintype K] (typ : K → DiskType)
    (T : ∀ h, Template (typ h)) {k m A B D : ℕ}
    (r : Fin (m+1)) (ω : Set (Sym2 (FullPool m A B D)))
    {X : Type*} (cls : Fin (m+1) → X)
    (hSound : ∀ (f : Candidates typ k (m+1) A B D) (j : Fin k),
      (∀ e ∈ blockTests typ T f.1 f.2 j, Sym2.map (rootPoolEquiv r) e ∈ ω) →
      cls (candidateStateMap typ r f j.castSucc) = cls (candidateStateMap typ r f j.succ))
    (hpos : 0 < rootCount typ T (k:=k) r ω) :
    k+1 ≤ (univ.filter (fun x => cls x = cls r)).card := by
  obtain ⟨f,hf⟩ := positive_pathCount_exists (rootTests typ T (k:=k) r) ω hpos
  have hstep (j : Fin k) : cls (candidateStateMap typ r f j.castSucc) =
      cls (candidateStateMap typ r f j.succ) :=
    hSound f j (fun e he => rootTests_block_present typ T r f ω hf j e he)
  have hall : ∀ j : Fin (k+1), cls (candidateStateMap typ r f j) = cls r := by
    intro j
    induction j using Fin.induction with
    | zero => simp
    | succ j ih => exact (hstep j).symm.trans ih
  have hsubset : univ.image (candidateStateMap typ r f) ⊆ univ.filter (fun x => cls x = cls r) := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _,hall j⟩
  have h := card_le_card hsubset
  rw [card_image_of_injective _ (candidateStateMap typ r f).injective,card_univ,Fintype.card_fin] at h
  exact h

/-- Graph whose edges join distinct labels of the same path class. -/
def sameClassGraph {V X : Type*} (cls : V → X) : SimpleGraph V where
  Adj u v := u ≠ v ∧ cls u = cls v
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem sameClassGraph_reachable {V X : Type*} (cls : V → X) (u v : V) :
    (sameClassGraph cls).Reachable u v ↔ cls u = cls v := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => rfl
    | cons h w ih => exact h.2.trans ih
  · intro h
    by_cases huv : u=v
    · subst v; exact ⟨.nil⟩
    · exact ⟨.cons ⟨huv,h⟩ .nil⟩

theorem active_roots_in_large_blocks {m K : ℕ} {X : Type*}
    (cls : Fin m → X) (R : Finset (Fin m))
    (hR : ∀ r ∈ R, K ≤ (univ.filter (fun x => cls x = cls r)).card) :
    R ⊆ mergeUnion (largeReachableBlocks (sameClassGraph cls) univ K) := by
  intro r hr
  let G := sameClassGraph cls
  have hC : reachableLabels G univ r = univ.filter (fun x => cls x = cls r) := by
    ext x
    simp [G,sameClassGraph_reachable,eq_comm]
  apply mem_biUnion.mpr
  refine ⟨reachableLabels G univ r,?_ ,?_⟩
  · exact mem_filter.mpr ⟨mem_image.mpr ⟨r,mem_univ _,rfl⟩,by rw [hC]; exact hR r hr⟩
  · simp [G]


/-- Exact mass of active roots is covered by the large class blocks. -/
theorem rootCount_active_mass {K : Type*} [Fintype K] (typ : K → DiskType)
    (T : ∀ h, Template (typ h)) {k m A B D : ℕ}
    (ω : Set (Sym2 (FullPool m A B D))) {X : Type*} (cls : Fin (m+1) → X)
    (hSound : ∀ (r : Fin (m+1)) (f : Candidates typ k (m+1) A B D) (j : Fin k),
      (∀ e ∈ blockTests typ T f.1 f.2 j, Sym2.map (rootPoolEquiv r) e ∈ ω) →
      cls (candidateStateMap typ r f j.castSucc) = cls (candidateStateMap typ r f j.succ)) :
    (univ.filter (fun r => 0 < rootCount typ T (k:=k) r ω)).card ≤
      (mergeUnion (largeReachableBlocks (sameClassGraph cls) univ (k+1))).card := by
  apply card_le_card
  apply active_roots_in_large_blocks
  intro r hr
  exact rootCount_positive_large_class typ T r ω cls (hSound r) (mem_filter.mp hr).2

open AbstractSimplicialComplex
open AbstractSimplicialComplex.EdgePathClass

/-- Direct reserve adjacency between two common-neighbor states identifies
the genuine two-edge path classes by the two actual clique triangles. -/
theorem twoEdgeClass_adj_eq {n : ℕ} (G : SimpleGraph (Fin n)) (r z w x : Fin n)
    (hrz : G.Adj r z) (hrw : G.Adj r w) (hzx : G.Adj z x) (hwx : G.Adj w x)
    (hzw : G.Adj z w) :
    twoEdgeClass G r z x hrz hzx = twoEdgeClass G r w x hrw hwx := by
  let e {u v : Fin n} (h : G.Adj u v) := ofEdge ((clique_isEdge_iff G).mpr (.inr h))
  change (e hrz).comp (e hzx) = (e hrw).comp (e hwx)
  have h1 : (e hzw).comp (e hwx) = e hzx :=
    ofEdge_comp_ofEdge _ _ _ (clique_isTriangle_of_adj G hzw hwx hzx)
  have h2 : (e hrz).comp (e hzw) = e hrw :=
    ofEdge_comp_ofEdge _ _ _ (clique_isTriangle_of_adj G hrz hzw hrw)
  rw [← h1,← comp_assoc,h2]

/-- If two-edge state paths agree in an earlier graph, their classes
agree in every graph containing it. -/
theorem twoEdgeClass_mono_eq {n : ℕ} {G G' : SimpleGraph (Fin n)} (h : G ≤ G')
    (r z w x : Fin n) (hrz : G.Adj r z) (hrw : G.Adj r w)
    (hzx : G.Adj z x) (hwx : G.Adj w x)
    (hp : twoEdgeClass G r z x hrz hzx = twoEdgeClass G r w x hrw hwx) :
    twoEdgeClass G' r z x (h hrz) (h hzx) = twoEdgeClass G' r w x (h hrw) (h hwx) := by
  let hK := SimpleGraph.cliqueComplex_mono h
  have H := congrArg (edgePathClassMono hK) hp
  simp only [twoEdgeClass,edgePathClassMono_comp] at H
  exact H

/-- A graph on the common-neighbor state index type is safe to sprinkle:
every path in it stays in the state pool. Earlier equal classes and every
sprinkled edge carry the same actual final class. -/
theorem reachable_same_final_class {V X Y : Type*}
    (cls : V → X) (cls' : V → Y) (H : SimpleGraph V)
    (hmono : ∀ u v, cls u = cls v → cls' u = cls' v)
    (hH : ∀ u v, H.Adj u v → cls' u = cls' v)
    {u v : V} (hw : (sameClassGraph cls ⊔ H).Reachable u v) :
    cls' u = cls' v := by
  obtain ⟨w⟩ := hw
  induction w with
  | nil => rfl
  | cons h w ih =>
    rcases h with h | h
    · exact (hmono _ _ h.2).trans ih
    · exact (hH _ _ h).trans ih

theorem sprinkle_class_failure_tail {m : ℕ} {X : Type*} (cls : Fin m → X)
    (K t : ℕ) (hK : 0<K) (ht : 0<t) (p : unitInterval)
    (hmass : 3*t ≤ (mergeUnion (largeReachableBlocks (sameClassGraph cls) univ K)).card)
    {Y : Type*} (cls' : SimpleGraph (Fin m) → Fin m → Y)
    (hmono : ∀ H u v, cls u = cls v → cls' H u = cls' H v)
    (hH : ∀ H u v, H.Adj u v → cls' H u = cls' H v)
    {a ρ β : ℝ} (ha : 0 ≤ a) (hρ : 0 ≤ ρ)
    (hpN : a ≤ (p:ℝ)*m) (htN : ρ*(m:ℝ) ≤ t)
    (hslack : Real.log 2/(K:ℝ) ≤ a*ρ^2-β) :
    (flagGraphLaw m p).real {H | ∀ r : Fin m, (univ.filter fun x => cls' H x = cls' H r).card < t} ≤
      Real.exp (-β*(m:ℝ)) := by
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (sprinkle_large_components_linear_tail p (sameClassGraph cls) univ K t m hK ht (by simp) hmass ha hρ hpN htN hslack)
  intro H hbad r hr
  have hsub : reachableLabels (sameClassGraph cls ⊔ H)
      (mergeUnion (largeReachableBlocks (sameClassGraph cls) univ K)) r ⊆
      univ.filter (fun x => cls' H x = cls' H r) := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(reachable_same_final_class cls (cls' H) H (hmono H) (hH H)
      (mem_reachableLabels _ _ _ _ |>.mp hx).2).symm⟩
  exact (card_le_card hsub).trans_lt (hbad r)

/-- Genuine classes in the actual ambient graph after sprinkling on a
fixed injectively embedded state pool. -/
theorem sprinkle_actual_twoEdge_class_tail {n m : ℕ}
    (G : SimpleGraph (Fin n)) (G' : SimpleGraph (Fin m) → SimpleGraph (Fin n))
    (hmonoG : ∀ H, G ≤ G' H) (ι : Fin m ↪ Fin n) (r x : Fin n)
    (hr : ∀ u, G.Adj r (ι u)) (hx : ∀ u, G.Adj (ι u) x)
    (hemb : ∀ H u v, H.Adj u v → (G' H).Adj (ι u) (ι v))
    (K t : ℕ) (hK : 0<K) (ht : 0<t) (p : unitInterval)
    (hmass : 3*t ≤ (mergeUnion (largeReachableBlocks (sameClassGraph
      (fun u => twoEdgeClass G r (ι u) x (hr u) (hx u))) univ K)).card)
    {a ρ β : ℝ} (ha : 0 ≤ a) (hρ : 0 ≤ ρ)
    (hpN : a ≤ (p:ℝ)*m) (htN : ρ*(m:ℝ) ≤ t)
    (hslack : Real.log 2/(K:ℝ) ≤ a*ρ^2-β) :
    (flagGraphLaw m p).real {H | ∀ v : Fin m,
      (univ.filter fun u =>
        twoEdgeClass (G' H) r (ι u) x (hmonoG H (hr u)) (hmonoG H (hx u)) =
        twoEdgeClass (G' H) r (ι v) x (hmonoG H (hr v)) (hmonoG H (hx v))).card < t} ≤
      Real.exp (-β*(m:ℝ)) := by
  let cls := fun u : Fin m => twoEdgeClass G r (ι u) x (hr u) (hx u)
  let cls' := fun H : SimpleGraph (Fin m) => fun u : Fin m =>
    twoEdgeClass (G' H) r (ι u) x (hmonoG H (hr u)) (hmonoG H (hx u))
  -- The class type varies with the sprinkled graph, so apply the finite
  -- cut event directly for each H rather than impose one common codomain.
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (sprinkle_large_components_linear_tail p (sameClassGraph cls) univ K t m hK ht (by simp) hmass ha hρ hpN htN hslack)
  intro H hbad v hv
  have hs : reachableLabels (sameClassGraph cls ⊔ H)
      (mergeUnion (largeReachableBlocks (sameClassGraph cls) univ K)) v ⊆
      univ.filter (fun u => cls' H u = cls' H v) := by
    intro u hu
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    exact (reachable_same_final_class cls (cls' H) H
      (fun u v hp => twoEdgeClass_mono_eq (hmonoG H) r (ι u) (ι v) x (hr u) (hr v) (hx u) (hx v) hp)
      (fun u v huv => twoEdgeClass_adj_eq (G' H) r (ι u) (ι v) x _ _ _ _ (hemb H u v huv))
      ((mem_reachableLabels _ _ _ _).mp hu).2).symm
  exact (card_le_card hs).trans_lt (hbad v)

end RandomThresholds
