import RandomThresholds.QuotientAsymptotics
import RandomThresholds.PermutationCover

/-! # Actual triangular graph weights and finite regular transport -/

set_option autoImplicit false
noncomputable section
open Finset MeasureTheory ProbabilityTheory SimpleGraph Filter Topology
open scoped BigOperators Classical
namespace RandomThresholds
open SpectralSection PermutationCover

/-- Indicator weight on actual ordered triangles of a simple graph. -/
def graphTriangleWeight {n : ℕ} (G : SimpleGraph (Fin n)) (u v z : Fin n) : ℝ :=
  if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then 1 else 0

theorem graphTriangleWeight_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ u v z, 0 ≤ graphTriangleWeight G u v z := by
  intro u v z; unfold graphTriangleWeight; split <;> norm_num

theorem graphTriangleWeight_swap {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ u v z, graphTriangleWeight G u v z = graphTriangleWeight G v u z := by
  intro u v z
  simp only [graphTriangleWeight,adj_comm G v u,and_comm]

theorem graphTriangleWeight_tail_swap {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ u v z, graphTriangleWeight G u v z = graphTriangleWeight G u z v := by
  intro u v z
  simp only [graphTriangleWeight,adj_comm G z v,and_comm,and_left_comm]

/-- The actual edge weight counts common neighbors when the edge is present. -/
theorem graph_edgeWeight_eq {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    edgeWeight (graphTriangleWeight G) u v =
      if G.Adj u v then ((commonNeighborLabels G u v).card : ℝ) else 0 := by
  unfold edgeWeight graphTriangleWeight
  by_cases h : G.Adj u v
  · simp only [h,true_and,ite_true]
    unfold commonNeighborLabels
    rw [card_filter,Nat.cast_sum]
    apply sum_congr rfl
    intro z hz
    by_cases h₁ : G.Adj u z <;> by_cases h₂ : G.Adj v z <;> simp [h₁,h₂]
  · simp [h]

/-- Flat labels on graph triangles, with reversal respected on all ordered
pairs. Nonedges may have the identity label. -/
def FlatGroupLabel {n : ℕ} {Γ : Type*} [Group Γ] (G : SimpleGraph (Fin n))
    (a : Fin n → Fin n → Γ) : Prop :=
  (∀ x y, a y x = (a x y)⁻¹) ∧
  (∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z → a x y*a y z = a x z)

/-- Actual regular monodromy graph connectivity. -/
def GroupLabelConnected {n : ℕ} {Γ : Type*} [Group Γ] (G : SimpleGraph (Fin n))
    (a : Fin n → Fin n → Γ) : Prop :=
  ∀ x y : Fin n×Γ, Relation.ReflTransGen
    (fun u v : Fin n×Γ => G.Adj u.1 v.1 ∧ v.2 = u.2*a u.1 v.1) x y

/-- Right multiplication by a label, conjugated to a finite sheet alphabet. -/
def groupTransport {n Q : ℕ} {Γ : Type*} [Group Γ] (G : SimpleGraph (Fin n))
    (a : Fin n → Fin n → Γ) (h : FlatGroupLabel G a) (e : Γ ≃ Fin Q) :
    Transport (I := Fin Q) (graphTriangleWeight G) where
  perm u v := e.symm.trans ((Equiv.mulRight (a u v)).trans e)
  inv u v := by
    ext i
    simp only [Equiv.trans_apply,Equiv.symm_trans,Equiv.symm_symm,Equiv.mulRight_symm]
    rw [h.1 u v]
  cocycle u v z htri i := by
    unfold graphTriangleWeight at htri
    split_ifs at htri with ht
    · simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
      change e ((e.symm i*a u v)*a v z) = e (e.symm i*a u z)
      rw [mul_assoc,h.2 u v z ht.1 ht.2.1 ht.2.2]
    · simp at htri

/-- Lifted edge weights are positive along actual regular-cover edges when
every base edge has positive codegree. -/
theorem groupTransport_positiveConnected {n Q : ℕ} {Γ : Type*} [Group Γ]
    (G : SimpleGraph (Fin n)) (a : Fin n → Fin n → Γ) (h : FlatGroupLabel G a)
    (e : Γ ≃ Fin Q) (hc : GroupLabelConnected G a)
    (hedge : ∀ u v, G.Adj u v → 0 < (commonNeighborLabels G u v).card) :
    PositiveConnected (edgeWeight (liftTriple (graphTriangleWeight G) (groupTransport G a h e))) := by
  intro x y
  let f : Fin n×Γ → Fin n×Fin Q := fun z => (z.1,e z.2)
  have hpath := hc (x.1,e.symm x.2) (y.1,e.symm y.2)
  have hf (u v : Fin n×Γ) (hev : G.Adj u.1 v.1 ∧ v.2 = u.2*a u.1 v.1) :
      0 < edgeWeight (liftTriple (graphTriangleWeight G) (groupTransport G a h e)) (f u) (f v) := by
    rw [liftEdge_eq]
    unfold liftEdge
    have he : (f v).2 = (groupTransport G a h e).perm (f u).1 (f v).1 (f u).2 := by
      dsimp [f,groupTransport]
      simp [hev.2]
    simp only [he,ite_true,graph_edgeWeight_eq G]
    simpa [f,hev.1] using (show (0:ℝ)<(commonNeighborLabels G u.1 v.1).card by exact_mod_cast hedge _ _ hev.1)
  have hmap := hpath.lift (p := fun u v => 0 < edgeWeight (liftTriple (graphTriangleWeight G) (groupTransport G a h e)) u v) f (fun _ _ h => hf _ _ h)
  simpa [f,Function.onFun] using hmap

/-- Gauge change of a regular graph cocycle preserves reversal as well
as triangular flatness. -/
theorem flatGauge {n : ℕ} {Γ : Type*} [Group Γ] (G : SimpleGraph (Fin n))
    (a : Fin n → Fin n → Γ) (h : FlatGroupLabel G a) (g : Fin n → Γ) :
    FlatGroupLabel G (gaugeCross a g g) := by
  refine ⟨?_,gauge_preserves_flat G a g h.2⟩
  intro x y
  unfold gaugeCross
  rw [h.1]
  group

/-- The gauge change relabels sheets, so preserves actual regular
monodromy connectivity. -/
theorem gaugeLabelConnected {n : ℕ} {Γ : Type*} [Group Γ] (G : SimpleGraph (Fin n))
    (a : Fin n → Fin n → Γ) (hc : GroupLabelConnected G a) (g : Fin n → Γ) :
    GroupLabelConnected G (gaugeCross a g g) := by
  intro x y
  let f : Fin n×Γ → Fin n×Γ := fun z => (z.1,z.2*g z.1)
  have hs (z w : Fin n×Γ) (h : G.Adj z.1 w.1 ∧ w.2 = z.2*a z.1 w.1) :
      G.Adj (f z).1 (f w).1 ∧ (f w).2 = (f z).2*gaugeCross a g g (f z).1 (f w).1 := by
    refine ⟨h.1,?_⟩
    dsimp [f,gaugeCross]
    rw [h.2]
    group
  have h := (hc (x.1,x.2*(g x.1)⁻¹) (y.1,y.2*(g y.1)⁻¹)).lift (p := fun u v : Fin n×Γ => G.Adj u.1 v.1 ∧ v.2 = u.2*gaugeCross a g g u.1 v.1) f (fun _ _ h => hs _ _ h)
  simpa [f,Function.onFun] using h

/-- Actual graph edge weights are nonnegative and vanish on nonedges. -/
theorem graph_edgeWeight_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    0 ≤ edgeWeight (graphTriangleWeight G) u v := by
  rw [graph_edgeWeight_eq]; split <;> positivity

/-- Lower bound on each vertex weight from actual degree and codegree
lower bounds. -/
theorem graph_vertexWeight_lower {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n)
    (d k : ℕ) (hd : d ≤ (neighborLabels G u).card)
    (hk : ∀ v, G.Adj u v → k ≤ (commonNeighborLabels G u v).card) :
    (d:ℝ)*k ≤ vertexWeight (edgeWeight (graphTriangleWeight G)) u := by
  unfold vertexWeight
  simp_rw [graph_edgeWeight_eq]
  calc
    _ ≤ ((neighborLabels G u).card:ℝ)*k := mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (Nat.cast_nonneg _)
    _ = ∑ v : Fin n, if G.Adj u v then (k:ℝ) else 0 := by
      rw [← sum_filter]
      simp [neighborLabels]
    _ ≤ _ := sum_le_sum (fun v _ => by
      by_cases h : G.Adj u v
      · simp only [h,ite_true]; exact_mod_cast hk v h
      · simp [h])

theorem graph_mass_lower {n : ℕ} (G : SimpleGraph (Fin n)) (d k : ℕ)
    (hd : ∀ u, d ≤ (neighborLabels G u).card)
    (hk : ∀ u v, G.Adj u v → k ≤ (commonNeighborLabels G u v).card) :
    (n:ℝ)*d*k ≤ mass (edgeWeight (graphTriangleWeight G)) := by
  unfold mass
  calc
    _ = ∑ _u : Fin n, (d:ℝ)*k := by simp [mul_assoc]
    _ ≤ _ := sum_le_sum (fun u _ => graph_vertexWeight_lower G u d k (hd u) (hk u))

/-- A constant-sheet section of the right-regular cocycle cover is
consistent precisely on identity-labeled edges. -/
theorem groupTransport_constant_section_edge {n Q : ℕ} {Γ : Type*} [Group Γ]
    (G : SimpleGraph (Fin n)) (a : Fin n → Fin n → Γ) (h : FlatGroupLabel G a)
    (e : Γ ≃ Fin Q) (u v : Fin n) :
    liftEdge (graphTriangleWeight G) (groupTransport G a h e) (u,e 1) (v,e 1) =
      if a u v = 1 then edgeWeight (graphTriangleWeight G) u v else 0 := by
  unfold liftEdge
  have he : (v,e 1).2 = (groupTransport G a h e).perm (u,e 1).1 (v,e 1).1 (u,e 1).2 ↔ a u v = 1 := by
    change e 1 = e (e.symm (e 1)*a u v) ↔ _
    simp [eq_comm]
  change e 1 = (groupTransport G a h e).perm u v (e 1) ↔ a u v = 1 at he
  simp only [he]

/-- All nonidentity-labeled directed graph edges carry at most U units of
weight each. Thus a small actual error count gives a large consistent
weighted section. -/
theorem section_weight_of_few_bad {n Q : ℕ} {Γ : Type*} [Group Γ]
    (G : SimpleGraph (Fin n)) (a : Fin n → Fin n → Γ) (h : FlatGroupLabel G a)
    (e : Γ ≃ Fin Q) (U : ℕ) (hU : ∀ u v, G.Adj u v → (commonNeighborLabels G u v).card ≤ U) :
    mass (edgeWeight (graphTriangleWeight G)) -
      (∑ u, ∑ v, liftEdge (graphTriangleWeight G) (groupTransport G a h e) (u,e 1) (v,e 1)) ≤
      (U:ℝ)*(badColumnEdges G univ a).card := by
  unfold mass vertexWeight
  simp_rw [groupTransport_constant_section_edge G a h e]
  rw [← sum_sub_distrib]
  calc
    _ = ∑ u : Fin n, ∑ v : Fin n,
        if a u v ≠ 1 then edgeWeight (graphTriangleWeight G) u v else 0 := by
      apply sum_congr rfl
      intro u hu
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro v hv
      by_cases h : a u v = 1 <;> simp [h]
    _ ≤ ∑ u : Fin n, ∑ v : Fin n, if G.Adj u v ∧ a u v ≠ 1 then (U:ℝ) else 0 := by
      apply sum_le_sum
      intro u hu
      apply sum_le_sum
      intro v hv
      rw [graph_edgeWeight_eq]
      by_cases h : G.Adj u v <;> by_cases ha : a u v = 1 <;> simp [h,ha]
      exact_mod_cast hU u v h
    _ = _ := by
      unfold badColumnEdges
      rw [card_filter,Nat.cast_sum,product_eq_sprod,sum_product,mul_sum]
      apply sum_congr rfl
      intro u hu
      rw [mul_sum]
      apply sum_congr rfl
      intro v hv
      by_cases h : G.Adj u v <;> by_cases ha : a u v = 1 <;> simp [h,ha]

/-- Actual link Rayleigh property, using the triangle indicator link weights
and weighted zero mean, with no assumption about a topological cover. -/
def GraphLinkRayleigh {n : ℕ} (G : SimpleGraph (Fin n)) (lam : ℝ) : Prop :=
  ∀ u f, weightedMeanNum (graphTriangleWeight G u) f = 0 →
    energy (graphTriangleWeight G u) f ≤ lam*weightedNormSq (graphTriangleWeight G u) f

/-- A connected finite regular cocycle cover with at least two sheets cannot
have a gauge with very few nonidentity edges, if the actual links satisfy
the displayed Rayleigh bound. -/
theorem small_group_spectral_contradiction {n Q : ℕ} {Γ : Type*} [Group Γ]
    (G : SimpleGraph (Fin n)) (a : Fin n → Fin n → Γ) (h : FlatGroupLabel G a)
    (e : Γ ≃ Fin Q) (hc : GroupLabelConnected G a) (hQ : 2 ≤ Q)
    (d k U E : ℕ) (hd : ∀ u, d ≤ (neighborLabels G u).card)
    (hk : ∀ u v, G.Adj u v → k ≤ (commonNeighborLabels G u v).card)
    (hU : ∀ u v, G.Adj u v → (commonNeighborLabels G u v).card ≤ U)
    (hpos : 0 < d*k) (hbad : (badColumnEdges G univ a).card ≤ E)
    (hb : 4*(U:ℝ)*E < (n:ℝ)*d*k)
    (hRay : GraphLinkRayleigh G (1/10)) : False := by
  let t := graphTriangleWeight G
  let A := groupTransport G a h e
  let S := ∑ u : Fin n, ∑ v : Fin n, liftEdge t A (u,e 1) (v,e 1)
  let M := mass (edgeWeight t)
  have hM : (n:ℝ)*d*k ≤ M := graph_mass_lower G d k hd hk
  have hdk : 0 < (d:ℝ)*k := by exact_mod_cast hpos
  have hUpos : ∀ u, 0 < vertexWeight (edgeWeight t) u := by
    intro u
    exact hdk.trans_le (graph_vertexWeight_lower G u d k (hd u) (hk u))
  have hEdge : ∀ u v, G.Adj u v → 0 < (commonNeighborLabels G u v).card := by
    intro u v huv
    have hkp : 0 < k := by
      by_contra h
      have hzero := Nat.eq_zero_of_not_pos h
      rw [hzero,Nat.mul_zero] at hpos
      exact (Nat.lt_irrefl _ hpos)
    exact hkp.trans_le (hk _ _ huv)
  have hConn := groupTransport_positiveConnected G a h e hc hEdge
  have hbound := finite_transport_section t A (fun _ => e 1) (1/10) (by omega : 0<Q)
    hUpos (graphTriangleWeight_nonneg G) (graphTriangleWeight_swap G) (graphTriangleWeight_tail_swap G)
    hConn (by norm_num) (by norm_num) hRay
  have hbadweight := section_weight_of_few_bad G a h e U hU
  change S ≤ _*M at hbound
  change M-S ≤ _ at hbadweight
  have hEreal : ((badColumnEdges G univ a).card:ℝ) ≤ E := by exact_mod_cast hbad
  have hbad' := hbadweight.trans (mul_le_mul_of_nonneg_left hEreal (Nat.cast_nonneg U))
  have hQ' : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  have hqinv : 1/(Q:ℝ) ≤ 1/2 := by
    apply (div_le_iff₀ (by linarith : (0:ℝ)<Q)).mpr
    linarith
  have hcoef : (1/10:ℝ)/(1-1/10)+(1-(1/10:ℝ)/(1-1/10))/(Q:ℝ) ≤ 5/9 := by
    norm_num
    have hh := mul_le_mul_of_nonneg_left hqinv (by norm_num : (0:ℝ) ≤ 8/9)
    linarith [show (8:ℝ)/9/(Q:ℝ) = (8/9)*(1/Q) by ring]
  have hMpos : 0 ≤ M := (by positivity : (0:ℝ) ≤ (n:ℝ)*d*k).trans hM
  have hbnd := hbound.trans (mul_le_mul_of_nonneg_right hcoef hMpos)
  linarith

/-- Uniform common-neighbor lower tail on the complement of each fixed
root set, under the actual graph law. -/
theorem uniform_complement_neighbors_lower_tail {n : ℕ} (p : unitInterval) (d : ℕ) :
    (flagGraphLaw n p).real {G | ∃ U ∈ powersetCard d (univ : Finset (Fin n)),
      ((rootNeighborsIn (univ \ U) U G).card : ℝ) ≤ (p:ℝ)^d*(n-d:ℕ)/4} ≤
      (n.choose d : ℝ)*Real.exp (-(p:ℝ)^d*(n-d:ℕ)/4) := by
  let F := powersetCard d (univ : Finset (Fin n))
  let E (U : Finset (Fin n)) : Set (SimpleGraph (Fin n)) :=
    {G | ((rootNeighborsIn (univ \ U) U G).card : ℝ) ≤ (p:ℝ)^d*(n-d:ℕ)/4}
  have he : {G : SimpleGraph (Fin n) | ∃ U ∈ F, G ∈ E U} = ⋃ U ∈ F, E U := by ext G; simp
  change (flagGraphLaw n p).real {G | ∃ U ∈ F, G ∈ E U} ≤ _
  rw [he]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ U ∈ F, Real.exp (-(p:ℝ)^d*(n-d:ℕ)/4) := by
      apply sum_le_sum
      intro U hu
      have hD : Disjoint (univ \ U) U := Finset.disjoint_left.mpr (fun e he h => (mem_sdiff.mp he).2 h)
      have h := rootNeighborsIn_lower_tail p (univ \ U) U hD
      rwa [card_sdiff_of_subset (subset_univ U),card_univ,Fintype.card_fin,(mem_powersetCard.mp hu).2] at h
    _ = _ := by simp [F,card_powersetCard]

theorem singleton_complement_neighbors {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) :
    rootNeighborsIn (univ \ {u}) {u} G = neighborLabels G u := by
  ext x
  simp only [rootNeighborsIn,Finset.mem_filter,Finset.mem_sdiff,notMem_singleton,
    mem_univ,true_and,mem_neighborLabels]
  constructor
  · intro h; exact h.2 _ (mem_singleton_self _)
  · intro h; exact ⟨h.ne.symm,fun z hz => (mem_singleton.mp hz).symm ▸ h⟩

theorem pair_complement_neighbors {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    rootNeighborsIn (univ \ {u,v}) {u,v} G = commonNeighborLabels G u v := by
  ext x
  simp only [rootNeighborsIn,Finset.mem_filter,Finset.mem_sdiff,mem_insert,mem_singleton,
    mem_univ,true_and,mem_commonNeighborLabels]
  constructor
  · intro h
    exact ⟨h.2 _ (Or.inl rfl),h.2 _ (Or.inr rfl)⟩
  · intro h
    refine ⟨fun hh => hh.elim (fun he => h.1.ne he.symm) (fun he => h.2.ne he.symm),?_⟩
    intro z hz
    rcases hz with h | h
    · exact h.symm ▸ ‹G.Adj u x ∧ G.Adj v x›.1
    · exact h.symm ▸ ‹G.Adj u x ∧ G.Adj v x›.2

/-- Actual degree and off-diagonal codegree are uniformly positive and
sufficiently large. -/
def graphLowerGood {n : ℕ} (G : SimpleGraph (Fin n)) (d k : ℕ) : Prop :=
  (∀ u, d ≤ (neighborLabels G u).card) ∧
    ∀ u v, u ≠ v → k ≤ (commonNeighborLabels G u v).card

theorem graphLowerGood_failure_bound {n : ℕ} (p : unitInterval) (d k : ℕ)
    (hd : (d:ℝ) ≤ (p:ℝ)*(n-1:ℕ)/4) (hk : (k:ℝ) ≤ (p:ℝ)^2*(n-2:ℕ)/4) :
    (flagGraphLaw n p).real {G | ¬ graphLowerGood G d k} ≤
      (n.choose 1:ℝ)*Real.exp (-(p:ℝ)*(n-1:ℕ)/4) +
        (n.choose 2:ℝ)*Real.exp (-(p:ℝ)^2*(n-2:ℕ)/4) := by
  let E (d : ℕ) := {G : SimpleGraph (Fin n) | ∃ U ∈ powersetCard d (univ : Finset (Fin n)),
      ((rootNeighborsIn (univ \ U) U G).card : ℝ) ≤ (p:ℝ)^d*(n-d:ℕ)/4}
  have hsub : {G : SimpleGraph (Fin n) | ¬ graphLowerGood G d k} ⊆ E 1 ∪ E 2 := by
    intro G hG
    simp only [graphLowerGood,Set.mem_ofPred_eq,not_and_or,not_forall,not_le] at hG
    rcases hG with ⟨u,hu⟩ | ⟨u,v,huv,hu⟩
    · apply Set.mem_union_left
      refine ⟨{u},mem_powersetCard.mpr ⟨subset_univ _,by simp⟩,?_⟩
      rw [singleton_complement_neighbors,pow_one]
      exact (show ((neighborLabels G u).card:ℝ) ≤ d by exact_mod_cast hu.le).trans hd
    · apply Set.mem_union_right
      refine ⟨{u,v},mem_powersetCard.mpr ⟨subset_univ _,card_pair huv⟩,?_⟩
      rw [pair_complement_neighbors]
      exact (show ((commonNeighborLabels G u v).card:ℝ) ≤ k by exact_mod_cast hu.le).trans hk
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
  · simpa [E] using uniform_complement_neighbors_lower_tail p 1
  · exact uniform_complement_neighbors_lower_tail p 2

def graphMinDegree := floorPower (2/3-slack)
def graphMinCodegree := floorPower (1/3-slack)

/-- Removing any fixed number of vertices retains linear growth. -/
theorem natSub_growth (r : ℕ) : PowExact (fun n : ℕ => ((n-r:ℕ):ℝ)) 1 := by
  refine ⟨⟨1,zero_le_one,Eventually.of_forall fun n => ⟨Nat.cast_nonneg _,by
    rw [one_mul,Real.rpow_one]; change ((n-r:ℕ):ℝ) ≤ n; exact_mod_cast Nat.sub_le n r⟩⟩,⟨1/2,by norm_num,?_⟩⟩
  filter_upwards [eventually_ge_atTop (2*r)] with n hn
  rw [Real.rpow_one,Nat.cast_sub (by omega : r≤n)]
  have hh : (2:ℝ)*r ≤ n := by exact_mod_cast hn
  linarith

/-- At the flag density the actual minimum degree and every off-diagonal
codegree have the stated growing polynomial lower bounds with probability
tending to one. -/
theorem graphLowerGood_whp {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    Tendsto (fun n => (flagGraphLaw n (scaledParam 3 c n)).real
      {G | ¬ graphLowerGood G (graphMinDegree n) (graphMinCodegree n)}) atTop (𝓝 0) := by
  have hp := powExact_scaledParam (by decide : 0<3) hc hc1
  have hd := floorPower_growth (by norm_num [slack] : 0<2/3-slack)
  have hk := floorPower_growth (by norm_num [slack] : 0<1/3-slack)
  have hrhs1 := powLower_constMul (powLower_mul hp.2 (natSub_growth 1).2) (c := 1/4) (by norm_num)
  have hrhs2 := powLower_constMul (powLower_mul (powLower_natPower hp.2 2) (natSub_growth 2).2) (c := 1/4) (by norm_num)
  have h1 := powUpper_eventually_le hd.1 hrhs1 (by norm_num [slack])
  have h2 := powUpper_eventually_le hk.1 hrhs2 (by norm_num [slack])
  have hlim1 := powUpper_exp_neg_tends_zero (finite_subset_count_growth (fun n => (univ : Finset (Fin n))) 1)
    hrhs1 (by norm_num)
  have hlim2 := powUpper_exp_neg_tends_zero (finite_subset_count_growth (fun n => (univ : Finset (Fin n))) 2)
    hrhs2 (by norm_num)
  have hlim : Tendsto (fun n : ℕ => (n.choose 1:ℝ)*Real.exp (-(scaledParam 3 c n:ℝ)*(n-1:ℕ)/4) +
      (n.choose 2:ℝ)*Real.exp (-(scaledParam 3 c n:ℝ)^2*(n-2:ℕ)/4)) atTop (𝓝 0) := by
    have hh := hlim1.add hlim2
    convert hh using 1
    · ext n
      simp only [card_univ,Fintype.card_fin]; congr 3 <;> ring
    · ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [h1,h2] with n h1 h2
  change (graphMinDegree n:ℝ) ≤ _ at h1
  change (graphMinCodegree n:ℝ) ≤ _ at h2
  exact graphLowerGood_failure_bound (scaledParam 3 c n) (graphMinDegree n) (graphMinCodegree n)
    (by linarith [h1]) (by linarith [h2])

/-- The concrete graph of sufficiently large minimum codegree is connected. -/
theorem graphLowerGood_connected {n d k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (G : SimpleGraph (Fin n)) (h : graphLowerGood G d k) : G.Connected := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  constructor
  intro u v
  by_cases he : u = v
  · rw [← he]
  · obtain ⟨x,hx⟩ := card_pos.mp (hk.trans_le (h.2 _ _ he))
    obtain ⟨ha,hb⟩ := (mem_commonNeighborLabels G _ _ _).mp hx
    exact ha.reachable.trans hb.symm.reachable

/-- Common high-probability combinatorial event for the actual finite
quotient exclusion. The link spectral hypothesis is deliberately separate. -/
def smallQuotientGraphGood (c : ℝ) (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  rectGlobalGood c n G ∧ graphLowerGood G (graphMinDegree n) (graphMinCodegree n) ∧
    degreeCodegreeGood (scaledParam 3 c n) G

theorem smallQuotientGraphGood_whp {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    Tendsto (fun n => (flagGraphLaw n (scaledParam 3 c n)).real
      {G | ¬ smallQuotientGraphGood c n G}) atTop (𝓝 0) := by
  have hA := rectGlobalGood_whp hc hc1
  have hB := graphLowerGood_whp hc hc1
  have hC := TopComb.RandomGraph.whp_iff_tendsto_zero.mp (degreeCodegreeGood_whp hc hc1)
  have h := negligible_union (fun n => flagGraphLaw n (scaledParam 3 c n))
    (fun n => {G | ¬ rectGlobalGood c n G})
    (fun n => {G | ¬ graphLowerGood G (graphMinDegree n) (graphMinCodegree n)} ∪
      {G | ¬ degreeCodegreeGood (scaledParam 3 c n) G}) hA
    (negligible_union (fun n => flagGraphLaw n (scaledParam 3 c n))
      (fun n => {G | ¬ graphLowerGood G (graphMinDegree n) (graphMinCodegree n)})
      (fun n => {G | ¬ degreeCodegreeGood (scaledParam 3 c n) G}) hB hC)
  simpa only [smallQuotientGraphGood,not_and_or,Set.ofPred_or] using h

/-- Numerical positive minimum weights and domination of the repaired
bad-edge weight by total actual triangle weight. -/
theorem spectral_repair_conditions_eventually :
    ∀ᶠ n : ℕ in atTop,
      0 < graphMinDegree n*graphMinCodegree n ∧
      4*(rectUf n:ℝ)*rectE n < (n:ℝ)*graphMinDegree n*graphMinCodegree n := by
  have hd := floorPower_growth (by norm_num [slack] : 0<2/3-slack)
  have hk := floorPower_growth (by norm_num [slack] : 0<1/3-slack)
  have hU := ceilPower_growth (by norm_num [slack] : 0<1/3+slack)
  have hE := ceilPower_growth (by norm_num : (0:ℝ)<33/20)
  have hN : PowExact (fun n : ℕ => (n:ℝ)) 1 := by simpa using powExact_rpow 1
  have hprod := powLower_mul hd.2 hk.2
  have hpos := powUpper_eventually_le (powExact_const (c := 1) zero_lt_one).1 hprod (by norm_num [slack])
  have hlhs := powUpper_constMul (powUpper_mul hU.1 hE.1) (c := 8) (by norm_num)
  have hrhs := powLower_mul (powLower_mul hN.2 hd.2) hk.2
  have hdom := powUpper_eventually_le hlhs hrhs (by norm_num [slack])
  filter_upwards [hpos,hdom,eventually_ge_atTop (1:ℕ)] with n hp hdom hn
  change (1:ℝ) ≤ (graphMinDegree n:ℝ)*graphMinCodegree n at hp
  change 8*((rectUf n:ℝ)*rectE n) ≤ (n:ℝ)*graphMinDegree n*graphMinCodegree n at hdom
  have hpos : 0 < graphMinDegree n*graphMinCodegree n := by
    exact_mod_cast (show (0:ℝ) < (graphMinDegree n:ℝ)*graphMinCodegree n by linarith)
  have hright : 0 < (n:ℝ)*graphMinDegree n*graphMinCodegree n := by
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    have hd' : 0 < graphMinDegree n := by by_contra h; have h0 := Nat.eq_zero_of_not_pos h; rw [h0,zero_mul] at hpos; exact Nat.lt_irrefl _ hpos
    have hk' : 0 < graphMinCodegree n := by by_contra h; have h0 := Nat.eq_zero_of_not_pos h; rw [h0,mul_zero] at hpos; exact Nat.lt_irrefl _ hpos
    exact mul_pos (mul_pos hn' (by exact_mod_cast hd')) (by exact_mod_cast hk')
  exact ⟨hpos,by linarith⟩

/-- On one actual high-probability combinatorial graph event, no connected
flat finite group labeling with 2≤Q≤q_n can exist under the graph link
Rayleigh bound. The statement is uniform over finite group realizations,
not merely for a fixed group chosen before sampling. -/
theorem no_small_flat_group_eventually {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), smallQuotientGraphGood c n G →
      GraphLinkRayleigh G (1/10) →
      ∀ (Q : ℕ), 2 ≤ Q → Q ≤ quotientAlphabet n →
        ∀ {Γ : Type*} [Group Γ], (Γ ≃ Fin Q) →
          ∀ a : Fin n → Fin n → Γ, FlatGroupLabel G a → ¬ GroupLabelConnected G a := by
  have hR := powUpper_eventually_le (powExact_const (c := 1) zero_lt_one).1 rectR_growth.2 (by norm_num)
  filter_upwards [rect_eventual_conditions hc hc1,hR,spectral_repair_conditions_eventually] with n h hR hspec G hG hRay Q hQ hq Γ _ e a hflat hconn
  rcases h with ⟨hLr,hLb,hUf,hDf,hM,hm,hLc,hprod,hJ,hE⟩
  let enc : Γ ↪ Fin (quotientAlphabet n) := e.toEmbedding.trans (Fin.castLEEmb hq)
  let dec : Fin (quotientAlphabet n) → Γ := fun x =>
    if h : ∃ g, enc g = x then Classical.choose h else 1
  have hdec (g : Γ) : dec (enc g) = g := by
    have he : ∃ g', enc g' = enc g := ⟨g,rfl⟩
    simp only [dec,he,dite_eq_left]
    exact enc.injective (Classical.choose_spec he)
  have hR' : (rectParts n).R.Nonempty := card_pos.mp (by exact_mod_cast (show (0:ℝ) < (rectParts n).R.card by linarith))
  obtain ⟨g,hg⟩ := finite_rectangle_global_repair G (rectParts n).R (rectParts n).B (rectParts n).disjoint
    (rectParts n).cover hR' a enc dec hdec (quotientAlphabetZero n)
    (rectLr n) (rectLc n) (rectLb n) (rectUr n) (rectKc n) (rectD n) (rectUf n) (rectDf n)
    (rectM n) (rectK n) (rectJ n) (rectE n) hG.1.1 hG.1.2 hflat.2 hprod hJ hE
  exact small_group_spectral_contradiction G (gaugeCross a g g) (flatGauge G a hflat g)
    e (gaugeLabelConnected G a hconn g) hQ
    (graphMinDegree n) (graphMinCodegree n) (rectUf n) (rectE n) hG.2.1.1
    (fun u v h => hG.2.1.2 u v h.ne) (fun u v h => (hG.2.2.2 u v h.ne).le.trans hUf)
    hspec.1 hg hspec.2 hRay

end RandomThresholds
