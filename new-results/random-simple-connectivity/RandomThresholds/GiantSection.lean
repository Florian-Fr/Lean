import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
import RandomThresholds.ActualSmallQuotient
import RandomThresholds.SectionIncidence
import RandomThresholds.CoverL2

set_option autoImplicit false
noncomputable section
open Finset MeasureTheory ProbabilityTheory SimpleGraph Filter Topology
open scoped BigOperators Classical
namespace RandomThresholds
open SpectralSection PermutationCover

theorem graph_vertexWeight_upper {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n)
    (d k : ℕ) (hd : (neighborLabels G u).card ≤ d)
    (hk : ∀ v, G.Adj u v → (commonNeighborLabels G u v).card ≤ k) :
    vertexWeight (edgeWeight (graphTriangleWeight G)) u ≤ (d:ℝ)*k := by
  unfold vertexWeight
  simp_rw [graph_edgeWeight_eq]
  calc
    _ ≤ ∑ v : Fin n, if G.Adj u v then (k:ℝ) else 0 := sum_le_sum (fun v _ => by
      by_cases h : G.Adj u v
      · simp only [h,ite_true]; exact_mod_cast hk v h
      · simp [h])
    _ = ((neighborLabels G u).card:ℝ)*k := by
      rw [← sum_filter]
      simp [neighborLabels]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (Nat.cast_nonneg _)

theorem graph_mass_upper {n : ℕ} (G : SimpleGraph (Fin n)) (d k : ℕ)
    (hd : ∀ u, (neighborLabels G u).card ≤ d)
    (hk : ∀ u v, G.Adj u v → (commonNeighborLabels G u v).card ≤ k) :
    mass (edgeWeight (graphTriangleWeight G)) ≤ (n:ℝ)*d*k := by
  unfold mass
  calc
    _ ≤ ∑ _u : Fin n, (d:ℝ)*k := sum_le_sum (fun u _ => graph_vertexWeight_upper G u d k (hd u) (hk u))
    _ = _ := by simp [mul_assoc]

/-- Every consistent directed edge contributes at least the minimum codegree. -/
theorem consistentPairs_weight_lower {n : ℕ} {I : Type*}
    (G : SimpleGraph (Fin n)) (B : Finset (Fin n))
    (A : Transport (I := I) (graphTriangleWeight G)) (s : Fin n → I) (k : ℕ)
    (hk : ∀ u v, G.Adj u v → k ≤ (commonNeighborLabels G u v).card) :
    ((consistentPairs G B A.perm s).card:ℝ)*k ≤
      ∑ u : Fin n, ∑ v : Fin n, liftEdge (graphTriangleWeight G) A (u,s u) (v,s v) := by
  let C := consistentPairs G B A.perm s
  let w := fun xy : Fin n × Fin n => liftEdge (graphTriangleWeight G) A (xy.1,s xy.1) (xy.2,s xy.2)
  have hnonneg (xy : Fin n × Fin n) : 0 ≤ w xy := by
    dsimp [w,liftEdge]; split <;> simp [graph_edgeWeight_nonneg]
  have hlow (xy : Fin n × Fin n) (hxy : xy ∈ C) : (k:ℝ) ≤ w xy := by
    have hh := (mem_filter.mp hxy).2
    dsimp [w,liftEdge]
    simp only [hh.2.symm,ite_true,graph_edgeWeight_eq,hh.1]
    exact_mod_cast hk _ _ hh.1
  calc
    _ = ∑ _xy ∈ C, (k:ℝ) := by simp [C]
    _ ≤ ∑ xy ∈ C, w xy := sum_le_sum hlow
    _ ≤ ∑ xy : Fin n × Fin n, w xy :=
      sum_le_sum_of_subset_of_nonneg (subset_univ C) (fun xy _ _ => hnonneg xy)
    _ = _ := by rw [Fintype.sum_prod_type]

/-- Transported section supplied by an actual family of two-edge paths and
the number of independently sampled reserve edges. -/
theorem reserve_section_weight_lower {n : ℕ} {I : Type*}
    (G0 G1 G : SimpleGraph (Fin n)) (h0 : G0 ≤ G) (h1 : G1 ≤ G)
    (r : Fin n) (B : Finset (Fin n)) (S : Fin n → Finset (Fin n))
    (A : Transport (I := I) (graphTriangleWeight G)) (i : I) (s : Fin n → I)
    (k : ℕ) (hk : ∀ u v, G.Adj u v → k ≤ (commonNeighborLabels G u v).card)
    (hpaths : ∀ x ∈ B, ∀ z ∈ S x,
       G0.Adj r z ∧ G0.Adj z x ∧ s x = A.perm z x (A.perm r z i)) :
    (presentTestCount (eligibleEdges B S) G1:ℝ)*k ≤
      ∑ u : Fin n, ∑ v : Fin n, liftEdge (graphTriangleWeight G) A (u,s u) (v,s v) := by
  have hflat : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj a c →
       ∀ j, A.perm b c (A.perm a b j) = A.perm a c j := by
    intro a b c ha hb hc
    exact A.cocycle a b c (by simp [graphTriangleWeight,ha,hb,hc])
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast presentEligible_le_consistent G0 G1 G h0 h1 r B S A.perm i s hflat hpaths)
    (Nat.cast_nonneg k)).trans (consistentPairs_weight_lower G B A s k hk)


/-- Regular transport for an arbitrary group, including infinite groups. -/
def regularTransport {n : ℕ} {Γ : Type*} [Group Γ] (G : SimpleGraph (Fin n))
    (a : Fin n → Fin n → Γ) (ha : FlatGroupLabel G a) :
    Transport (I := Γ) (graphTriangleWeight G) where
  perm u v := Equiv.mulRight (a u v)
  inv u v := by rw [ha.1 u v, Equiv.mulRight_symm]
  cocycle u v z htri i := by
    unfold graphTriangleWeight at htri
    split_ifs at htri with ht
    · change (i*a u v)*a v z = i*a u z
      rw [mul_assoc,ha.2 u v z ht.1 ht.2.1 ht.2.2]
    · simp at htri

theorem regularTransport_connected {n : ℕ} {Γ : Type*} [Group Γ]
    (G : SimpleGraph (Fin n)) (a : Fin n → Fin n → Γ) (ha : FlatGroupLabel G a)
    (hc : GroupLabelConnected G a)
    (hk : ∀ u v, G.Adj u v → 0 < (commonNeighborLabels G u v).card) :
    CoverL2.CoverConnected (graphTriangleWeight G) (regularTransport G a ha) := by
  intro x y
  have H := (hc x y).lift
    (p := fun u v : Fin n × Γ => 0 < edgeWeight (graphTriangleWeight G) u.1 v.1 ∧
      v.2 = (regularTransport G a ha).perm u.1 v.1 u.2) id (fun u v huv => by
      refine ⟨?_,huv.2⟩
      change 0 < edgeWeight (graphTriangleWeight G) u.1 v.1
      rw [graph_edgeWeight_eq]
      simp only [huv.1,ite_true]
      exact_mod_cast hk _ _ huv.1)
  exact H

theorem regularTransport_finite_section_eq {n Q : ℕ} {Γ : Type*} [Group Γ]
    (G : SimpleGraph (Fin n)) (a : Fin n → Fin n → Γ) (ha : FlatGroupLabel G a)
    (e : Γ ≃ Fin Q) (s : Fin n → Γ) (u v : Fin n) :
    liftEdge (graphTriangleWeight G) (regularTransport G a ha) (u,s u) (v,s v) =
      liftEdge (graphTriangleWeight G) (groupTransport G a ha e) (u,e (s u)) (v,e (s v)) := by
  unfold liftEdge
  have h : s v = (regularTransport G a ha).perm u v (s u) ↔
      e (s v) = (groupTransport G a ha e).perm u v (e (s u)) := by
    change s v = s u*a u v ↔ e (s v) = e (e.symm (e (s u))*a u v)
    simp
  simp only [h]

/-- Uniform bound on regular sections with finitely many or infinitely
many sheets, excluding finite groups below a specified cutoff. -/
theorem regular_section_large_group_bound {n J : ℕ} {Γ : Type*} [Group Γ]
    (G : SimpleGraph (Fin n)) (a : Fin n → Fin n → Γ) (ha : FlatGroupLabel G a)
    (hc : GroupLabelConnected G a) (s : Fin n → Γ) (lam : ℝ)
    (hlam : 0 ≤ lam) (hlam' : lam < (1/2:ℝ))
    (hRay : GraphLinkRayleigh G lam)
    (hn : 0 < J)
    (hsize : ∀ (Q : ℕ), (Γ ≃ Fin Q) → J ≤ Q)
    (hp : ∀ u, 0 < vertexWeight (edgeWeight (graphTriangleWeight G)) u)
    (hk : ∀ u v, G.Adj u v → 0 < (commonNeighborLabels G u v).card) :
    (∑ u : Fin n, ∑ v : Fin n, liftEdge (graphTriangleWeight G)
      (regularTransport G a ha) (u,s u) (v,s v)) ≤
      (2*lam+1/(J:ℝ))*mass (edgeWeight (graphTriangleWeight G)) := by
  let t := graphTriangleWeight G
  have hM : 0 ≤ mass (edgeWeight t) := sum_nonneg (fun u _ => (sum_nonneg fun v _ => graph_edgeWeight_nonneg G u v))
  have hcoef : lam/(1-lam) ≤ 2*lam := by
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith [mul_nonneg hlam (show 0 ≤ 1-2*lam by linarith)]
  have hJ : (0:ℝ)<J := by exact_mod_cast hn
  cases finite_or_infinite Γ with
  | inl hfin =>
    let := hfin
    let := Fintype.ofFinite Γ
    let Q := Fintype.card Γ
    let e : Γ ≃ Fin Q := Fintype.equivFin Γ
    have hQ := hsize Q e
    have hQpos : 0 < Q := hn.trans_le hQ
    have hq : (0:ℝ)<Q := by exact_mod_cast hQpos
    have hh := finite_transport_section t (groupTransport G a ha e) (e ∘ s) lam hQpos
      hp (graphTriangleWeight_nonneg G) (graphTriangleWeight_swap G) (graphTriangleWeight_tail_swap G)
      (groupTransport_positiveConnected G a ha e hc hk) hlam hlam' hRay
    have hi : 1/(Q:ℝ) ≤ 1/(J:ℝ) := one_div_le_one_div_of_le hJ (by exact_mod_cast hQ)
    have hle : (1-lam/(1-lam))/(Q:ℝ) ≤ 1/(Q:ℝ) := by
      apply div_le_div_of_nonneg_right _ hq.le
      have := div_nonneg hlam (show 0 ≤ 1-lam by linarith)
      linarith
    simp_rw [regularTransport_finite_section_eq G a ha e s]
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) hM)
  | inr hinf =>
    let := hinf
    have hh := CoverL2.infinite_transport_section t (regularTransport G a ha) s lam
      hp (graphTriangleWeight_nonneg G) (graphTriangleWeight_swap G) (graphTriangleWeight_tail_swap G)
      (regularTransport_connected G a ha hc hk) hlam hlam' hRay
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith [div_nonneg (show 0 ≤ (1:ℝ) by norm_num) hJ.le]) hM)


open AbstractSimplicialComplex
open AbstractSimplicialComplex.EdgePathClass

/-- An actual two-edge path class in a clique complex. -/
def twoEdgeClass {n : ℕ} (G : SimpleGraph (Fin n)) (r z x : Fin n)
    (h : G.Adj r z) (h' : G.Adj z x) : G.cliqueComplex.EdgePathClass r x :=
  (ofEdge ((clique_isEdge_iff G).mpr (.inr h))).comp
    (ofEdge ((clique_isEdge_iff G).mpr (.inr h')))

/-- Each selected column carries a genuine, common two-edge homotopy
class in the earlier clique complex. -/
def GiantPathFamily {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n)
    (B : Finset (Fin n)) (S : Fin n → Finset (Fin n)) : Prop :=
  ∀ x ∈ B, ∃ p : G.cliqueComplex.EdgePathClass r x,
    ∀ z ∈ S x, ∃ (h : G.Adj r z) (h' : G.Adj z x), p = twoEdgeClass G r z x h h'

/-- An actual common path family in the final graph gives a common
voltage for the regular representation of its edge-path group. -/
theorem section_of_pathFamily {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n)
    (hc : G.Connected) (B : Finset (Fin n)) (S : Fin n → Finset (Fin n))
    (hG : GiantPathFamily G r B S) :
    ∃ a : Fin n → Fin n → G.cliqueComplex.EdgePathGroup r,
      FlatGroupLabel G a ∧ GroupLabelConnected G a ∧
      ∃ s : Fin n → G.cliqueComplex.EdgePathGroup r, ∀ x ∈ B, ∀ z ∈ S x,
        G.Adj r z ∧ G.Adj z x ∧ s x = a r z * a z x := by
  let root := monodromyRoots G hc r
  let q := MonoidHom.id (G.cliqueComplex.EdgePathGroup r)
  let a := monodromyLabel G r q root
  let s (x : Fin n) := if hx : x ∈ B then voltage G r q root (Classical.choose (hG x hx)) else 1
  refine ⟨a,⟨monodromyLabel_symm G r q root,fun _ _ _ => monodromyLabel_flat G r q root⟩,
    monodromy_connected G r q root Function.surjective_id,s,?_⟩
  intro x hx z hz
  obtain ⟨h,h',hp⟩ := Classical.choose_spec (hG x hx) z hz
  refine ⟨h,h',?_⟩
  dsimp [s,a]
  simp only [hx,dite_true]
  rw [hp,twoEdgeClass,voltage_comp,monodromyLabel_edge G r q root h,monodromyLabel_edge G r q root h']

/-- Final deterministic spectral contradiction from a large genuine
path-class family and tested reserve edges. The group is the actual
clique-complex edge-path group, not a separately assumed cover. -/
theorem giant_pathFamily_forces_subsingleton {n J : ℕ}
    (G0 G1 G : SimpleGraph (Fin n)) (h0 : G0 ≤ G) (h1 : G1 ≤ G)
    (r : Fin n) (B : Finset (Fin n)) (S : Fin n → Finset (Fin n))
    (hpaths : GiantPathFamily G r B S)
    (hprev : ∀ x ∈ B, ∀ z ∈ S x, G0.Adj r z ∧ G0.Adj z x)
    (hc : G.Connected) (lam : ℝ) (hlam : 0 ≤ lam) (hlam' : lam < (1/2:ℝ))
    (hRay : GraphLinkRayleigh G lam)
    (hJ : 0 < J)
    (hsize : ∀ (Q : ℕ), (G.cliqueComplex.EdgePathGroup r ≃ Fin Q) → Q ≤ 1 ∨ J ≤ Q)
    (d k D U : ℕ) (hpos : 0 < d*k)
    (hd : ∀ u, d ≤ (neighborLabels G u).card)
    (hk : ∀ u v, G.Adj u v → k ≤ (commonNeighborLabels G u v).card)
    (hD : ∀ u, (neighborLabels G u).card ≤ D)
    (hU : ∀ u v, G.Adj u v → (commonNeighborLabels G u v).card ≤ U)
    (hlarge : (2*lam+1/(J:ℝ))*((n:ℝ)*D*U) <
      (presentTestCount (eligibleEdges B S) G1:ℝ)*k) :
    Subsingleton (G.cliqueComplex.EdgePathGroup r) := by
  by_contra hnontrivial
  obtain ⟨a,ha,hconn,s,hs⟩ := section_of_pathFamily G r hc B S hpaths
  have hsize' (Q : ℕ) (e : G.cliqueComplex.EdgePathGroup r ≃ Fin Q) : J ≤ Q := by
    rcases hsize Q e with h | h
    · have hF : Subsingleton (Fin Q) := ⟨fun u v => Fin.ext (by omega)⟩
      exact (hnontrivial ⟨fun u v => e.injective (hF.elim _ _)⟩).elim
    · exact h
  let A := regularTransport G a ha
  have hp (u : Fin n) : 0 < vertexWeight (edgeWeight (graphTriangleWeight G)) u :=
    (show 0 < (d:ℝ)*k by exact_mod_cast hpos).trans_le (graph_vertexWeight_lower G u d k (hd u) (hk u))
  have hk' (u v : Fin n) (huv : G.Adj u v) : 0 < (commonNeighborLabels G u v).card := by
    have : 0 < k := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hpos)
    exact this.trans_le (hk u v huv)
  have hu := regular_section_large_group_bound G a ha hconn s lam hlam hlam' hRay hJ hsize' hp hk'
  have hlow := reserve_section_weight_lower G0 G1 G h0 h1 r B S A 1 s k hk (fun x hx z hz => by
    obtain ⟨h,h'⟩ := hprev x hx z hz
    refine ⟨h,h',?_⟩
    change s x = (1*a r z)*a z x
    rw [one_mul]
    exact (hs x hx z hz).2.2)
  have hM := graph_mass_upper G D U hD hU
  have hcoef : 0 ≤ 2*lam+1/(J:ℝ) := by positivity
  exact (not_lt_of_ge (hlow.trans (hu.trans (mul_le_mul_of_nonneg_left hM hcoef)))) hlarge


open TauCeti.SetLike

theorem edge_mono {V : Type*} {K L : AbstractSimplicialComplex V}
    (h : K ≤ L) {u v : V} (he : K.IsEdge u v) : L.IsEdge u v := by
  obtain ⟨s,hs,hu,hv⟩ := he
  exact ⟨s,h hs,hu,hv⟩

theorem triangle_mono {V : Type*} {K L : AbstractSimplicialComplex V}
    (h : K ≤ L) {u v w : V} (he : K.IsTriangle u v w) : L.IsTriangle u v w := by
  obtain ⟨s,hs,hu,hv,hw⟩ := he
  exact ⟨s,h hs,hu,hv,hw⟩

def edgePathMono {V : Type*} {K L : AbstractSimplicialComplex V}
    (h : K ≤ L) {u v : V} : K.EdgePath u v → L.EdgePath u v
  | .nil => .nil
  | .cons he p => .cons (edge_mono h he) (edgePathMono h p)

theorem edgePathMono_append {V : Type*} {K L : AbstractSimplicialComplex V}
    (h : K ≤ L) {u v w : V} (p : K.EdgePath u v) (q : K.EdgePath v w) :
    edgePathMono h (p.append q) = (edgePathMono h p).append (edgePathMono h q) := by
  induction p with
  | nil => rfl
  | cons hp p ih => simp [edgePathMono,ih]

theorem edgePathMono_step {V : Type*} {K L : AbstractSimplicialComplex V}
    (h : K ≤ L) {u v : V} {p q : K.EdgePath u v} (hst : K.EdgePathStep p q) :
    L.EdgePathStep (edgePathMono h p) (edgePathMono h q) := by
  cases hst with
  | loop_del p ha q => simpa [edgePathMono_append,edgePathMono] using
      (EdgePathStep.loop_del (edgePathMono h p) (edge_mono h ha) (edgePathMono h q))
  | loop_ins p ha q => simpa [edgePathMono_append,edgePathMono] using
      (EdgePathStep.loop_ins (edgePathMono h p) (edge_mono h ha) (edgePathMono h q))
  | triangle_contract p hab hbc hac ht q => simpa [edgePathMono_append,edgePathMono] using
      (EdgePathStep.triangle_contract (edgePathMono h p) (edge_mono h hab) (edge_mono h hbc)
        (edge_mono h hac) (triangle_mono h ht) (edgePathMono h q))
  | triangle_expand p hab hbc hac ht q => simpa [edgePathMono_append,edgePathMono] using
      (EdgePathStep.triangle_expand (edgePathMono h p) (edge_mono h hab) (edge_mono h hbc)
        (edge_mono h hac) (triangle_mono h ht) (edgePathMono h q))

def edgePathClassMono {V : Type*} {K L : AbstractSimplicialComplex V}
    (h : K ≤ L) {u v : V} : K.EdgePathClass u v → L.EdgePathClass u v :=
  Quotient.map (edgePathMono h) (fun p q hp => by
    change K.EdgePathHomotopic p q at hp
    exact hp.lift (p := L.EdgePathStep) (edgePathMono h) (fun _ _ H => edgePathMono_step h H))

theorem edgePathClassMono_comp {V : Type*} {K L : AbstractSimplicialComplex V}
    (h : K ≤ L) {u v w : V} (p : K.EdgePathClass u v) (q : K.EdgePathClass v w) :
    edgePathClassMono h (p.comp q) =
      (edgePathClassMono h p).comp (edgePathClassMono h q) := by
  obtain ⟨p,rfl⟩ := Quotient.exists_rep p
  obtain ⟨q,rfl⟩ := Quotient.exists_rep q
  change EdgePathClass.mk (edgePathMono h (p.append q)) =
    EdgePathClass.mk ((edgePathMono h p).append (edgePathMono h q))
  rw [edgePathMono_append]

theorem giantPathFamily_mono {n : ℕ} {G G' : SimpleGraph (Fin n)}
    (h : G ≤ G') (r : Fin n) (B : Finset (Fin n)) (S : Fin n → Finset (Fin n))
    (hG : GiantPathFamily G r B S) : GiantPathFamily G' r B S := by
  intro x hx
  obtain ⟨p,hp⟩ := hG x hx
  let hK := SimpleGraph.cliqueComplex_mono h
  refine ⟨edgePathClassMono hK p,fun z hz => ?_⟩
  obtain ⟨ha,hb,hp'⟩ := hp z hz
  refine ⟨h ha,h hb,?_⟩
  rw [hp',twoEdgeClass,edgePathClassMono_comp]
  rfl


def giantIncidenceTarget := floorPower (4/3-slack)
def giantEligibleTarget := floorPower (2-1/200)
def giantReserveTarget := floorPower (5/3-1/100)
def giantTripleCap := ceilPower slack
def giantRayleigh (n : ℕ) : ℝ := (n:ℝ)^(-(1/30:ℝ))

theorem giant_numeric_eventually :
    ∀ᶠ n : ℕ in atTop,
      2*(rectDf n:ℝ) ≤ giantIncidenceTarget n ∧
      4*(rectDf n:ℝ)*giantTripleCap n*giantEligibleTarget n ≤ (giantIncidenceTarget n:ℝ)^2 ∧
      0 ≤ giantRayleigh n ∧ giantRayleigh n ≤ 1/10 ∧
      (2*giantRayleigh n+1/(quotientAlphabet n:ℝ))*((n:ℝ)*rectDf n*rectUf n) <
        (giantReserveTarget n:ℝ)*graphMinCodegree n := by
  have hD := ceilPower_growth (by norm_num [slack] : 0<2/3+slack)
  have hU := ceilPower_growth (by norm_num [slack] : 0<1/3+slack)
  have hK := floorPower_growth (by norm_num [slack] : 0<1/3-slack)
  have hT := floorPower_growth (by norm_num [slack] : 0<4/3-slack)
  have hC := ceilPower_growth (by norm_num [slack] : 0<slack)
  have hE := floorPower_growth (by norm_num : (0:ℝ)<2-1/200)
  have hR := floorPower_growth (by norm_num : (0:ℝ)<5/3-1/100)
  have hN : PowExact (fun n : ℕ => (n:ℝ)) 1 := by simpa using powExact_rpow 1
  have h1 := powUpper_eventually_le (powUpper_constMul hD.1 (c := 2) (by norm_num)) hT.2
    (by norm_num [slack])
  have h2 := powUpper_eventually_le (powUpper_constMul (powUpper_mul (powUpper_mul hD.1 hC.1) hE.1)
    (c := 4) (by norm_num)) (powLower_natPower hT.2 2) (by norm_num [slack])
  have hLam := powExact_rpow (-(1/30:ℝ))
  have hLamsmall := powUpper_eventually_le hLam.1 (powExact_const (c := 1/10) (by norm_num)).2 (by norm_num)
  have hQ := powUpper_eventually_le (powExact_rpow (1/30:ℝ)).1 quotientAlphabet_growth.2 (by norm_num)
  have hmass := powUpper_mul (powUpper_mul hN.1 hD.1) hU.1
  have h3 := powUpper_eventually_le (powUpper_constMul (powUpper_mul hLam.1 hmass) (c := 6) (by norm_num))
    (powLower_mul hR.2 hK.2) (by norm_num [slack])
  have hrpos := powUpper_eventually_le (powExact_const (c := 1) zero_lt_one).1 (powLower_mul hR.2 hK.2)
    (by norm_num [slack])
  filter_upwards [h1,h2,hLamsmall,hQ,h3,hrpos,eventually_ge_atTop (1:ℕ)] with n h1 h2 hLamsmall hQ h3 hrpos hn
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hLamnonneg : 0 ≤ giantRayleigh n := Real.rpow_nonneg hn'.le _
  have hQpos : (0:ℝ)<quotientAlphabet n := by exact_mod_cast (show 0 < quotientAlphabet n from by unfold quotientAlphabet; omega)
  have hinv : 1/(quotientAlphabet n:ℝ) ≤ giantRayleigh n := by
    exact (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn' _) hQ).trans_eq (by rw [giantRayleigh,Real.rpow_neg hn'.le,one_div])
  change 2*(rectDf n:ℝ) ≤ giantIncidenceTarget n at h1
  change 4*((rectDf n:ℝ)*giantTripleCap n*giantEligibleTarget n) ≤ (giantIncidenceTarget n:ℝ)^2 at h2
  change giantRayleigh n ≤ 1/10 at hLamsmall
  change 6*(giantRayleigh n*((n:ℝ)*rectDf n*rectUf n)) ≤ (giantReserveTarget n:ℝ)*graphMinCodegree n at h3
  change (1:ℝ) ≤ (giantReserveTarget n:ℝ)*graphMinCodegree n at hrpos
  refine ⟨h1,by linarith,hLamnonneg,hLamsmall,?_⟩
  have hh := mul_le_mul_of_nonneg_right (show 2*giantRayleigh n+1/(quotientAlphabet n:ℝ) ≤ 3*giantRayleigh n by linarith)
    (by positivity : 0 ≤ (n:ℝ)*rectDf n*rectUf n)
  nlinarith

theorem giant_eligible_eventually :
    ∀ᶠ n : ℕ in atTop, ∀ (A B : Finset (Fin n)) (S : Fin n → Finset (Fin n)),
      A.card ≤ rectDf n →
      (∀ x ∈ B, S x ⊆ A) →
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y → (S x ∩ S y).card ≤ giantTripleCap n) →
      (giantIncidenceTarget n:ℝ) ≤ ∑ x ∈ B, ((S x).card:ℝ) →
      giantEligibleTarget n ≤ (eligibleEdges B S).card := by
  have hp := powUpper_eventually_le (powExact_const (c := 1) zero_lt_one).1
    (ceilPower_growth (by norm_num [slack] : 0<2/3+slack)).2 (by norm_num [slack])
  have hq := powUpper_eventually_le (powExact_const (c := 1) zero_lt_one).1
    (ceilPower_growth (by norm_num [slack] : 0<slack)).2 (by norm_num [slack])
  filter_upwards [giant_numeric_eventually,hp,hq] with n hnum hp hq A B S hA hS hC hT
  have hA' : (A.card:ℝ) ≤ rectDf n := by exact_mod_cast hA
  have hT' : 2*(A.card:ℝ) ≤ ∑ x ∈ B, ((S x).card:ℝ) := by linarith [hnum.1]
  have hE := eligibleEdges_of_large_incidence A B S (giantTripleCap n) hS hC hT'
  have hnonneg : 0 ≤ (giantIncidenceTarget n:ℝ) := by positivity
  have hT2 : (giantIncidenceTarget n:ℝ)^2 ≤ (∑ x ∈ B, ((S x).card:ℝ))^2 := by gcongr
  have hA2 : 4*(A.card:ℝ)*(giantTripleCap n:ℝ)*(eligibleEdges B S).card ≤
    4*(rectDf n:ℝ)*giantTripleCap n*(eligibleEdges B S).card := by gcongr
  have h := hnum.2.1.trans (hT2.trans (hE.trans hA2))
  have hpos : 0 < 4*(rectDf n:ℝ)*giantTripleCap n := by
    change (1:ℝ) ≤ rectDf n at hp
    change (1:ℝ) ≤ giantTripleCap n at hq
    positivity
  exact_mod_cast (le_of_mul_le_mul_left h hpos)

theorem giant_reserve_eventually {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ∀ᶠ n : ℕ in atTop,
      (giantReserveTarget n:ℝ) ≤ (scaledParam 3 c n:ℝ)*giantEligibleTarget n/4 := by
  have h := powUpper_eventually_le
    (powUpper_constMul (floorPower_growth (by norm_num : (0:ℝ)<5/3-1/100)).1 (c := 4) (by norm_num))
    (powLower_mul (powExact_scaledParam (by norm_num : 0<3) hc hc1).2
      (floorPower_growth (by norm_num : (0:ℝ)<2-1/200)).2) (by norm_num)
  filter_upwards [h] with n hn
  change 4*(giantReserveTarget n:ℝ) ≤ (scaledParam 3 c n:ℝ)*giantEligibleTarget n at hn
  linarith


/-- The genuine graph-to-simply-connected-space transfer. -/
theorem clique_simplyConnected_of_edgePath_subsingleton {n : ℕ} (G : SimpleGraph (Fin n))
    (r : Fin n) (hc : G.Connected) (hsub : Subsingleton (G.cliqueComplex.EdgePathGroup r)) :
    SimplyConnectedSpace G.cliqueComplex.Realization := by
  have hpc := G.cliqueComplex.pathConnectedSpace_realization_of_edgePath r
    (fun v => ⟨graphWalkEdgePath G (Classical.choice (hc.preconnected r v))⟩)
  let := hpc
  have hfg : Subsingleton (FundamentalGroup G.cliqueComplex.Realization
      (AbstractSimplicialComplex.vertex G.cliqueComplex r)) :=
    ⟨fun a b => (G.cliqueComplex.edgePathGroupMulEquivFundamentalGroup r).symm.injective (hsub.elim _ _)⟩
  let := hfg
  exact TauCeti.simplyConnectedSpace_of_subsingleton_fundamentalGroup
    (AbstractSimplicialComplex.vertex G.cliqueComplex r)

/-- On actual high-probability graph events, one sufficiently large family
of genuine earlier path classes and a third independent reserve force
simple connectivity of the final realization. -/
theorem giant_pathFamily_final_eventually {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (G0 G1 G : SimpleGraph (Fin n)), G0 ≤ G → G1 ≤ G →
      smallQuotientGraphGood c n G →
      GraphLinkRayleigh G (giantRayleigh n) →
      ∀ (r : Fin n) (B : Finset (Fin n)) (S : Fin n → Finset (Fin n)),
        GiantPathFamily G0 r B S →
        giantReserveTarget n ≤ presentTestCount (eligibleEdges B S) G1 →
        SimplyConnectedSpace G.cliqueComplex.Realization := by
  filter_upwards [no_small_flat_group_eventually hc hc1,giant_numeric_eventually,
    rect_eventual_conditions hc hc1,spectral_repair_conditions_eventually,
    eventually_ge_atTop (1:ℕ)] with n hsmall hnum hrect hspec hn G0 G1 G h0 h1 hgood hRay r B S hpath hcount
  have hRay' : GraphLinkRayleigh G (1/10) := by
    intro u f hf
    apply (hRay u f hf).trans
    have hnn : 0 ≤ weightedNormSq (graphTriangleWeight G u) f := by
      unfold weightedNormSq vertexWeight
      exact sum_nonneg (fun v _ => mul_nonneg (sum_nonneg fun z _ => graphTriangleWeight_nonneg G u v z) (sq_nonneg _))
    exact mul_le_mul_of_nonneg_right hnum.2.2.2.1 hnn
  have hkpos : 0 < graphMinCodegree n := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hspec)
  have hconn := graphLowerGood_connected (by omega : 0<n) hkpos G hgood.2.1
  have hpath' := giantPathFamily_mono h0 r B S hpath
  obtain ⟨a,ha,hconnA,_,_⟩ := section_of_pathFamily G r hconn B S hpath'
  have hsize (Q : ℕ) (e : G.cliqueComplex.EdgePathGroup r ≃ Fin Q) : Q ≤ 1 ∨ quotientAlphabet n ≤ Q := by
    by_contra H
    push Not at H
    exact hsmall G hgood hRay' Q (by omega) H.2.le e a ha hconnA
  have hD (u : Fin n) : (neighborLabels G u).card ≤ rectDf n := (hgood.2.2.1 u).le.trans hrect.2.2.2.1
  have hU (u v : Fin n) (huv : G.Adj u v) : (commonNeighborLabels G u v).card ≤ rectUf n :=
    (hgood.2.2.2 u v huv.ne).le.trans hrect.2.2.1
  have hprev (x : Fin n) (hx : x ∈ B) (z : Fin n) (hz : z ∈ S x) : G0.Adj r z ∧ G0.Adj z x := by
    obtain ⟨p,hp⟩ := hpath x hx
    obtain ⟨h,h',_⟩ := hp z hz
    exact ⟨h,h'⟩
  refine clique_simplyConnected_of_edgePath_subsingleton G r hconn
    (giant_pathFamily_forces_subsingleton G0 G1 G h0 h1 r B S hpath' hprev hconn
      (giantRayleigh n) hnum.2.2.1 (hnum.2.2.2.1.trans_lt (by norm_num)) hRay
      (by unfold quotientAlphabet; omega) hsize
      (graphMinDegree n) (graphMinCodegree n) (rectDf n) (rectUf n)
      hspec.1 hgood.2.1.1 (fun u v huv => hgood.2.1.2 u v huv.ne) hD hU ?_)
  exact hnum.2.2.2.2.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (Nat.cast_nonneg _))

end RandomThresholds
