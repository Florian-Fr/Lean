import RandomThresholds.ActualWitnessSoundness
import RandomThresholds.PoolSizeAsymptotics

set_option autoImplicit false
noncomputable section
open Finset MeasureTheory ProbabilityTheory SimpleGraph Filter Topology
open scoped BigOperators Classical
namespace RandomThresholds
open RootRelabel RootAggregate RootActiveUniform ActualWitnessPaths WitnessCounting WitnessTransport CanonicalWitnessTypes

def goodActivePole {K : Type*} [Fintype K] (typ : K → DiskType)
    (T : ∀ h, BalancedTemplate (typ h)) (k : ℕ) (θ c : ℝ)
    {n : ℕ} (G : SimpleGraph (Fin n)) (r x : Fin n) : Prop :=
  let O := observedEdges (twoPoleTests r x) G
  goodPoleSizes (scaledParam 3 c n) (poolTolerance n) (c^3) r x O ∧
    ∃ P : PolePool r x O, θ*(P.m+2) ≤
      ((univ.filter fun u : Fin (P.m+2) => 0<rootCount typ (Tp typ T) (k:=k) u
        (G.comap P.embed).edgeSet).card:ℝ)

theorem PolePool.sizesGood_of_good {n : ℕ} {r x : Fin n} {O : Finset (Sym2 (Fin n))}
    (P : PolePool r x O) (p : unitInterval) (e y : ℝ)
    (h : goodPoleSizes p e y r x O) : sizesGood p e y P.m P.A P.B P.D := by
  have hM : P.m = (poleClass r x O true true).card-2 := by
    have := P.state_card
    omega
  rw [hM,P.left_card,P.right_card,P.neither_card]
  exact h.2

/-- For fixed δ, uniformly over the two enclosing poles, there are many
active states with failure probability at most δ plus the vanishing
exposed pool size error. The conditioning uses exact original graph laws. -/
theorem goodActivePole_failure_eventually {K : Type*} [Fintype K] (typ : K → DiskType)
    (T : ∀ h, BalancedTemplate (typ h)) (hcan : CanonicalTypes typ T)
    (k : ℕ) {c : ℝ} (hc : 0<c) (hc1 : c≤1)
    (hSuper : 1<lambda typ (c^3)) (δ : ℝ) (hδ : 0<δ) :
    ∀ᶠ n : ℕ in atTop, ∀ r x : Fin n, r≠x →
      (flagGraphLaw n (scaledParam 3 c n)).real {G |
        ¬ goodActivePole typ T k (δ*(1-(lambda typ (c^3))⁻¹)/16) c G r x} ≤
        δ+poolFailureUpper c n := by
  have hp := powUpper_tends_zero (powExact_scaledParam (by norm_num : 0<3) hc hc1).1 (by norm_num)
  have hu := active_fraction_uniform typ T hcan k (scaledParam 3 c) poolTolerance (c^3) δ
    (by positivity) hSuper hδ hp poolTolerance_tendsto
  filter_upwards [hu,goodPoleSizes_failure_eventually hc hc1] with n hU hSize r x hne
  let p := scaledParam 3 c n
  let θ := δ*(1-(lambda typ (c^3))⁻¹)/16
  let good := goodPoleSizes p (poolTolerance n) (c^3) r x
  let E (O : Finset (Sym2 (Fin n))) : Set (SimpleGraph (Fin n)) :=
    {G | ∀ P : PolePool r x O,
      ((univ.filter fun u : Fin (P.m+2) => 0<rootCount typ (Tp typ T) (k:=k) u
        (G.comap P.embed).edgeSet).card:ℝ) < θ*(P.m+2)}
  have hCond := observed_conditional_event_bound p (twoPoleTests r x) E good δ hδ.le (fun O hO hg hpos => by
    let P := actualPolePool r x O hg.1
    have hs := P.sizesGood_of_good p (poolTolerance n) (c^3) hg
    have hsub : E O ⊆ {G | ((univ.filter fun u : Fin (P.m+2) => 0<rootCount typ (Tp typ T) (k:=k) u
      (G.comap P.embed).edgeSet).card:ℝ) < θ*(P.m+2)} :=
        fun G hG => hG P
    let : IsProbabilityMeasure (cond (flagGraphLaw n p) {G | observedEdges (twoPoleTests r x) G = O}) := cond_isProbabilityMeasure hpos
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((conditional_activeFailure_eq typ T k p r x O hO hpos P θ).le.trans
        (hU P.m P.A P.B P.D hs)))
  have hsub : {G : SimpleGraph (Fin n) | ¬ goodActivePole typ T k θ c G r x} ⊆
      {G | good (observedEdges (twoPoleTests r x) G) ∧ G ∈ E (observedEdges (twoPoleTests r x) G)} ∪
      {G | ¬ good (observedEdges (twoPoleTests r x) G)} := by
    intro G hG
    by_cases hg : good (observedEdges (twoPoleTests r x) G)
    · apply Or.inl
      refine ⟨hg,?_⟩
      intro P
      by_contra h
      exact hG ⟨hg,⟨P,le_of_not_gt h⟩⟩
    · exact Or.inr hg
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add hCond (hSize r x hne)))

/-- The second graph layer restricted to any predetermined state
embedding has precisely its own binomial graph law. -/
theorem unconditional_comap_graph_law {n m : ℕ} (p : unitInterval) (ι : Fin m ↪ Fin n) :
    (flagGraphLaw n p).map (fun G => G.comap ι) = flagGraphLaw m p := by
  rw [flagGraphLaw,← inhomogeneousRandomMeasure_const_eq_binomialRandom,
    TopComb.RandomGraph.map_comap_inhomogeneousRandomMeasure,
    inhomogeneousRandomMeasure_const_eq_binomialRandom]

def giantColumn {n : ℕ} (G : SimpleGraph (Fin n)) (r x : Fin n) (t : ℕ) : Prop :=
  ∃ S : Finset (Fin n), t ≤ S.card ∧ GiantPathFamily G r {x} (fun _ => S)

theorem giantColumn_mono {n : ℕ} {G G' : SimpleGraph (Fin n)} (h : G≤G')
    (r x : Fin n) (t : ℕ) (hg : giantColumn G r x t) : giantColumn G' r x t := by
  obtain ⟨S,hS,hp⟩ := hg
  exact ⟨S,hS,giantPathFamily_mono h r {x} (fun _ => S) hp⟩

/-- A large actual class on the finite state pool gives a large column
of original labels, without duplicate image labels. -/
theorem largeStateClass_to_giantColumn {n m : ℕ} (G : SimpleGraph (Fin n))
    (ι : Fin m ↪ Fin n) (r x : Fin n)
    (hr : ∀ u, G.Adj r (ι u)) (hx : ∀ u, G.Adj (ι u) x)
    (t : ℕ) (v : Fin m)
    (h : t ≤ (univ.filter fun u =>
      twoEdgeClass G r (ι u) x (hr u) (hx u) = twoEdgeClass G r (ι v) x (hr v) (hx v)).card) :
    giantColumn G r x t := by
  let F := univ.filter fun u => twoEdgeClass G r (ι u) x (hr u) (hx u) =
    twoEdgeClass G r (ι v) x (hr v) (hx v)
  refine ⟨F.map ι,by simpa [F] using h,?_⟩
  intro y hy
  rw [mem_singleton] at hy
  subst y
  refine ⟨twoEdgeClass G r (ι v) x (hr v) (hx v),fun z hz => ?_⟩
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
  exact ⟨hr u,hx u,(mem_filter.mp hu).2.symm⟩


/-- Actual conditional second-layer bound for a single column after
the first graph and its witness classes are fixed. -/
theorem polePool_sprinkle_column_failure {K : Type*} [Fintype K] (typ : K → DiskType)
    (T : ∀ h, BalancedTemplate (typ h)) (hSound : ∀ h, DiskTemplateSound (Tp typ T h))
    {n : ℕ} (G : SimpleGraph (Fin n)) (r x : Fin n) (hne : r≠x)
    (P : PolePool r x (observedEdges (twoPoleTests r x) G))
    (k t t' : ℕ) (ht' : 0<t') (ht : t≤t') (p : unitInterval)
    (hactive : 3*t' ≤ (univ.filter (fun u => 0<rootCount typ (Tp typ T) (k:=k) u
      (G.comap P.embed).edgeSet)).card)
    {a ρ β : ℝ} (ha : 0≤a) (hρ : 0≤ρ)
    (hpN : a ≤ (p:ℝ)*(P.m+2)) (htN : ρ*(P.m+2:ℝ) ≤ t')
    (hslack : Real.log 2/(k+1:ℝ) ≤ a*ρ^2-β) :
    (flagGraphLaw n p).real {H | ¬ giantColumn (G⊔H) r x t} ≤
      Real.exp (-β*(P.m+2:ℝ)) := by
  let e := P.stateEmbedding
  let G' := fun H : SimpleGraph (Fin (P.m+2)) => G ⊔ H.map e
  have hG' : ∀ H, G ≤ G' H := fun _ => le_sup_left
  have hr (u : Fin (P.m+2)) := (polePool_state_adj G r x P u).1
  have hx (u : Fin (P.m+2)) := (polePool_state_adj G r x P u).2
  have hMass := hactive.trans (polePool_active_mass typ T hSound G r x hne P k)
  have hE := sprinkle_actual_twoEdge_class_tail G G' hG' e r x hr hx
    (fun H u v huv => (sup_adj _ _ _ _).mpr (Or.inr (map_adj_apply.mpr huv)))
    (k+1) t' (by omega) ht' p hMass ha hρ (by simpa [Nat.cast_add] using hpN) (by simpa [Nat.cast_add] using htN) (by simpa [Nat.cast_add] using hslack)
  let E : Set (SimpleGraph (Fin (P.m+2))) := {H | ∀ v : Fin (P.m+2),
    (univ.filter fun u =>
      twoEdgeClass (G' H) r (e u) x (hG' H (hr u)) (hG' H (hx u)) =
      twoEdgeClass (G' H) r (e v) x (hG' H (hr v)) (hG' H (hx v))).card < t'}
  have hsub : {H : SimpleGraph (Fin n) | ¬ giantColumn (G⊔H) r x t} ⊆
      (fun H : SimpleGraph (Fin n) => H.comap e) ⁻¹' E := by
    intro H hH v
    by_contra hsmall
    have hlarge := largeStateClass_to_giantColumn (G' (H.comap e)) e r x
      (fun u => hG' _ (hr u)) (fun u => hG' _ (hx u)) t' v (le_of_not_gt hsmall)
    obtain ⟨S,hS,hPath⟩ := hlarge
    have hG : G' (H.comap e) ≤ G⊔H := sup_le_sup_left (map_comap_le _ _) _
    exact hH ⟨S,ht.trans hS,giantPathFamily_mono hG r {x} (fun _ => S) hPath⟩
  calc
    _ ≤ (flagGraphLaw n p).real ((fun H : SimpleGraph (Fin n) => H.comap e) ⁻¹' E) :=
      measureReal_mono hsub (measure_ne_top _ _)
    _ = (flagGraphLaw (P.m+2) p).real E := by
      rw [measureReal_def,← Measure.map_apply (measurable_of_finite _) (Set.toFinite E).measurableSet,
        ← measureReal_def,unconditional_comap_graph_law]
    _ ≤ _ := by simpa [Nat.cast_add] using hE

def giantColumnTarget := floorPower (1/3-slack/2)
def poolSizeLower := floorPower (1/3-slack/4)

/-- Numeric conditions for independent sprinkling at any fixed positive
reserve density coefficient. The size of a selected column can be smaller
than any fixed multiple of the state population, but it is still
n^(1/3−slack), enough for the final spectral argument. -/
theorem goodPoolSprinkle_eventually {c d θ : ℝ} (hc : 0<c) (hc1 : c≤1)
    (hd : 0<d) (hd1 : d≤1) (hθ : 0<θ) :
    ∀ᶠ n : ℕ in atTop, ∀ m A B D : ℕ,
      sizesGood (scaledParam 3 c n) (poolTolerance n) (c^3) m A B D →
      poolSizeLower n ≤ m+2 ∧
      0 < ⌈θ/4*(m+2:ℝ)⌉₊ ∧ giantColumnTarget n ≤ ⌈θ/4*(m+2:ℝ)⌉₊ ∧
      (3*(⌈θ/4*(m+2:ℝ)⌉₊:ℕ):ℝ) ≤ θ*(m+2:ℝ) ∧
      d*c^2/2 ≤ (scaledParam 3 d n:ℝ)*(m+2:ℝ) := by
  have hy : 0<c^3 := by positivity
  have ht := poolTolerance_tendsto.eventually_lt_const (show 0<c^3/2 by positivity)
  have hL := floorPower_growth (by norm_num [slack] : 0<1/3-slack/4)
  have hp := powExact_scaledParam (by norm_num : 0<3) hc hc1
  have hLP := powUpper_mul hL.1 hp.1
  have hsmall := powUpper_eventually_le hLP (powExact_const (c := c^3/2) (by positivity)).2 (by norm_num [slack])
  have hlow := powUpper_eventually_le (floorPower_growth (by norm_num [slack] : 0<1/3-slack/2)).1
    (powLower_constMul hL.2 (c := θ/4) (by positivity)) (by norm_num [slack])
  have hmany := powUpper_eventually_le (powExact_const (c := 12) (by norm_num)).1
    (powLower_constMul hL.2 (c := θ) hθ) (by norm_num [slack])
  filter_upwards [ht,hsmall,hlow,hmany,eventually_ge_atTop (1:ℕ)] with n hTol hsmall hlow hmany hn m A B D hs
  let p := scaledParam 3 c n
  let q := scaledParam 3 d n
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hp' : (0:ℝ)<p := by rw [scaledParam_coe hn hc.le hc1]; positivity
  have hmean := (abs_le.mp hs.1).1
  have hM : c^3/2 ≤ (m:ℝ)*p := by linarith
  change (poolSizeLower n:ℝ)*p ≤ c^3/2 at hsmall
  have hLreal : (poolSizeLower n:ℝ) ≤ m := le_of_mul_le_mul_right (hsmall.trans hM) hp'
  have hLnat : poolSizeLower n ≤ m := by exact_mod_cast hLreal
  change (giantColumnTarget n:ℝ) ≤ θ/4*poolSizeLower n at hlow
  change (12:ℝ) ≤ θ*poolSizeLower n at hmany
  have hceil := Nat.le_ceil (θ/4*(m+2:ℝ))
  have hceilup := Nat.ceil_lt_add_one (by positivity : 0≤θ/4*(m+2:ℝ))
  have hceilm : (giantColumnTarget n:ℝ) ≤ (⌈θ/4*(m+2:ℝ)⌉₊:ℝ) :=
    hlow.trans ((mul_le_mul_of_nonneg_left (by linarith) (by positivity : 0≤θ/4)).trans hceil)
  have hratio : (q:ℝ) = (d/c)*(p:ℝ) := by
    rw [scaledParam_coe hn hd.le hd1,scaledParam_coe hn hc.le hc1]
    field_simp [hc.ne']
  refine ⟨hLnat.trans (by omega),?_,by exact_mod_cast hceilm,?_,?_⟩
  · exact_mod_cast ((show 0<θ/4*(m+2:ℝ) by positivity).trans_le hceil)
  · 
    have H := mul_le_mul_of_nonneg_left (show (poolSizeLower n:ℝ) ≤ m+2 by linarith) hθ.le
    linarith
  · rw [hratio]
    have H := mul_le_mul_of_nonneg_left hM (by positivity : 0≤d/c)
    have hcalc : d/c*(c^3/2)=d*c^2/2 := by field_simp [hc.ne']
    rw [hcalc] at H
    nlinarith [mul_nonneg hp'.le (by positivity : 0≤d/c)]


/-- For a supercritical finite witness catalogue, every fixed pair of
distinct poles has a large actual homotopy column with probability
tending uniformly to one after an independent positive sprinkle.
Neither column events nor different pole observations are assumed
independent. -/
theorem giantColumn_failure_uniform {K : Type*} [Fintype K] (typ : K → DiskType)
    (T : ∀ h, BalancedTemplate (typ h)) (hcan : CanonicalTypes typ T)
    (hSound : ∀ h, DiskTemplateSound (Tp typ T h))
    {c d : ℝ} (hc : 0<c) (hc1 : c≤1) (hd : 0<d) (hd1 : d≤1)
    (hSuper : 1<lambda typ (c^3)) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ r x : Fin n, r≠x →
      (flagGraphLaw n (unionParam (scaledParam 3 c n) (scaledParam 3 d n))).real
        {G | ¬ giantColumn G r x (giantColumnTarget n)} ≤ ε := by
  let δ := ε/3
  have hδ : 0<δ := by dsimp [δ]; positivity
  let θ := δ*(1-(lambda typ (c^3))⁻¹)/16
  have hθ : 0<θ := by
    dsimp [θ]
    exact div_pos (mul_pos hδ (sub_pos.mpr ((inv_lt_one₀ (by linarith : 0<lambda typ (c^3))).mpr hSuper))) (by norm_num)
  let a := d*c^2/2
  let ρ := θ/4
  let β := a*ρ^2/2
  have ha : 0<a := by dsimp [a]; positivity
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  have hβ : 0<β := by dsimp [β]; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (Real.log 2/β)
  have hslack : Real.log 2/(k+1:ℝ) ≤ a*ρ^2-β := by
    have h := (div_lt_iff₀ hβ).mp hk
    apply (div_le_iff₀ (by positivity)).mpr
    dsimp [β] at *
    nlinarith
  have hExp : Tendsto (fun n => Real.exp (-β*(poolSizeLower n:ℝ))) atTop (𝓝 0) := by
    have h := powUpper_exp_neg_tends_zero (powExact_const (c := 1) zero_lt_one).1
      (powLower_constMul (floorPower_growth (by norm_num [slack] : 0<1/3-slack/4)).2 hβ) (by norm_num [slack])
    simpa [poolSizeLower] using h
  have hActive := goodActivePole_failure_eventually typ T hcan k hc hc1 hSuper δ hδ
  filter_upwards [hActive,goodPoolSprinkle_eventually hc hc1 hd hd1 hθ,
    poolFailureUpper_tendsto hc hc1 |>.eventually_lt_const hδ,hExp.eventually_lt_const hδ] with
    n hActive hNum hSize hExp r x hne
  let p := scaledParam 3 c n
  let q := scaledParam 3 d n
  let A : Set (SimpleGraph (Fin n)) := {G | ¬ goodActivePole typ T k θ c G r x}
  let E : Set (SimpleGraph (Fin n) × SimpleGraph (Fin n)) :=
    {z | ¬ giantColumn (z.1⊔z.2) r x (giantColumnTarget n)}
  have h := product_section_probability_le_except (flagGraphLaw n p) (flagGraphLaw n q)
    A (Set.toFinite _).measurableSet E (Set.toFinite _).measurableSet
    (b := Real.exp (-β*(poolSizeLower n:ℝ))) (by positivity) (fun G hG => by
      have hgood : goodActivePole typ T k θ c G r x := not_not.mp hG
      obtain ⟨hg,P,hactive⟩ := hgood
      obtain ⟨hLower,hpos,hTarget,hMass,hpN⟩ := hNum P.m P.A P.B P.D (P.sizesGood_of_good p (poolTolerance n) (c^3) hg)
      let t' := ⌈θ/4*(P.m+2:ℝ)⌉₊
      have hMass' : 3*t' ≤ (univ.filter (fun u => 0<rootCount typ (Tp typ T) (k:=k) u
        (G.comap P.embed).edgeSet)).card := by
        dsimp [t']
        exact_mod_cast hMass.trans hactive
      have htN := Nat.le_ceil (ρ*(P.m+2:ℝ))
      change (flagGraphLaw n q).real {H | ¬ giantColumn (G⊔H) r x (giantColumnTarget n)} ≤ _
      refine (polePool_sprinkle_column_failure typ T hSound G r x hne P k (giantColumnTarget n) t'
        hpos hTarget q hMass' ha.le hρ.le hpN htN hslack).trans ?_
      apply Real.exp_le_exp.mpr
      have hLower' : (poolSizeLower n:ℝ) ≤ (P.m:ℝ)+2 := by exact_mod_cast hLower
      nlinarith [mul_le_mul_of_nonneg_left hLower' hβ.le])
  have hmap := independent_graph_union_law n p q
  rw [← hmap,measureReal_def,Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet,← measureReal_def]
  change ((flagGraphLaw n p).prod (flagGraphLaw n q)).real E ≤ _
  have hA := hActive r x hne
  change (flagGraphLaw n p).real A ≤ δ+poolFailureUpper c n at hA
  have h' := h.trans (add_le_add hA (le_refl _))
  dsimp [δ] at *
  linarith

end RandomThresholds
