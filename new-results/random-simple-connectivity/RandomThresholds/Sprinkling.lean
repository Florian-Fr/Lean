import RandomThresholds.CandidateMass

/-!
# Independent-edge sprinkling across large components

Finite cut counting and a deterministic balancing lemma give a large component
after an independent binomial sprinkle on any prescribed disjoint connected
blocks of adequate total mass. The blocks and base graph are arbitrary;
conditioning on the first sample fixes them.
-/

set_option autoImplicit false
noncomputable section
open Finset MeasureTheory ProbabilityTheory SimpleGraph Filter Topology
open scoped BigOperators Classical
namespace RandomThresholds

variable {V : Type*} [DecidableEq V]

/-- Distinct original unordered crossing pairs between disjoint sets. -/
def crossingPairs (U W : Finset V) : Finset (Sym2 V) :=
  (U.product W).image (fun x => s(x.1,x.2))

theorem crossingPairs_card (U W : Finset V) (hd : Disjoint U W) :
    (crossingPairs U W).card = U.card*W.card := by
  unfold crossingPairs
  have hin : Set.InjOn (fun x : V×V => s(x.1,x.2)) ↑(U.product W) := by
    intro a ha b hb h
    obtain ⟨haU,haW⟩ := mem_product.mp ha
    obtain ⟨hbU,hbW⟩ := mem_product.mp hb
    rcases Sym2.eq_iff.mp h with h | h
    · exact Prod.ext h.1 h.2
    · exact False.elim (Finset.disjoint_left.mp hd haU (h.1.symm ▸ hbW))
  exact (card_image_of_injOn hin).trans (card_product U W)

theorem crossingPairs_not_diag (U W : Finset V) (hd : Disjoint U W)
    (e : Sym2 V) (he : e ∈ crossingPairs U W) : ¬ e.IsDiag := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  obtain ⟨hxU,hxW⟩ := mem_product.mp hx
  intro h
  exact Finset.disjoint_left.mp hd hxU ((Sym2.mk_isDiag_iff.mp h).symm ▸ hxW)

/-- The no-crossing-edge event for an actual graph. -/
def noCrossGraphEvent {n : ℕ} (U W : Finset (Fin n)) : Set (SimpleGraph (Fin n)) :=
  {G | ∀ u ∈ U, ∀ w ∈ W, ¬ G.Adj u w}

theorem noCrossGraphEvent_eq {n : ℕ} (U W : Finset (Fin n)) :
    noCrossGraphEvent U W = graphSignedEvent ∅ (crossingPairs U W) := by
  ext G
  simp only [noCrossGraphEvent, graphSignedEvent, Set.mem_ofPred_eq, Finset.notMem_empty,
    IsEmpty.forall_iff, implies_true, true_and]
  constructor
  · intro h e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    obtain ⟨hxU,hxW⟩ := mem_product.mp hx
    exact fun hh => h x.1 hxU x.2 hxW ((mem_edgeSet G).mp hh)
  · intro h u hu w hw hh
    exact h s(u,w) (mem_image.mpr ⟨(u,w),mem_product.mpr ⟨hu,hw⟩,rfl⟩)
      ((mem_edgeSet G).mpr hh)

/-- Exact absent-cut probability in the fresh binomial graph. -/
theorem noCrossGraphEvent_probability {n : ℕ} (p : unitInterval)
    (U W : Finset (Fin n)) (hd : Disjoint U W) :
    (flagGraphLaw n p).real (noCrossGraphEvent U W) = (1-(p : ℝ))^(U.card*W.card) := by
  rw [noCrossGraphEvent_eq,graphSignedEvent_probability p ∅ _ (by simp)
    (crossingPairs_not_diag U W hd) (disjoint_empty_left _),
    crossingPairs_card U W hd,card_empty,pow_zero,one_mul]

/-- Unions of two disjoint subfamilies of disjoint blocks have disjoint labels. -/
theorem disjoint_block_cut {F A : Finset (Finset V)}
    (hF : (↑F : Set (Finset V)).PairwiseDisjoint id) (hA : A ⊆ F) :
    Disjoint (mergeUnion A) (mergeUnion (F \ A)) := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  obtain ⟨B,hB,hvB⟩ := mem_biUnion.mp hv
  obtain ⟨C,hC,hvC⟩ := mem_biUnion.mp hv'
  have hC' := mem_sdiff.mp hC
  have hne : B ≠ C := fun h => hC'.2 (h ▸ hB)
  have hd : Disjoint B C := hF (hA hB) hC'.1 hne
  exact Finset.disjoint_left.mp hd hvB hvC

/-- A balanced choice of whole blocks, both sides having at least m labels. -/
def balancedBlockCuts {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (m : ℕ) :
    Finset (Finset (Finset V)) :=
  F.powerset.filter (fun A => m ≤ (mergeUnion A).card ∧ m ≤ (mergeUnion (F \ A)).card)

/-- Some balanced block cut has no edge in the fresh sprinkle. -/
def balancedCutFailure {n : ℕ} (F : Finset (Finset (Fin n))) (m : ℕ) : Set (SimpleGraph (Fin n)) :=
  ⋃ A ∈ balancedBlockCuts F m, noCrossGraphEvent (mergeUnion A) (mergeUnion (F \ A))

/-- Finite sprinkling union bound: at most 2^#F cuts, each with at least m²
independent absent edge tests. -/
theorem balancedCutFailure_probability {n : ℕ} (p : unitInterval)
    (F : Finset (Finset (Fin n))) (m : ℕ)
    (hF : (↑F : Set (Finset (Fin n))).PairwiseDisjoint id) :
    (flagGraphLaw n p).real (balancedCutFailure F m) ≤
      (2 : ℝ)^F.card*(1-(p : ℝ))^(m^2) := by
  unfold balancedCutFailure
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have hpoint : ∀ A ∈ balancedBlockCuts F m,
      (flagGraphLaw n p).real (noCrossGraphEvent (mergeUnion A) (mergeUnion (F \ A))) ≤
        (1-(p : ℝ))^(m^2) := by
    intro A hA
    have hsub := mem_powerset.mp (mem_filter.mp hA).1
    have hbal := (mem_filter.mp hA).2
    rw [noCrossGraphEvent_probability p _ _ (disjoint_block_cut hF hsub)]
    exact pow_le_pow_of_le_one (sub_nonneg.mpr p.2.2) (by linarith [p.2.1])
      (by rw [pow_two]; exact Nat.mul_le_mul hbal.1 hbal.2)
  calc
    _ ≤ ∑ _A ∈ balancedBlockCuts F m, (1-(p : ℝ))^(m^2) := Finset.sum_le_sum hpoint
    _ = ((balancedBlockCuts F m).card : ℝ)*(1-(p : ℝ))^(m^2) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      exact_mod_cast (show (balancedBlockCuts F m).card ≤ 2^F.card from
        (card_filter_le _ _).trans (card_powerset F).le)) (pow_nonneg (sub_nonneg.mpr p.2.2) _)

/-- Exponential form of the fresh-edge cut bound. -/
theorem balancedCutFailure_exp_bound {n : ℕ} (p : unitInterval)
    (F : Finset (Finset (Fin n))) (m : ℕ)
    (hF : (↑F : Set (Finset (Fin n))).PairwiseDisjoint id) :
    (flagGraphLaw n p).real (balancedCutFailure F m) ≤
      Real.exp ((F.card : ℝ)*Real.log 2-(p : ℝ)*(m : ℝ)^2) := by
  refine (balancedCutFailure_probability p F m hF).trans ?_
  calc
    _ ≤ (2 : ℝ)^F.card*(Real.exp (-(p : ℝ)))^(m^2) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr p.2.2)
        (by simpa only [sub_eq_add_neg,add_comm] using Real.add_one_le_exp (-(p : ℝ))) _) (by positivity)
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.rpow_natCast (2:ℝ), Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
        ← Real.exp_add]
      push_cast
      congr 1
      ring

/-- Finite weighted balancing: if total mass≥3m and each item has size<m,
choose a union of items with both sides at least m. -/
theorem exists_balanced_subfamily {α : Type*} [DecidableEq α]
    (F : Finset α) (w : α → ℕ) (m : ℕ) (hm : 0 < m)
    (htotal : 3*m ≤ ∑ a ∈ F, w a) (hsmall : ∀ a ∈ F, w a < m) :
    ∃ A ⊆ F, m ≤ ∑ a ∈ A, w a ∧ m ≤ ∑ a ∈ F \ A, w a := by
  let G := F.powerset.filter fun A => m ≤ ∑ a ∈ A, w a
  have hG : G.Nonempty := ⟨F,mem_filter.mpr ⟨mem_powerset.mpr le_rfl,by omega⟩⟩
  obtain ⟨A,hA,hmin⟩ := Finset.exists_min_image G Finset.card hG
  have hsub := mem_powerset.mp (mem_filter.mp hA).1
  have hmass := (mem_filter.mp hA).2
  have hAne : A.Nonempty := by
    by_contra! h
    rw [h,Finset.sum_empty] at hmass
    omega
  obtain ⟨a,ha⟩ := hAne
  have hremove : ∑ x ∈ A.erase a, w x < m := by
    by_contra! h
    have hmem : A.erase a ∈ G := mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans hsub),h⟩
    have hc := hmin _ hmem
    rw [card_erase_of_mem ha] at hc
    have hpos : 0 < A.card := card_pos.mpr ⟨a,ha⟩
    omega
  have hAupper : ∑ x ∈ A, w x < 2*m := by
    rw [← sum_erase_add A w ha]
    have hw := hsmall a (hsub ha)
    omega
  have hcomp := Finset.sum_sdiff (f := w) hsub
  exact ⟨A,hsub,hmass,by omega⟩


/-! Actual reachable components and deterministic cut extraction. -/

/-- Labels of S reachable from v in the actual graph (paths may leave S). -/
def reachableLabels (G : SimpleGraph V) (S : Finset V) (v : V) : Finset V :=
  S.filter (fun x => G.Reachable v x)

omit [DecidableEq V] in
@[simp] theorem mem_reachableLabels (G : SimpleGraph V) (S : Finset V) (v x : V) :
    x ∈ reachableLabels G S v ↔ x ∈ S ∧ G.Reachable v x := by
  simp [reachableLabels]

omit [DecidableEq V] in
theorem reachableLabels_eq_of_reachable (G : SimpleGraph V) (S : Finset V) {v w : V}
    (h : G.Reachable v w) : reachableLabels G S v=reachableLabels G S w := by
  ext x
  simp only [mem_reachableLabels]
  exact and_congr_right fun _ => ⟨fun hx => h.symm.trans hx,fun hx => h.trans hx⟩

/-- Components of G restricted to the selected label set S. -/
def reachableBlocks (G : SimpleGraph V) (S : Finset V) : Finset (Finset V) :=
  S.image (reachableLabels G S)

theorem reachableBlocks_disjoint (G : SimpleGraph V) (S : Finset V) :
    (↑(reachableBlocks G S) : Set (Finset V)).PairwiseDisjoint id := by
  intro A hA B hB hne
  change Disjoint A B
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hA
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hB
  have hvx := (mem_reachableLabels G S v x).mp hx
  have hwx := (mem_reachableLabels G S w x).mp hy
  exact hne (reachableLabels_eq_of_reachable G S (hvx.2.trans hwx.2.symm))

theorem reachableBlocks_cover (G : SimpleGraph V) (S : Finset V) :
    mergeUnion (reachableBlocks G S)=S := by
  ext x
  constructor
  · intro hx
    obtain ⟨A,hA,hxA⟩ := mem_biUnion.mp hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hA
    exact (mem_reachableLabels G S v x).mp hxA |>.1
  · intro hx
    exact mem_biUnion.mpr ⟨reachableLabels G S x,mem_image.mpr ⟨x,hx,rfl⟩,
      (mem_reachableLabels G S x x).mpr ⟨hx,Reachable.refl x⟩⟩

theorem reachableBlocks_card_sum (G : SimpleGraph V) (S : Finset V) :
    ∑ A ∈ reachableBlocks G S, A.card = S.card := by
  calc
    _ = (mergeUnion (reachableBlocks G S)).card := (card_biUnion (reachableBlocks_disjoint G S)).symm
    _ = _ := congrArg Finset.card (reachableBlocks_cover G S)

/-- If every component of G meets S in fewer than m labels and |S|≥3m,
there is a partition U,W of S into unions of whole reachable components,
both having ≥m labels and with no cross adjacency. -/
theorem balanced_reachable_cut (G : SimpleGraph V) (S : Finset V) (m : ℕ)
    (hm : 0 < m) (hS : 3*m ≤ S.card)
    (hsmall : ∀ v ∈ S, (reachableLabels G S v).card<m) :
    ∃ U W : Finset V, U ∪ W = S ∧ Disjoint U W ∧ m ≤ U.card ∧ m ≤ W.card ∧
      (∀ x ∈ U, ∀ y ∈ W, ¬ G.Adj x y) ∧
      (∀ x ∈ U, ∀ y ∈ S, G.Reachable x y → y ∈ U) := by
  let F := reachableBlocks G S
  have htotal : 3*m ≤ ∑ A ∈ F, A.card := by rw [reachableBlocks_card_sum]; exact hS
  have hFsmall : ∀ A ∈ F, A.card<m := by
    intro A hA
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hA
    exact hsmall v hv
  obtain ⟨D,hD,hDm,hEm⟩ := exists_balanced_subfamily F Finset.card m hm htotal hFsmall
  let U := mergeUnion D
  let W := mergeUnion (F \ D)
  have hdF := reachableBlocks_disjoint G S
  have hdU : (↑D : Set (Finset V)).PairwiseDisjoint id := by
    intro A hA B hB hne
    exact hdF (hD hA) (hD hB) hne
  have hdW : (↑(F \ D) : Set (Finset V)).PairwiseDisjoint id := by
    intro A hA B hB hne
    exact hdF (mem_sdiff.mp hA).1 (mem_sdiff.mp hB).1 hne
  have hUcard : U.card = ∑ A ∈ D, A.card := card_biUnion hdU
  have hWcard : W.card = ∑ A ∈ F \ D, A.card := card_biUnion hdW
  have hUW : U∪W=S := by
    rw [← reachableBlocks_cover G S]
    ext x
    constructor
    · intro hx
      rcases mem_union.mp hx with hx | hx
      · obtain ⟨A,hA,hxA⟩ := mem_biUnion.mp hx
        exact mem_biUnion.mpr ⟨A,hD hA,hxA⟩
      · obtain ⟨A,hA,hxA⟩ := mem_biUnion.mp hx
        exact mem_biUnion.mpr ⟨A,(mem_sdiff.mp hA).1,hxA⟩
    · intro hx
      obtain ⟨A,hA,hxA⟩ := mem_biUnion.mp hx
      by_cases h : A ∈ D
      · exact mem_union.mpr (Or.inl (mem_biUnion.mpr ⟨A,h,hxA⟩))
      · exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨A,mem_sdiff.mpr ⟨hA,h⟩,hxA⟩))
  have hdisj : Disjoint U W := disjoint_block_cut hdF hD
  have hclosed : ∀ x ∈ U, ∀ y ∈ S, G.Reachable x y → y ∈ U := by
    intro x hx y hy hxy
    obtain ⟨A,hA,hxA⟩ := mem_biUnion.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (hD hA)
    have h := (mem_reachableLabels G S v x).mp hxA
    exact mem_biUnion.mpr ⟨reachableLabels G S v,hA,
      (mem_reachableLabels G S v y).mpr ⟨hy,h.2.trans hxy⟩⟩
  refine ⟨U,W,hUW,hdisj,hUcard ▸ hDm,hWcard ▸ hEm,?_,hclosed⟩
  intro x hx y hy hxy
  have hyS : y ∈ S := hUW ▸ mem_union_right U hy
  exact Finset.disjoint_left.mp hdisj (hclosed x hx y hyS hxy.reachable) hy

/-- Any no-giant outcome after adding the sprinkle has an absent balanced
cut formed by whole connected blocks of the base graph. -/
theorem noGiant_implies_balancedCut {n : ℕ} (G0 G : SimpleGraph (Fin n))
    (F : Finset (Finset (Fin n))) (m : ℕ) (hm : 0 < m)
    (hS : 3*m ≤ (mergeUnion F).card)
    (hconn : ∀ A ∈ F, ∀ x ∈ A, ∀ y ∈ A, G0.Reachable x y)
    (hsmall : ∀ v ∈ mergeUnion F, (reachableLabels (G0⊔G) (mergeUnion F) v).card < m) :
    G ∈ balancedCutFailure F m := by
  let S := mergeUnion F
  obtain ⟨U,W,hUW,hdisj,hUm,hWm,hno,hclosed⟩ :=
    balanced_reachable_cut (G0⊔G) S m hm hS hsmall
  let A := F.filter (fun B => B ⊆ U)
  have hA : A ⊆ F := filter_subset _ _
  have hBS : ∀ B ∈ F, B ⊆ S := by
    intro B hB x hx
    exact mem_biUnion.mpr ⟨B,hB,hx⟩
  have hwhole : ∀ B ∈ F, ∀ x ∈ B, x ∈ U → B ⊆ U := by
    intro B hB x hx hxU y hy
    exact hclosed x hxU y (hBS B hB hy) (Reachable.mono le_sup_left (hconn B hB x hx y hy))
  have hU : mergeUnion A=U := by
    ext x
    constructor
    · intro hx
      obtain ⟨B,hB,hxB⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp hB).2 hxB
    · intro hx
      have hxS : x ∈ S := hUW ▸ mem_union_left W hx
      obtain ⟨B,hB,hxB⟩ := mem_biUnion.mp hxS
      exact mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨hB,hwhole B hB x hxB hx⟩,hxB⟩
  have hW : mergeUnion (F \ A)=W := by
    ext x
    constructor
    · intro hx
      obtain ⟨B,hB,hxB⟩ := mem_biUnion.mp hx
      have hB' := mem_sdiff.mp hB
      have hxS : x ∈ S := hBS B hB'.1 hxB
      have hxu : x ∈ U ∨ x ∈ W := mem_union.mp (hUW.symm ▸ hxS)
      rcases hxu with hxU | hxW
      · exact False.elim (hB'.2 (mem_filter.mpr ⟨hB'.1,hwhole B hB'.1 x hxB hxU⟩))
      · exact hxW
    · intro hx
      have hxS : x ∈ S := hUW ▸ mem_union_right U hx
      obtain ⟨B,hB,hxB⟩ := mem_biUnion.mp hxS
      have hBn : B ∉ A := fun hBA => Finset.disjoint_left.mp hdisj ((mem_filter.mp hBA).2 hxB) hx
      exact mem_biUnion.mpr ⟨B,mem_sdiff.mpr ⟨hB,hBn⟩,hxB⟩
  refine Set.mem_iUnion.mpr ⟨A,Set.mem_iUnion.mpr ⟨
    mem_filter.mpr ⟨mem_powerset.mpr hA,by rw [hU,hW]; exact ⟨hUm,hWm⟩⟩,?_⟩⟩
  rw [hU,hW]
  intro x hx y hy hxy
  exact hno x hx y hy ((SimpleGraph.sup_adj G0 G x y).mpr (Or.inr hxy))

/-- Actual finite giant-component estimate after independent sprinkling.
The selected blocks may have arisen from any first-sample process; once
conditioned on the first sample, the theorem applies without assumptions
on their sizes other than the stated total mass. -/
theorem sprinkle_giant_failure_bound {n : ℕ} (p : unitInterval) (G0 : SimpleGraph (Fin n))
    (F : Finset (Finset (Fin n))) (m : ℕ) (hm : 0 < m)
    (hF : (↑F : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hS : 3*m ≤ (mergeUnion F).card)
    (hconn : ∀ A ∈ F, ∀ x ∈ A, ∀ y ∈ A, G0.Reachable x y) :
    (flagGraphLaw n p).real {G | ∀ v ∈ mergeUnion F,
      (reachableLabels (G0⊔G) (mergeUnion F) v).card < m} ≤
      Real.exp ((F.card : ℝ)*Real.log 2-(p : ℝ)*(m : ℝ)^2) := by
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (balancedCutFailure_exp_bound p F m hF)
  exact fun G hG => noGiant_implies_balancedCut G0 G F m hm hS hconn hG


/-- Linear-scale form of sprinkling. If the root-neighbor population is N,
the fresh edge rate is at least a/N, the target size is at least ρN, and
there are at most N/K base components, then choosing K large gives an
exponentially small failure probability. -/
theorem sprinkle_giant_linear_tail {n : ℕ} (p : unitInterval) (G0 : SimpleGraph (Fin n))
    (F : Finset (Finset (Fin n))) (m N : ℕ) (hm : 0 < m)
    (hF : (↑F : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hS : 3*m ≤ (mergeUnion F).card)
    (hconn : ∀ A ∈ F, ∀ x ∈ A, ∀ y ∈ A, G0.Reachable x y)
    {a ρ K β : ℝ} (_ha : 0 ≤ a) (hρ : 0 ≤ ρ) (_hK : 0 < K)
    (hpN : a ≤ (p : ℝ)*(N : ℝ)) (hmN : ρ*(N : ℝ) ≤ m)
    (hcount : (F.card : ℝ) ≤ (N : ℝ)/K)
    (hslack : Real.log 2/K ≤ a*ρ^2-β) :
    (flagGraphLaw n p).real {G | ∀ v ∈ mergeUnion F,
      (reachableLabels (G0⊔G) (mergeUnion F) v).card < m} ≤
      Real.exp (-β*(N : ℝ)) := by
  refine (sprinkle_giant_failure_bound p G0 F m hm hF hS hconn).trans ?_
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hcut : (F.card : ℝ)*Real.log 2 ≤ (a*ρ^2-β)*(N : ℝ) := by
    calc
      _ ≤ ((N : ℝ)/K)*Real.log 2 := mul_le_mul_of_nonneg_right hcount hlog
      _ = (Real.log 2/K)*(N : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hslack (Nat.cast_nonneg _)
  have hc : a*ρ^2*(N : ℝ) ≤ (p : ℝ)*(m : ℝ)^2 := by
    calc
      _ ≤ ((p : ℝ)*(N : ℝ))*ρ^2*(N : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpN (sq_nonneg _)) (Nat.cast_nonneg _)
      _ = (p : ℝ)*(ρ*(N : ℝ))^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hρ (Nat.cast_nonneg _)) hmN _) p.2.1
  apply Real.exp_le_exp.mpr
  linarith

/-- If each base block has size at least K and the blocks use at most N labels,
then their number is at most N/K. -/
theorem block_count_of_min_size {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (N K : ℕ)
    (hK : 0 < K) (hF : (↑F : Set (Finset V)).PairwiseDisjoint id)
    (hsize : ∀ A ∈ F, K ≤ A.card) (hN : (mergeUnion F).card ≤ N) :
    (F.card : ℝ) ≤ (N : ℝ)/(K : ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hK)).mpr
  have h : F.card*K ≤ N := by
    calc
      _ = ∑ _A ∈ F, K := by simp
      _ ≤ ∑ A ∈ F, A.card := Finset.sum_le_sum hsize
      _ = (mergeUnion F).card := (card_biUnion hF).symm
      _ ≤ _ := hN
  exact_mod_cast h

/-- Sectionwise probability bound integrates under an independent product law.
This is the actual conditioning argument: no assumption of independence
between a selected first-sample component and its first-sample witness. -/
theorem product_section_probability_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (E : Set (Ω×Ξ)) (hE : MeasurableSet E) {b : ℝ} (hb : 0 ≤ b)
    (hsection : ∀ x, ν.real (Prod.mk x ⁻¹' E) ≤ b) :
    (μ.prod ν).real E ≤ b := by
  rw [measureReal_def,Measure.prod_apply hE]
  apply ENNReal.toReal_le_of_le_ofReal hb
  calc
    _ ≤ ∫⁻ _x, ENNReal.ofReal b ∂μ := lintegral_mono fun x => by
      have h := ENNReal.ofReal_le_ofReal (hsection x)
      rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
      exact h
    _ = _ := by rw [lintegral_const,measure_univ,mul_one]

/-- Product-law section bounds outside a first-sample exceptional event.
Integrating over that event costs at most its probability. -/
theorem product_section_probability_le_except {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : Set Ω) (hA : MeasurableSet A) (E : Set (Ω×Ξ)) (hE : MeasurableSet E)
    {b : ℝ} (hb : 0 ≤ b) (hsection : ∀ x ∉ A, ν.real (Prod.mk x ⁻¹' E) ≤ b) :
    (μ.prod ν).real E ≤ μ.real A+b := by
  let B := A ×ˢ (Set.univ : Set Ξ)
  let Egood := E \ B
  have hB : MeasurableSet B := hA.prod MeasurableSet.univ
  have hEg : MeasurableSet Egood := hE.diff hB
  have hg : ∀ x, ν.real (Prod.mk x ⁻¹' Egood) ≤ b := by
    intro x
    by_cases hx : x ∈ A
    · have he : Prod.mk x ⁻¹' Egood = ∅ := by ext y; simp [Egood,B,hx]
      rw [he,measureReal_empty]; exact hb
    · refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (hsection x hx)
      exact fun y hy => hy.1
  have hsub : E ⊆ B∪Egood := by
    intro x hx
    by_cases hx' : x ∈ B
    · exact Or.inl hx'
    · exact Or.inr ⟨hx,hx'⟩
  have hBprob : (μ.prod ν).real B = μ.real A := by
    change (μ.prod ν).real (A ×ˢ (Set.univ : Set Ξ)) = μ.real A
    rw [measureReal_def,Measure.prod_prod,measure_univ,mul_one,measureReal_def]
  calc
    _ ≤ (μ.prod ν).real (B∪Egood) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ (μ.prod ν).real B+(μ.prod ν).real Egood := measureReal_union_le _ _
    _ ≤ _ := by rw [hBprob]; exact add_le_add (le_refl _) (product_section_probability_le μ ν Egood hEg hb hg)

/-- Independent sprinkling after an arbitrary finite first sample. The
first-sample base graph and connected blocks may be entirely adaptive.
The theorem charges its bad-event probability plus the uniform exponential
cut failure bound. -/
theorem independent_sprinkle_linear_tail {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Finite Ω] {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : unitInterval) (G0 : Ω → SimpleGraph (Fin n)) (F : Ω → Finset (Finset (Fin n)))
    (A : Set Ω) (m N : ℕ) (hm : 0 < m)
    {a ρ K β : ℝ} (ha : 0 ≤ a) (hρ : 0 ≤ ρ) (hK : 0 < K)
    (hpN : a ≤ (p : ℝ)*(N : ℝ)) (hmN : ρ*(N : ℝ) ≤ m)
    (hslack : Real.log 2/K ≤ a*ρ^2-β)
    (hF : ∀ ω ∉ A, (↑(F ω) : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hS : ∀ ω ∉ A, 3*m ≤ (mergeUnion (F ω)).card)
    (hconn : ∀ ω ∉ A, ∀ B ∈ F ω, ∀ x ∈ B, ∀ y ∈ B, (G0 ω).Reachable x y)
    (hcount : ∀ ω ∉ A, ((F ω).card : ℝ) ≤ (N : ℝ)/K) :
    (μ.prod (flagGraphLaw n p)).real {ωG | ∀ v ∈ mergeUnion (F ωG.1),
      (reachableLabels (G0 ωG.1⊔ωG.2) (mergeUnion (F ωG.1)) v).card<m} ≤
      μ.real A+Real.exp (-β*(N : ℝ)) := by
  refine product_section_probability_le_except μ (flagGraphLaw n p) A
    (Set.toFinite _).measurableSet _ (Set.toFinite _).measurableSet (Real.exp_nonneg _) ?_
  intro ω hω
  exact sprinkle_giant_linear_tail p (G0 ω) (F ω) m N hm (hF ω hω)
    (hS ω hω) (hconn ω hω) ha hρ hK hpN hmN (hcount ω hω) hslack


/-- The connected pieces of a base graph on selected labels whose sizes are
at least K. -/
def largeReachableBlocks (G : SimpleGraph V) (S : Finset V) (K : ℕ) : Finset (Finset V) :=
  (reachableBlocks G S).filter (fun B => K ≤ B.card)

theorem largeReachableBlocks_disjoint (G : SimpleGraph V) (S : Finset V) (K : ℕ) :
    (↑(largeReachableBlocks G S K) : Set (Finset V)).PairwiseDisjoint id := by
  intro A hA B hB hne
  exact reachableBlocks_disjoint G S (mem_filter.mp hA).1 (mem_filter.mp hB).1 hne

theorem largeReachableBlocks_conn (G : SimpleGraph V) (S : Finset V) (K : ℕ) :
    ∀ B ∈ largeReachableBlocks G S K, ∀ x ∈ B, ∀ y ∈ B, G.Reachable x y := by
  intro B hB x hx y hy
  obtain ⟨v,hv,rfl⟩ := mem_image.mp (mem_filter.mp hB).1
  exact ((mem_reachableLabels G S v x).mp hx).2.symm.trans ((mem_reachableLabels G S v y).mp hy).2

theorem largeReachableBlocks_union_subset (G : SimpleGraph V) (S : Finset V) (K : ℕ) :
    mergeUnion (largeReachableBlocks G S K) ⊆ S := by
  intro x hx
  obtain ⟨B,hB,hxB⟩ := mem_biUnion.mp hx
  have h := mem_biUnion.mpr ⟨B,(mem_filter.mp hB).1,hxB⟩
  have h' : x ∈ mergeUnion (reachableBlocks G S) := h
  rwa [reachableBlocks_cover] at h'

/-- Sprinkling directly from actual large base components. The second
sample is independent, and the selected base components are completely
arbitrary apart from their total mass and minimum size. -/
theorem sprinkle_large_components_linear_tail {n : ℕ} (p : unitInterval)
    (G0 : SimpleGraph (Fin n)) (S : Finset (Fin n)) (K m N : ℕ)
    (hK : 0 < K) (hm : 0 < m) (hSN : S.card ≤ N)
    (hMass : 3*m ≤ (mergeUnion (largeReachableBlocks G0 S K)).card)
    {a ρ β : ℝ} (ha : 0 ≤ a) (hρ : 0 ≤ ρ)
    (hpN : a ≤ (p : ℝ)*(N : ℝ)) (hmN : ρ*(N : ℝ) ≤ m)
    (hslack : Real.log 2/(K : ℝ) ≤ a*ρ^2-β) :
    (flagGraphLaw n p).real {G | ∀ v ∈ mergeUnion (largeReachableBlocks G0 S K),
      (reachableLabels (G0⊔G) (mergeUnion (largeReachableBlocks G0 S K)) v).card < m} ≤
      Real.exp (-β*(N : ℝ)) := by
  let F := largeReachableBlocks G0 S K
  have hF := largeReachableBlocks_disjoint G0 S K
  have hcount := block_count_of_min_size F N K hK hF
    (fun B hB => (mem_filter.mp hB).2)
    ((card_le_card (largeReachableBlocks_union_subset G0 S K)).trans hSN)
  exact sprinkle_giant_linear_tail p G0 F m N hm hF hMass
    (largeReachableBlocks_conn G0 S K) ha hρ (by exact_mod_cast hK) hpN hmN hcount hslack

/-- Asymptotic independent sprinkling: a negligible first-sample bad event,
a growing root-neighbor population N, and fixed positive exponential slack
give a negligible giant failure probability. -/
theorem independent_sprinkle_giant_failure_vanish {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSingletonClass (Ω n)] [∀ n, Finite (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (p : ℕ → unitInterval) (G0 : ∀ n, Ω n → SimpleGraph (Fin n))
    (F : ∀ n, Ω n → Finset (Finset (Fin n))) (A : ∀ n, Set (Ω n))
    (m N : ℕ → ℕ) {a ρ K β : ℝ} (ha : 0 ≤ a) (hρ : 0 ≤ ρ) (hK : 0 < K) (hβ : 0 < β)
    (hN : Tendsto (fun n => (N n : ℝ)) atTop atTop)
    (hA : Tendsto (fun n => (μ n).real (A n)) atTop (𝓝 0))
    (hm : ∀ᶠ n in atTop, 0 < m n)
    (hpN : ∀ᶠ n in atTop, a ≤ (p n : ℝ)*(N n : ℝ))
    (hmN : ∀ᶠ n in atTop, ρ*(N n : ℝ) ≤ m n)
    (hslack : Real.log 2/K ≤ a*ρ^2-β)
    (hF : ∀ᶠ n in atTop, ∀ ω ∉ A n, (↑(F n ω) : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hS : ∀ᶠ n in atTop, ∀ ω ∉ A n, 3*m n ≤ (mergeUnion (F n ω)).card)
    (hconn : ∀ᶠ n in atTop, ∀ ω ∉ A n, ∀ B ∈ F n ω, ∀ x ∈ B, ∀ y ∈ B, (G0 n ω).Reachable x y)
    (hcount : ∀ᶠ n in atTop, ∀ ω ∉ A n, ((F n ω).card : ℝ) ≤ (N n : ℝ)/K) :
    Tendsto (fun n => ((μ n).prod (flagGraphLaw n (p n))).real {ωG |
      ∀ v ∈ mergeUnion (F n ωG.1),
        (reachableLabels (G0 n ωG.1⊔ωG.2) (mergeUnion (F n ωG.1)) v).card<m n}) atTop (𝓝 0) := by
  have hExp : Tendsto (fun n => Real.exp (-β*(N n : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 β hβ).comp hN
    simpa only [Function.comp_def,Real.rpow_zero,one_mul] using h
  have hlim : Tendsto (fun n => (μ n).real (A n) + Real.exp (-β*(N n : ℝ))) atTop (𝓝 0) := by
    simpa using hA.add hExp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hm,hpN,hmN,hF,hS,hconn,hcount] with n hmn hpNn hmNn hFn hSn hconnn hcountn
  exact independent_sprinkle_linear_tail (μ n) (p n) (G0 n) (F n) (A n) (m n) (N n)
    hmn ha hρ hK hpNn hmNn hslack hFn hSn hconnn hcountn

end RandomThresholds
