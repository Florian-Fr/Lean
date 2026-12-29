module

public import TopComb.AntiVietorisRips.Basic
public import TopComb.Dimension.EpsilonMaps
public import TopComb.EquivariantHomotopy.HomotopyRepLie.ProductDimension
public import TopComb.MetricThickening.FewAtoms

@[expose] public section

/-!
# Compactness and dimension of anti-Vietoris–Rips metric thickenings

Let `X` be a metric space and `r > 0`. The laws of `AVR^m(X; r)` with at most `m` atoms are the
laws `Σᵢ wᵢ δ_{yᵢ}` for `m` points `yᵢ` with pairwise distances at least `r` and weights `w` in the
standard simplex (`TopComb.AntiVietorisRips.Params`). Two parameters with positive weights and the
same law differ by a permutation (`Params.exists_perm_of_law_eq`).

* `TopComb.AntiVietorisRips.pack X r`: the packing number, the largest number of points of `X` with
  pairwise distances at least `r`. A law of `AVR^m(X; r)` has at most `pack X r` atoms.
* `TopComb.AntiVietorisRips.Thickening.compactSpace_of_pos`: for a compact metric space `X` and `r > 0`
  the thickening `AVR^m(X; r)` is compact (Lemma 4.3 of arXiv:2503.08862).
* `TopComb.AntiVietorisRips.hasCoveringDimLE_of_params`: if the spaces of parameters have covering
  dimension at most `d`, so has `AVR^m(X; r)`. For this the thickening is written as a countable
  union of compact sets on which the parameters are determined by the law.
-/

noncomputable section

open Set Topology TopologicalSpace TopComb.FiniteProbability

namespace TopComb.AntiVietorisRips

variable {X : Type*} [MetricSpace X] {r : ℝ} {m : ℕ}

variable (X r) in
/-- The packing number `pack_X(r)`: the largest cardinality of a finite set of points with pairwise
distances at least `r` (`0` if there is no bound). -/
def pack : ℕ := sSup {k | ∃ T : Finset X, (∀ x ∈ T, ∀ y ∈ T, x ≠ y → r ≤ dist x y) ∧ T.card = k}

/-- For a compact space and `r > 0` the packing number bounds the cardinality of every `r`-packing.
-/
theorem card_le_pack [CompactSpace X] (hr : 0 < r) {T : Finset X}
    (hT : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → r ≤ dist x y) : T.card ≤ pack X r := by
  obtain ⟨k, hk⟩ := exists_colorable_farGraph (X := X) hr
  refine le_csSup ⟨k, ?_⟩ ⟨T, hT, rfl⟩
  rintro _ ⟨T, hT, rfl⟩
  exact SimpleGraph.IsClique.card_le_of_colorable (G := farGraph X r)
    (fun x hx y hy hxy => ⟨hxy, hT x hx y hy hxy⟩) hk

/-- The packing number is at most `k` if every `r`-packing has at most `k` points. -/
theorem pack_le {k : ℕ} (h : ∀ T : Finset X, (∀ x ∈ T, ∀ y ∈ T, x ≠ y → r ≤ dist x y) →
    T.card ≤ k) : pack X r ≤ k :=
  csSup_le' (by rintro _ ⟨T, hT, rfl⟩; exact h T hT)

theorem Thickening.card_support_le_pack [CompactSpace X] (hr : 0 < r) (μ : Thickening X r) :
    μ.1.weights.support.card ≤ pack X r :=
  card_le_pack hr μ.2.2

variable (X r m) in
/-- The parameters `(y, w)` of laws `Σᵢ wᵢ δ_{yᵢ}` with `m` atoms at pairwise distances at least
`r`. -/
def Params : Type _ := {p : (Fin m → X) × (Fin m → ℝ) //
  p.2 ∈ simplexWeights m ∧ ∀ i j, i ≠ j → r ≤ dist (p.1 i) (p.1 j)}

namespace Params

instance : MetricSpace (Params X r m) := inferInstanceAs (MetricSpace (Subtype _))

/-- The points. -/
def pt (p : Params X r m) : Fin m → X := p.1.1

/-- The weights. -/
def wt (p : Params X r m) : Fin m → ℝ := p.1.2

@[ext] theorem ext {p q : Params X r m} (h1 : p.pt = q.pt) (h2 : p.wt = q.wt) : p = q :=
  Subtype.ext (Prod.ext h1 h2)

theorem continuous_pt : Continuous (pt : Params X r m → Fin m → X) :=
  continuous_fst.comp continuous_subtype_val

theorem continuous_wt : Continuous (wt : Params X r m → Fin m → ℝ) :=
  continuous_snd.comp continuous_subtype_val

theorem wt_mem (p : Params X r m) : p.wt ∈ simplexWeights m := p.2.1

theorem wt_nonneg (p : Params X r m) (i : Fin m) : 0 ≤ p.wt i := p.2.1.1 i

theorem sum_wt (p : Params X r m) : ∑ i, p.wt i = 1 := p.2.1.2

theorem le_dist (p : Params X r m) {i j : Fin m} (h : i ≠ j) : r ≤ dist (p.pt i) (p.pt j) :=
  p.2.2 i j h

theorem injective_pt (hr : 0 < r) (p : Params X r m) : Function.Injective p.pt := fun i j h => by
  by_contra hne
  have := p.le_dist hne
  rw [h, dist_self] at this
  exact hr.not_ge this

theorem isClosed_params (X : Type*) [MetricSpace X] (r : ℝ) (m : ℕ) :
    IsClosed {p : (Fin m → X) × (Fin m → ℝ) |
      p.2 ∈ simplexWeights m ∧ ∀ i j, i ≠ j → r ≤ dist (p.1 i) (p.1 j)} := by
  have h1 : Continuous fun p : (Fin m → X) × (Fin m → ℝ) => p.2 := continuous_snd
  rw [Set.ofPred_and]
  refine ((isCompact_simplexWeights m).isClosed.preimage h1).inter ?_
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le continuous_const (by fun_prop)

instance [CompactSpace X] : CompactSpace (Params X r m) := by
  refine isCompact_iff_compactSpace.1 ((isCompact_univ.prod
    (isCompact_simplexWeights m)).of_isClosed_subset (isClosed_params X r m) fun p hp =>
      ⟨Set.mem_univ _, hp.1⟩)

/-- The law `Σᵢ wᵢ δ_{yᵢ}`. -/
def law (p : Params X r m) : Thickening X r := by
  refine ⟨simplexLaw p.pt p.wt p.wt_mem, FiniteProbability.support_nonempty _, ?_⟩
  intro x hx y hy hxy
  obtain ⟨i, rfl⟩ := support_simplexLaw_subset _ _ _ hx
  obtain ⟨j, rfl⟩ := support_simplexLaw_subset _ _ _ hy
  exact p.le_dist fun h => hxy (h ▸ rfl)

theorem weights_law_pt (hr : 0 < r) (p : Params X r m) (i : Fin m) :
    p.law.1.weights (p.pt i) = p.wt i := by
  change (simplexLaw p.pt p.wt p.wt_mem).weights (p.pt i) = _
  rw [weights_simplexLaw, Finsupp.mapDomain_apply_of_injective (p.injective_pt hr)]
  rfl

theorem weights_law_of_notMem (p : Params X r m) {x : X} (hx : x ∉ range p.pt) :
    p.law.1.weights x = 0 :=
  Finsupp.notMem_support_iff.1 fun h =>
    hx ((support_simplexLaw_subset _ _ p.wt_mem h).imp fun _ h => h)

theorem mem_support_law (hr : 0 < r) (p : Params X r m) {x : X} :
    x ∈ p.law.1.weights.support ↔ ∃ i, p.pt i = x ∧ p.wt i ≠ 0 := by
  constructor
  · intro h
    obtain ⟨i, rfl⟩ := support_simplexLaw_subset _ _ p.wt_mem h
    exact ⟨i, rfl, by rw [← p.weights_law_pt hr]; exact Finsupp.mem_support_iff.1 h⟩
  · rintro ⟨i, rfl, hi⟩
    rw [Finsupp.mem_support_iff, p.weights_law_pt hr]
    exact hi

/-- The law depends continuously on the parameters. -/
theorem continuous_law [CompactSpace X] : Continuous (law : Params X r m → Thickening X r) := by
  set D := Metric.diam (Set.univ : Set X)
  have hD (a b : X) : dist a b ≤ D :=
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ a) (Set.mem_univ b)
  let f : Params X r m → MetricThickening.simplexLawParams X D m := fun p =>
    ⟨p.1, p.wt_mem, fun _ _ => hD _ _⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  exact ((MetricThickening.isometry_toFiniteProbability.continuous.comp
    ((MetricThickening.continuous_simplexLawThick D m).comp hf)).congr fun p => rfl).subtype_mk _

/-- Every law with `m` atoms has parameters with `m` positive weights. -/
theorem exists_law_eq (μ : Thickening X r) :
    ∃ p : Params X r μ.1.weights.support.card, p.law = μ ∧ ∀ i, 0 < p.wt i := by
  classical
  set s := μ.1.weights.support
  let e : Fin s.card ≃ s := s.equivFin.symm
  let y : Fin s.card → X := fun i => (e i : X)
  let w : Fin s.card → ℝ := fun i => μ.1.weights (y i)
  have hy : Function.Injective y := fun i j h => e.injective (Subtype.ext h)
  have hw : w ∈ simplexWeights s.card := by
    refine ⟨fun i => μ.1.nonneg _, ?_⟩
    have htot := μ.1.total
    rw [Finsupp.sum, ← Finset.sum_coe_sort s] at htot
    rw [← htot]
    exact e.sum_comp (fun x => μ.1.weights x)
  refine ⟨⟨(y, w), hw, fun i j hij => μ.2.2 _ (e i).2 _ (e j).2 (hy.ne hij)⟩, ?_, fun i =>
    lt_of_le_of_ne (μ.1.nonneg _) (Ne.symm (Finsupp.mem_support_iff.1 (e i).2))⟩
  refine Subtype.ext (FiniteProbability.ext ?_)
  change (Finsupp.equivFunOnFinite.symm w).mapDomain y = μ.1.weights
  ext x
  by_cases hx : x ∈ s
  · obtain ⟨i, hi⟩ : ∃ i, y i = x := ⟨e.symm ⟨x, hx⟩, by simp [y]⟩
    rw [← hi, Finsupp.mapDomain_apply_of_injective hy]
    rfl
  · rw [Finsupp.mapDomain_of_notMem_range, Finsupp.notMem_support_iff.1 hx]
    rintro ⟨i, rfl⟩
    exact hx (e i).2

/-- Two parameters with the same law, the first one with positive weights, differ by a permutation
of the atoms. -/
theorem exists_perm_of_law_eq (hr : 0 < r) {p q : Params X r m} (hp : ∀ i, 0 < p.wt i)
    (h : p.law = q.law) :
    ∃ σ : Equiv.Perm (Fin m), (∀ i, p.pt i = q.pt (σ i)) ∧ ∀ i, p.wt i = q.wt (σ i) := by
  have h1 (i : Fin m) : ∃ j, q.pt j = p.pt i := by
    have h2 : p.pt i ∈ p.law.1.weights.support := (p.mem_support_law hr).2 ⟨i, rfl, (hp i).ne'⟩
    rw [h, q.mem_support_law hr] at h2
    exact h2.imp fun j hj => hj.1
  choose σ hσ using h1
  have hinj : Function.Injective σ := fun i j hij =>
    p.injective_pt hr (by rw [← hσ, ← hσ, hij])
  refine ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hinj), fun i => (hσ i).symm,
    fun i => ?_⟩
  change p.wt i = q.wt (σ i)
  rw [← p.weights_law_pt hr, ← q.weights_law_pt hr, h, hσ]

/-- The parameters in the order given by a permutation. -/
def perm (σ : Equiv.Perm (Fin m)) (p : Params X r m) : Params X r m :=
  ⟨(p.pt ∘ σ, p.wt ∘ σ), ⟨fun _ => p.wt_nonneg _, (Equiv.sum_comp σ p.wt).trans p.sum_wt⟩,
    fun _ _ hij => p.le_dist (σ.injective.ne hij)⟩

@[simp] theorem pt_perm (σ : Equiv.Perm (Fin m)) (p : Params X r m) (i : Fin m) :
    (perm σ p).pt i = p.pt (σ i) := rfl

@[simp] theorem wt_perm (σ : Equiv.Perm (Fin m)) (p : Params X r m) (i : Fin m) :
    (perm σ p).wt i = p.wt (σ i) := rfl

/-- The law does not depend on the order of the atoms. -/
@[simp] theorem law_perm (hr : 0 < r) (σ : Equiv.Perm (Fin m)) (p : Params X r m) :
    (perm σ p).law = p.law := by
  refine Subtype.ext (FiniteProbability.ext (Finsupp.ext fun x => ?_))
  by_cases hx : x ∈ range p.pt
  · obtain ⟨i, rfl⟩ := hx
    have h := (perm σ p).weights_law_pt hr (σ.symm i)
    rw [pt_perm, wt_perm, σ.apply_symm_apply] at h
    rw [h, p.weights_law_pt hr]
  · rw [p.weights_law_of_notMem hx, weights_law_of_notMem]
    rintro ⟨i, rfl⟩
    exact hx ⟨σ i, rfl⟩

theorem continuous_perm (σ : Equiv.Perm (Fin m)) :
    Continuous (perm σ : Params X r m → Params X r m) := by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · exact continuous_pi fun i => (continuous_apply (σ i)).comp continuous_pt
  · exact continuous_pi fun i => (continuous_apply (σ i)).comp continuous_wt

/-- The points of parameters with the same law and positive weights that lie in the same balls of
radius less than `r/2` agree. -/
theorem eq_of_law_eq (hr : 0 < r) {p q : Params X r m} {c : Fin m → X}
    (hp : ∀ i, 0 < p.wt i) (hpc : ∀ i, dist (p.pt i) (c i) < r / 2)
    (hqc : ∀ i, dist (q.pt i) (c i) < r / 2) (h : p.law = q.law) : p = q := by
  obtain ⟨σ, h1, h2⟩ := exists_perm_of_law_eq hr hp h
  have hσ (i) : σ i = i := by
    by_contra hne
    have h3 := q.le_dist hne
    rw [← h1] at h3
    linarith [dist_triangle_right (p.pt i) (q.pt i) (c i), hpc i, hqc i]
  refine Params.ext (funext fun i => ?_) (funext fun i => ?_)
  · rw [h1, hσ]
  · rw [h2, hσ]

end Params

/-- **Compactness**: for a compact metric space `X` and `r > 0` the metric thickening `AVR^m(X; r)`
is compact (Lemma 4.3 of arXiv:2503.08862). -/
theorem Thickening.compactSpace_of_pos [CompactSpace X] (hr : 0 < r) :
    CompactSpace (Thickening X r) := by
  refine ⟨?_⟩
  have h : (univ : Set (Thickening X r)) =
      ⋃ m ∈ Finset.range (pack X r + 1), range (Params.law : Params X r m → Thickening X r) := by
    refine (eq_univ_of_forall fun μ => ?_).symm
    obtain ⟨p, hp, -⟩ := Params.exists_law_eq μ
    exact mem_iUnion₂.2 ⟨_, Finset.mem_range.2 (Nat.lt_succ_of_le (card_support_le_pack hr μ)),
      p, hp⟩
  rw [h]
  exact (Finset.range _).isCompact_biUnion fun m _ => isCompact_range Params.continuous_law

/-- **Dimension from parameters.** Let `X` be a compact metric space and `r > 0`. If the spaces of
parameters of the laws with `m` atoms, `1 ≤ m ≤ pack X r`, have covering dimension at most `d`, then
`AVR^m(X; r)` has covering dimension at most `d`. -/
theorem hasCoveringDimLE_of_params [CompactSpace X] (hr : 0 < r) {d : ℕ}
    (h : ∀ m, 1 ≤ m → m ≤ pack X r → HasCoveringDimLE (Params X r m) d) :
    HasCoveringDimLE (Thickening X r) d := by
  classical
  have := Thickening.compactSpace_of_pos (X := X) hr
  obtain ⟨T, -, hTf, hT⟩ := (isCompact_univ (X := X)).finite_cover_balls
    (show 0 < r / 4 by positivity)
  have := hTf.fintype
  -- on the parameters with points near `c` and weights at least `1 / (j + 1)` the law is injective
  let K (a : (m : Fin (pack X r + 1)) × (Fin m → T) × ℕ) : Set (Params X r a.1) :=
    {p | (∀ i, dist (p.pt i) (a.2.1 i) ≤ r / 4) ∧ ∀ i, 1 / ((a.2.2 : ℝ) + 1) ≤ p.wt i}
  have hKc (a) : IsClosed (K a) := by
    simp only [K, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun i => isClosed_le ?_ continuous_const).inter
      (isClosed_iInter fun i => isClosed_le continuous_const ?_)
    · exact ((continuous_apply i).comp Params.continuous_pt).dist continuous_const
    · exact (continuous_apply i).comp Params.continuous_wt
  have hKi (a) : InjOn Params.law (K a) := fun p hp q hq hpq =>
    Params.eq_of_law_eq hr (c := fun i => a.2.1 i)
      (fun i => lt_of_lt_of_le (by positivity) (hp.2 i))
      (fun i => (hp.1 i).trans_lt (by linarith)) (fun i => (hq.1 i).trans_lt (by linarith)) hpq
  refine hasCoveringDimLE_of_countable_isClosed_cover (F := fun a => Params.law '' K a)
    (fun a => ((hKc a).isCompact.image Params.continuous_law).isClosed)
    (eq_univ_of_forall fun μ => ?_) fun a => ?_
  · obtain ⟨p, hp, hpos⟩ := Params.exists_law_eq μ
    have h1 (i) : ∃ t : T, dist (p.pt i) t ≤ r / 4 := by
      obtain ⟨t, ht, h⟩ := mem_iUnion₂.1 (hT (mem_univ (p.pt i)))
      exact ⟨⟨t, ht⟩, (Metric.mem_ball.1 h).le⟩
    choose c hc using h1
    have h2 (i) : ∃ j : ℕ, 1 / ((j : ℝ) + 1) < p.wt i := exists_nat_one_div_lt (hpos i)
    choose j hj using h2
    refine mem_iUnion.2 ⟨⟨⟨_, Nat.lt_succ_of_le (Thickening.card_support_le_pack hr μ)⟩, c,
      Finset.univ.sup j⟩, p, ⟨hc, fun i => le_trans ?_ (hj i).le⟩, hp⟩
    have h3 : (j i : ℝ) ≤ (Finset.univ.sup j : ℕ) :=
      Nat.cast_le.2 (Finset.le_sup (f := j) (Finset.mem_univ i))
    exact one_div_le_one_div_of_le (by positivity) (by simpa using h3)
  · obtain ⟨⟨m, hm⟩, c, j⟩ := a
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · have : IsEmpty (Params X r 0) := ⟨fun p => by simpa using p.sum_wt⟩
      have : IsEmpty (Params.law '' K ⟨⟨0, hm⟩, c, j⟩) :=
        ⟨fun x => x.2.elim fun p _ => isEmptyElim p⟩
      exact hasCoveringDimLT_of_isEmpty (X := _) (d + 1)
    · have : CompactSpace (K ⟨⟨m, hm⟩, c, j⟩) := isCompact_iff_compactSpace.1 (hKc _).isCompact
      let f : K ⟨⟨m, hm⟩, c, j⟩ → Params.law '' K ⟨⟨m, hm⟩, c, j⟩ := fun p =>
        ⟨p.1.law, p.1, p.2, rfl⟩
      have hf : Continuous f :=
        (Params.continuous_law.comp continuous_subtype_val).subtype_mk _
      have hb : Function.Bijective f := by
        refine ⟨fun p q hpq => Subtype.ext (hKi _ p.2 q.2 (congrArg Subtype.val hpq)), ?_⟩
        rintro ⟨_, p, hp, rfl⟩
        exact ⟨⟨p, hp⟩, rfl⟩
      let e := hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb)
      exact e.symm.isEmbedding.hasCoveringDimLE
        (IsEmbedding.hasCoveringDimLE .subtypeVal (h m hm0 (Nat.lt_succ_iff.1 hm)))

end TopComb.AntiVietorisRips
