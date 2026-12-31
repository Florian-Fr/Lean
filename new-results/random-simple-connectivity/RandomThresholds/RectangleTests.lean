import RandomThresholds.BlockLowerTail

/-! # Actual finite-table tests of cross-label inconsistency -/

set_option autoImplicit false
noncomputable section
open Finset MeasureTheory ProbabilityTheory SimpleGraph Filter Topology
open scoped BigOperators Classical
namespace RandomThresholds

/-- Tables and total cross-edge label maps, with a fixed default label
outside the observed edge list. We deliberately count every table,
not merely group multiplication tables. -/
def supportedTableLabels {n q : ℕ} (A : Finset (Sym2 (Fin n))) (zero : Fin q) :
    Finset ((Fin q → Fin q → Fin q) × (Sym2 (Fin n) → Fin q)) :=
  univ.filter fun z => ∀ e ∉ A, z.2 e = zero

theorem supportedTableLabels_count {n q : ℕ} (A : Finset (Sym2 (Fin n))) (zero : Fin q) :
    (supportedTableLabels A zero).card ≤ q^(q*q+A.card) := by
  let F := supportedTableLabels A zero
  let f : (Fin q → Fin q → Fin q) × (Sym2 (Fin n) → Fin q) →
      (Fin q → Fin q → Fin q) × (↑A → Fin q) := fun x => (x.1,fun e => x.2 e)
  have hin : Set.InjOn f ↑F := by
    intro x hx y hy h
    apply Prod.ext
    · exact congrArg (fun x : (Fin q → Fin q → Fin q) × (↑A → Fin q) => x.1) h
    · funext e
      by_cases he : e ∈ A
      · exact congrFun (congrArg Prod.snd h) ⟨e,he⟩
      · rw [(mem_filter.mp hx).2 e he,(mem_filter.mp hy).2 e he]
  have h := card_le_univ (F.image f)
  rw [card_image_of_injOn hin] at h
  calc
    _ ≤ Fintype.card ((Fin q → Fin q → Fin q) × (↑A → Fin q)) := h
    _ = _ := by simp [Fintype.card_prod,pow_add,pow_mul]

/-- The actual unordered inconsistent column-edge tests. Each witness
uses four observed cross edges; we do not require the table to be a
group operation. -/
def inconsistentEdgeTests {n q : ℕ} (R B : Finset (Fin n))
    (A : Finset (Sym2 (Fin n))) (op : Fin q → Fin q → Fin q)
    (label : Sym2 (Fin n) → Fin q) : Finset (Sym2 (Fin n)) :=
  ((B.product B).filter fun xy => xy.1 ≠ xy.2 ∧
    ∃ z ∈ R, ∃ w ∈ R,
      s(z,xy.1) ∈ A ∧ s(z,xy.2) ∈ A ∧ s(w,xy.1) ∈ A ∧ s(w,xy.2) ∈ A ∧
      op (label s(z,xy.1)) (label s(z,xy.2)) ≠
      op (label s(w,xy.1)) (label s(w,xy.2))).image (fun xy => s(xy.1,xy.2))

theorem inconsistentEdgeTests_notDiag {n q : ℕ} (R B : Finset (Fin n))
    (A : Finset (Sym2 (Fin n))) (op : Fin q → Fin q → Fin q)
    (label : Sym2 (Fin n) → Fin q) :
    ∀ e ∈ inconsistentEdgeTests R B A op label, ¬ e.IsDiag := by
  intro e he
  obtain ⟨xy,hxy,rfl⟩ := mem_image.mp he
  exact fun h => (mem_filter.mp hxy).2.1 (Sym2.mk_isDiag_iff.mp h)

/-- Actual inconsistent tests are wholly in the column population,
and therefore disjoint from the exposed cross-edge set. -/
theorem inconsistentEdgeTests_disjointCross {n q : ℕ} (R B : Finset (Fin n))
    (hd : Disjoint R B) (A : Finset (Sym2 (Fin n))) (op : Fin q → Fin q → Fin q)
    (label : Sym2 (Fin n) → Fin q) :
    Disjoint (crossingPairs R B) (inconsistentEdgeTests R B A op label) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨xy,hxy,rfl⟩ := mem_image.mp he
  obtain ⟨uv,huv,h⟩ := mem_image.mp hf
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp huv).1
  rcases Sym2.eq_iff.mp h with h | h
  · exact (Finset.disjoint_left.mp hd hx) (h.1 ▸ hu)
  · exact (Finset.disjoint_left.mp hd hx) (h.2 ▸ hv)

/-- Actual candidate family of arbitrary finite tables and labels with at
least K inconsistent column edge tests, provided the exposed graph has
at most M cross edges. -/
def largeInconsistentCandidates {n q : ℕ} (R B : Finset (Fin n)) (zero : Fin q)
    (A : Finset (Sym2 (Fin n))) (M K : ℕ) :
    Finset ((Fin q → Fin q → Fin q) × (Sym2 (Fin n) → Fin q)) :=
  if A.card ≤ M then (supportedTableLabels A zero).filter
    (fun z => K ≤ (inconsistentEdgeTests R B A z.1 z.2).card) else ∅

theorem largeInconsistentCandidates_count {n q : ℕ} (R B : Finset (Fin n)) (zero : Fin q)
    (A : Finset (Sym2 (Fin n))) (M K : ℕ) :
    (largeInconsistentCandidates R B zero A M K).card ≤ q^(q*q+M) := by
  unfold largeInconsistentCandidates
  split_ifs with h
  · exact (card_le_card (filter_subset _ _)).trans ((supportedTableLabels_count A zero).trans
      (Nat.pow_le_pow_right (Nat.zero_lt_of_lt zero.isLt) (by omega)))
  · simp

/-- Simultaneously test all finite relative-operation tables and cross-label
assignments. Probabilities are exact conditional on the observed cross set,
then union-bounded over the resulting finite family. -/
theorem finite_table_consistency_probability {n q : ℕ} (p : unitInterval)
    (R B : Finset (Fin n)) (hd : Disjoint R B) (zero : Fin q) (M K : ℕ) :
    (flagGraphLaw n p).real {G |
      ∃ z ∈ largeInconsistentCandidates R B zero (observedEdges (crossingPairs R B) G) M K,
        ∀ e ∈ inconsistentEdgeTests R B (observedEdges (crossingPairs R B) G) z.1 z.2,
          e ∉ G.edgeSet} ≤ (q:ℝ)^(q*q+M)*Real.exp (-(p:ℝ)*K) := by
  have h := observedEdges_adaptive_absence_bound p (crossingPairs R B)
    (fun A => largeInconsistentCandidates R B zero A M K)
    (fun A z => inconsistentEdgeTests R B A z.1 z.2) (q^(q*q+M)) K
    (crossingPairs_not_diag R B hd)
    (fun A _ => largeInconsistentCandidates_count R B zero A M K)
    (fun A _ z _ => inconsistentEdgeTests_notDiag R B A z.1 z.2)
    (fun A _ z _ => inconsistentEdgeTests_disjointCross R B hd A z.1 z.2)
    (fun A _ z hz => by
      unfold largeInconsistentCandidates at hz
      split_ifs at hz with h
      · exact (mem_filter.mp hz).2
      · simp at hz)
  exact_mod_cast h

/-- Choose the orientation of observed rectangular labels from the row
population to the column population. All other pairs get a default label. -/
def rectangleLabel {n q : ℕ} (R B : Finset (Fin n)) (A : Finset (Sym2 (Fin n)))
    (zero : Fin q) (a : Fin n → Fin n → Fin q) : Sym2 (Fin n) → Fin q :=
  Sym2.lift ⟨fun x y => if s(x,y) ∈ A then
    if x ∈ R ∧ y ∈ B ∧ ¬ (y ∈ R ∧ x ∈ B) then a x y else
    if y ∈ R ∧ x ∈ B ∧ ¬ (x ∈ R ∧ y ∈ B) then a y x else zero
    else zero, by
      intro x y
      dsimp only
      rw [show s(y,x) = s(x,y) from Sym2.eq_swap]
      split_ifs <;> tauto⟩

theorem rectangleLabel_default {n q : ℕ} (R B : Finset (Fin n))
    (A : Finset (Sym2 (Fin n))) (zero : Fin q) (a : Fin n → Fin n → Fin q)
    (e : Sym2 (Fin n)) (he : e ∉ A) : rectangleLabel R B A zero a e = zero := by
  induction e using Sym2.inductionOn with
  | hf x y => simp [rectangleLabel,Sym2.lift_mk,he]

theorem rectangleLabel_cross {n q : ℕ} (R B : Finset (Fin n))
    (A : Finset (Sym2 (Fin n))) (zero : Fin q) (a : Fin n → Fin n → Fin q)
    (hd : Disjoint R B) (z x : Fin n) (hz : z ∈ R) (hx : x ∈ B) (he : s(z,x) ∈ A) :
    rectangleLabel R B A zero a s(z,x) = a z x := by
  have hn : ¬ (x ∈ R ∧ z ∈ B) := fun h => (Finset.disjoint_left.mp hd hz) h.2
  simp [rectangleLabel,Sym2.lift_mk,he,hz,hx,hn]

/-- A flat nonabelian transition function on the actual graph cannot
have a present inconsistent edge. Encoded by any finite alphabet and
a left-relative operation, this does not require enumerating valid groups. -/
theorem flat_rectangle_avoids_tests {n q : ℕ} {Γ : Type*} [Group Γ]
    (G : SimpleGraph (Fin n)) (R B : Finset (Fin n)) (hd : Disjoint R B)
    (a : Fin n → Fin n → Γ) (enc : Γ ↪ Fin q) (dec : Fin q → Γ)
    (hdec : ∀ g, dec (enc g) = g) (zero : Fin q)
    (hflat : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z →
      a x y*a y z = a x z) :
    ∀ e ∈ inconsistentEdgeTests R B (observedEdges (crossingPairs R B) G)
      (fun x y => enc ((dec x)⁻¹*dec y))
      (rectangleLabel R B (observedEdges (crossingPairs R B) G) zero (fun z x => enc (a z x))),
        e ∉ G.edgeSet := by
  intro e he heG
  obtain ⟨xy,hxy,rfl⟩ := mem_image.mp he
  obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hxy).1
  obtain ⟨_,z,hz,w,hw,hzx,hzy,hwx,hwy,hn⟩ := (mem_filter.mp hxy).2
  rw [rectangleLabel_cross R B _ zero _ hd z xy.1 hz hx hzx,
    rectangleLabel_cross R B _ zero _ hd z xy.2 hz hy hzy,
    rectangleLabel_cross R B _ zero _ hd w xy.1 hw hx hwx,
    rectangleLabel_cross R B _ zero _ hd w xy.2 hw hy hwy,
    ] at hn
  simp only [hdec] at hn
  have hadj (u v : Fin n) (h : s(u,v) ∈ observedEdges (crossingPairs R B) G) :
      G.Adj u v := (mem_edgeSet G).mp ((mem_filter.mp h).2)
  have h1 := hflat z xy.1 xy.2 (hadj _ _ hzx) ((mem_edgeSet G).mp heG) (hadj _ _ hzy)
  have h2 := hflat w xy.1 xy.2 (hadj _ _ hwx) ((mem_edgeSet G).mp heG) (hadj _ _ hwy)
  apply hn
  congr 1
  rw [← h1,← h2]
  group

/-- Every finite group cochain with a large inconsistent edge set is
among the counted candidates, for any embedding of its alphabet into Fin q. -/
theorem flat_rectangle_large_mem {n q : ℕ} {Γ : Type*} [Group Γ]
    (G : SimpleGraph (Fin n)) (R B : Finset (Fin n)) (_hd : Disjoint R B)
    (a : Fin n → Fin n → Γ) (enc : Γ ↪ Fin q) (dec : Fin q → Γ)
    (_hdec : ∀ g, dec (enc g) = g) (zero : Fin q)
    (M K : ℕ) (hM : (observedEdges (crossingPairs R B) G).card ≤ M)
    (hK : K ≤ (inconsistentEdgeTests R B (observedEdges (crossingPairs R B) G)
      (fun x y => enc ((dec x)⁻¹*dec y))
      (rectangleLabel R B (observedEdges (crossingPairs R B) G) zero (fun z x => enc (a z x)))).card) :
    ((fun x y => enc ((dec x)⁻¹*dec y)),
      rectangleLabel R B (observedEdges (crossingPairs R B) G) zero (fun z x => enc (a z x))) ∈
      largeInconsistentCandidates R B zero (observedEdges (crossingPairs R B) G) M K := by
  unfold largeInconsistentCandidates
  simp only [hM,ite_true]
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun e he =>
    rectangleLabel_default R B _ zero _ e he⟩,hK⟩

/-- Actual adjacency is equivalent to presence in the exposed rectangle
for endpoints in the respective parts. -/
theorem mem_observedCross_iff {n : ℕ} (G : SimpleGraph (Fin n))
    (R B : Finset (Fin n)) (z x : Fin n) (hz : z ∈ R) (hx : x ∈ B) :
    s(z,x) ∈ observedEdges (crossingPairs R B) G ↔ G.Adj z x := by
  simp only [observedEdges,mem_filter,mem_edgeSet]
  exact ⟨And.right,fun h => ⟨mem_image.mpr ⟨(z,x),mem_product.mpr ⟨hz,hx⟩,rfl⟩,h⟩⟩

/-- Every unordered column edge test has a canonical population of common
rows, retaining both actual endpoint labels. -/
def commonRowsForEdge {n : ℕ} (R : Finset (Fin n)) (G : SimpleGraph (Fin n))
    (e : Sym2 (Fin n)) : Finset (Fin n) :=
  R.filter fun z => ∀ x ∈ e.toFinset, G.Adj z x

/-- Rectangle violation count is controlled by the number of inconsistent
unordered column edges and the uniform common-row cap D. The orientation
bit is explicitly retained when injecting each violation. -/
theorem rectangleViolations_inconsistent_bound {n q : ℕ} {Γ : Type*} [Group Γ]
    (G : SimpleGraph (Fin n)) (R B : Finset (Fin n)) (hd : Disjoint R B)
    (a : Fin n → Fin n → Γ) (enc : Γ ↪ Fin q) (dec : Fin q → Γ)
    (hdec : ∀ g, dec (enc g) = g) (zero : Fin q) (D : ℕ)
    (hD : ∀ e ∈ inconsistentEdgeTests R B (observedEdges (crossingPairs R B) G)
      (fun x y => enc ((dec x)⁻¹*dec y))
      (rectangleLabel R B (observedEdges (crossingPairs R B) G) zero (fun z x => enc (a z x))),
        (commonRowsForEdge R G e).card ≤ D) :
    rectangleViolations R B G.Adj a ≤ 2*D^2*
      (inconsistentEdgeTests R B (observedEdges (crossingPairs R B) G)
        (fun x y => enc ((dec x)⁻¹*dec y))
        (rectangleLabel R B (observedEdges (crossingPairs R B) G) zero (fun z x => enc (a z x)))).card := by
  let A := observedEdges (crossingPairs R B) G
  let op := fun x y => enc ((dec x)⁻¹*dec y)
  let labels := rectangleLabel R B A zero (fun z x => enc (a z x))
  let T := inconsistentEdgeTests R B A op labels
  let V := (R.product R).sigma fun zw =>
    labelDisagreements (commonColumns B G.Adj zw.1 zw.2) (rowRelative a zw.1 zw.2)
  let H := T.sigma fun e => (univ : Finset Bool).product
    ((commonRowsForEdge R G e).product (commonRowsForEdge R G e))
  let f : Sigma (fun _ : Fin n×Fin n => Fin n×Fin n) →
      Sigma (fun _ : Sym2 (Fin n) => Bool × (Fin n×Fin n)) :=
    fun ⟨⟨z,w⟩,x,y⟩ => ⟨s(x,y),decide (x<y),z,w⟩
  have hsub : V.image f ⊆ H := by
    intro c hc
    obtain ⟨⟨⟨z,w⟩,x,y⟩,hv,rfl⟩ := mem_image.mp hc
    obtain ⟨hR,hW⟩ := mem_sigma.mp hv
    obtain ⟨hz,hw⟩ := mem_product.mp hR
    obtain ⟨hxy,hneq⟩ := mem_filter.mp hW
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨hxB,hzx,hwx⟩ := mem_filter.mp hx
    obtain ⟨hyB,hzy,hwy⟩ := mem_filter.mp hy
    have hxyne : x ≠ y := fun h => hneq (by rw [h])
    have hzxA := (mem_observedCross_iff G R B z x hz hxB).mpr hzx
    have hwxA := (mem_observedCross_iff G R B w x hw hxB).mpr hwx
    have hzyA := (mem_observedCross_iff G R B z y hz hyB).mpr hzy
    have hwyA := (mem_observedCross_iff G R B w y hw hyB).mpr hwy
    have hbad : op (labels s(z,x)) (labels s(z,y)) ≠ op (labels s(w,x)) (labels s(w,y)) := by
      change enc ((dec (rectangleLabel R B A zero (fun z x => enc (a z x)) s(z,x)))⁻¹*
        dec (rectangleLabel R B A zero (fun z x => enc (a z x)) s(z,y))) ≠ _
      have hh : (a z x)⁻¹*a z y ≠ (a w x)⁻¹*a w y := (not_congr (rectangle_consistency_iff a z w x y)).mp hneq
      simpa [op,labels,rectangleLabel_cross R B A zero _ hd z x hz hxB hzxA,
        rectangleLabel_cross R B A zero _ hd z y hz hyB hzyA,
        rectangleLabel_cross R B A zero _ hd w x hw hxB hwxA,
        rectangleLabel_cross R B A zero _ hd w y hw hyB hwyA,hdec] using
          (fun h => hh (enc.injective h) : enc ((a z x)⁻¹*a z y) ≠ enc ((a w x)⁻¹*a w y))
    have ht : s(x,y) ∈ T := mem_image.mpr ⟨(x,y),mem_filter.mpr
      ⟨mem_product.mpr ⟨hxB,hyB⟩,hxyne,z,hz,w,hw,hzxA,hzyA,hwxA,hwyA,hbad⟩,rfl⟩
    have hzC : z ∈ commonRowsForEdge R G s(x,y) := by
      simp [commonRowsForEdge,Sym2.toFinset_mk_eq,hz,hzx,hzy]
    have hwC : w ∈ commonRowsForEdge R G s(x,y) := by
      simp [commonRowsForEdge,Sym2.toFinset_mk_eq,hw,hwx,hwy]
    exact mem_sigma.mpr ⟨ht,mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨hzC,hwC⟩⟩⟩
  have hin : Set.InjOn f ↑V := by
    rintro ⟨⟨z,w⟩,x,y⟩ hv ⟨⟨z',w'⟩,x',y'⟩ hv' h
    have he := congrArg Sigma.fst h
    have hrest : (decide (x<y),z,w) = (decide (x'<y'),z',w') := by
      exact congrArg (fun x : Sigma (fun _ : Sym2 (Fin n) => Bool × (Fin n×Fin n)) => x.2) h
    simp only [Prod.mk.injEq] at hrest
    rcases hrest with ⟨hb,rfl,rfl⟩
    rcases Sym2.eq_iff.mp he with hs | hs
    · rcases hs with ⟨rfl,rfl⟩; rfl
    · have hxy : x ≠ y := by
        intro he
        exact (mem_filter.mp (mem_sigma.mp hv).2).2 (by rw [he])
      have hbit : decide (x<y) = decide (y<x) := by simpa [← hs.1,← hs.2] using hb
      exfalso
      rcases lt_or_gt_of_ne hxy with hl | hl
      · simp [hl,not_lt_of_gt hl] at hbit
      · simp [hl,not_lt_of_gt hl] at hbit
  have hcard := card_le_card hsub
  rw [card_image_of_injOn hin] at hcard
  have hV : V.card = rectangleViolations R B G.Adj a := card_sigma _ _
  rw [hV] at hcard
  refine hcard.trans ?_
  change (T.sigma _).card ≤ _
  rw [card_sigma]
  calc
    _ ≤ ∑ _e ∈ T, 2*D^2 := by
      apply sum_le_sum
      intro e he
      rw [product_eq_sprod,card_product,card_univ,product_eq_sprod,card_product]
      have h := hD e he
      simpa [pow_two] using Nat.mul_le_mul_left 2 (Nat.mul_le_mul h h)
    _ = _ := by change ∑ _e ∈ T, 2*D^2 = 2*D^2*T.card; simp [mul_comm]

/-- Gauge change of all vertex-to-vertex labels preserves triangle
flatness, in an arbitrary group. -/
theorem gauge_preserves_flat {V Γ : Type*} [Group Γ] (G : SimpleGraph V)
    (a : V → V → Γ) (g : V → Γ)
    (hflat : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z →
      a x y*a y z = a x z) :
    ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z →
      gaugeCross a g g x y * gaugeCross a g g y z = gaugeCross a g g x z := by
  intro x y z hxy hyz hxz
  unfold gaugeCross
  calc
    _ = (g x)⁻¹*(a x y*a y z)*g z := by group
    _ = _ := by rw [hflat x y z hxy hyz hxz]

/-- Ordered nonidentity edges wholly within the column population. -/
def badColumnEdges {n : ℕ} {Γ : Type*} [Group Γ]
    (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) (a : Fin n → Fin n → Γ) :
    Finset (Fin n×Fin n) := (B.product B).filter fun xy => G.Adj xy.1 xy.2 ∧ a xy.1 xy.2 ≠ 1

/-- A completed rectangle (every column pair has a common row) turns a
small bad-cross-edge count into a small bad-column-edge count, uniformly
over all actual flat cochains. -/
theorem badColumnEdges_bound {n : ℕ} {Γ : Type*} [Group Γ]
    (G : SimpleGraph (Fin n)) (R B : Finset (Fin n)) (_hd : Disjoint R B)
    (a : Fin n → Fin n → Γ) (U : ℕ)
    (hflat : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z →
      a x y*a y z = a x z)
    (hcommon : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → (commonRowsForEdge R G s(x,y)).Nonempty)
    (hU : ∀ z ∈ R, ∀ x ∈ B, (commonNeighborLabels G z x).card ≤ U) :
    (badColumnEdges G B a).card ≤ 2*U*(badCrossEdges R B G.Adj a).card := by
  let F := badColumnEdges G B a
  let D := badCrossEdges R B G.Adj a
  let H := D.sigma fun zx => (univ : Finset Bool).product (commonNeighborLabels G zx.1 zx.2)
  have hW (t : {xy // xy ∈ F}) : (commonRowsForEdge R G s(t.val.1,t.val.2)).Nonempty := by
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp t.property).1
    exact hcommon _ hx _ hy (mem_filter.mp t.property).2.1.ne
  let row (t : {xy // xy ∈ F}) : Fin n := Classical.choose (hW t)
  have hrow (t : {xy // xy ∈ F}) : row t ∈ R ∧ G.Adj (row t) t.val.1 ∧ G.Adj (row t) t.val.2 := by
    have h := Classical.choose_spec (hW t)
    simpa [row,commonRowsForEdge,Sym2.toFinset_mk_eq] using h
  let f : {xy // xy ∈ F} → Sigma (fun _ : Fin n×Fin n => Bool×Fin n) := fun t =>
    if a (row t) t.val.1 ≠ 1 then ⟨(row t,t.val.1),false,t.val.2⟩
    else ⟨(row t,t.val.2),true,t.val.1⟩
  have hsub : F.attach.image f ⊆ H := by
    intro p hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp t.property).1
    obtain ⟨hxy,hbad⟩ := (mem_filter.mp t.property).2
    obtain ⟨hz,hzx,hzy⟩ := hrow t
    change (if a (row t) t.val.1 ≠ 1 then ⟨(row t,t.val.1),(false,t.val.2)⟩
      else ⟨(row t,t.val.2),(true,t.val.1)⟩) ∈ H
    split_ifs with h
    · exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hz,hx⟩,hzx,h⟩,
        mem_product.mpr ⟨mem_univ _,(mem_commonNeighborLabels G _ _ _).mpr ⟨hzy,hxy⟩⟩⟩
    · have hb : a (row t) t.val.2 ≠ 1 := by
        intro hh
        apply hbad
        have hC := hflat _ _ _ hzx hxy hzy
        rw [not_ne_iff.mp h,one_mul,hh] at hC
        exact hC
      exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hz,hy⟩,hzy,hb⟩,
        mem_product.mpr ⟨mem_univ _,(mem_commonNeighborLabels G _ _ _).mpr ⟨hzx,hxy.symm⟩⟩⟩
  let inv : Sigma (fun _ : Fin n×Fin n => Bool×Fin n) → Fin n×Fin n :=
    fun ⟨zx,b,y⟩ => if b then (y,zx.2) else (zx.2,y)
  have hinv : ∀ t : {xy // xy ∈ F}, inv (f t) = t.val := by
    intro t
    dsimp [f]
    split_ifs <;> simp [inv]
  have hin : Set.InjOn f ↑F.attach := fun x _ y _ he => Subtype.ext (by rw [← hinv x,← hinv y,he])
  have hcard := card_le_card hsub
  rw [card_image_of_injOn hin,card_attach] at hcard
  refine hcard.trans ?_
  change (D.sigma _).card ≤ _
  rw [card_sigma]
  calc
    _ ≤ ∑ _t ∈ D, 2*U := by
      apply sum_le_sum
      intro zx hzx
      obtain ⟨hz,hx⟩ := mem_product.mp (mem_filter.mp hzx).1
      rw [product_eq_sprod,card_product,card_univ]
      exact Nat.mul_le_mul_left _ (hU _ hz _ hx)
    _ = _ := by simp [D,mul_comm]

/-- Extend the repaired row and column gauges to the whole vertex set. -/
def extendRectangleGauge {n : ℕ} {Γ : Type*} [Group Γ]
    (R : Finset (Fin n)) (r c : Fin n → Γ) (x : Fin n) : Γ :=
  if x ∈ R then r x else c x

theorem extended_gauge_cross {n : ℕ} {Γ : Type*} [Group Γ]
    (R B : Finset (Fin n)) (hd : Disjoint R B)
    (a : Fin n → Fin n → Γ) (r c : Fin n → Γ) (cross : Fin n → Fin n → Prop) :
    badCrossEdges R B cross (gaugeCross a r c) =
    badCrossEdges R B cross
      (gaugeCross a (extendRectangleGauge R r c) (extendRectangleGauge R r c)) := by
  ext xy
  simp only [badCrossEdges,mem_filter]
  constructor <;> rintro ⟨hmem,hcross,hbad⟩
  · obtain ⟨hz,hx⟩ := mem_product.mp hmem
    have hn : xy.2 ∉ R := fun h => (Finset.disjoint_left.mp hd h) hx
    exact ⟨hmem,hcross,by simpa [extendRectangleGauge,gaugeCross,hz,hn] using hbad⟩
  · obtain ⟨hz,hx⟩ := mem_product.mp hmem
    have hn : xy.2 ∉ R := fun h => (Finset.disjoint_left.mp hd h) hx
    exact ⟨hmem,hcross,by simpa [extendRectangleGauge,gaugeCross,hz,hn] using hbad⟩

/-- The actual row-touching ordered graph pairs consist of two orientation
choices, a row, and an actual neighbor. -/
def rowTouchingPairs {n : ℕ} (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) :
    Finset (Fin n×Fin n) := (univ : Finset (Fin n×Fin n)).filter fun xy =>
      G.Adj xy.1 xy.2 ∧ (xy.1 ∈ R ∨ xy.2 ∈ R)

theorem rowTouchingPairs_count {n : ℕ} (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) (D : ℕ)
    (hD : ∀ z ∈ R, (neighborLabels G z).card ≤ D) :
    (rowTouchingPairs G R).card ≤ 2*R.card*D := by
  let H := R.sigma fun z => (univ : Finset Bool).product (neighborLabels G z)
  let F := rowTouchingPairs G R
  let f : Fin n×Fin n → Sigma (fun _ : Fin n => Bool×Fin n) := fun xy =>
    if xy.1 ∈ R then ⟨xy.1,false,xy.2⟩ else ⟨xy.2,true,xy.1⟩
  have hsub : F.image f ⊆ H := by
    intro t ht
    obtain ⟨xy,hxy,rfl⟩ := mem_image.mp ht
    obtain ⟨ha,hr⟩ := (mem_filter.mp hxy).2
    change (if xy.1 ∈ R then ⟨xy.1,(false,xy.2)⟩ else ⟨xy.2,(true,xy.1)⟩) ∈ H
    split_ifs with h
    · exact mem_sigma.mpr ⟨h,mem_product.mpr ⟨mem_univ _,(mem_neighborLabels G _ _).mpr ha⟩⟩
    · exact mem_sigma.mpr ⟨hr.resolve_left h,mem_product.mpr ⟨mem_univ _,(mem_neighborLabels G _ _).mpr ha.symm⟩⟩
  let inv : Sigma (fun _ : Fin n => Bool×Fin n) → Fin n×Fin n :=
    fun ⟨z,b,x⟩ => if b then (x,z) else (z,x)
  have hinv : ∀ xy, inv (f xy) = xy := by
    intro xy; dsimp [f]; split_ifs <;> simp [inv]
  have hin : Set.InjOn f ↑F := fun x _ y _ h => by rw [← hinv x,← hinv y,h]
  have hcard := card_le_card hsub
  rw [card_image_of_injOn hin] at hcard
  refine hcard.trans ?_
  change (R.sigma _).card ≤ _
  rw [card_sigma]
  calc
    _ ≤ ∑ _z ∈ R, 2*D := by
      apply sum_le_sum
      intro z hz
      rw [product_eq_sprod,card_product,card_univ]
      exact Nat.mul_le_mul_left _ (hD _ hz)
    _ = _ := by simp [mul_comm,mul_left_comm]

/-- If all vertices are rows or columns, bad graph edges are either bad
column edges or row-touching edges. -/
theorem all_bad_edges_bound {n : ℕ} {Γ : Type*} [Group Γ]
    (G : SimpleGraph (Fin n)) (R B : Finset (Fin n)) (hcover : R ∪ B = univ)
    (a : Fin n → Fin n → Γ) (D : ℕ)
    (hD : ∀ z ∈ R, (neighborLabels G z).card ≤ D) :
    (badColumnEdges G univ a).card ≤
      (badColumnEdges G B a).card+2*R.card*D := by
  have hsub : badColumnEdges G univ a ⊆ badColumnEdges G B a ∪ rowTouchingPairs G R := by
    intro xy hxy
    have h := (mem_filter.mp hxy).2
    by_cases hR : xy.1 ∈ R ∨ xy.2 ∈ R
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h.1,hR⟩)
    · push Not at hR
      have hx : xy.1 ∈ B := by
        have hm : xy.1 ∈ R ∪ B := by rw [hcover]; exact mem_univ _
        exact (mem_union.mp hm).resolve_left hR.1
      have hy : xy.2 ∈ B := by
        have hm : xy.2 ∈ R ∪ B := by rw [hcover]; exact mem_univ _
        exact (mem_union.mp hm).resolve_left hR.2
      exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,h⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (rowTouchingPairs_count G R D hD) _))

end RandomThresholds
