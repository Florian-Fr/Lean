import RandomThresholds.ConditionalLinkLaw
import RandomThresholds.RootClassBridge

set_option autoImplicit false
noncomputable section
open Finset MeasureTheory ProbabilityTheory SimpleGraph Filter Topology
open scoped BigOperators Classical ENNReal
namespace RandomThresholds

/-- Expose both pole stars and no edges strictly inside their complement. -/
def twoPoleTests {n : ℕ} (r x : Fin n) : Finset (Sym2 (Fin n)) :=
  rootStarTests r ∪ rootStarTests x

def poleFreeLabels {n : ℕ} (r x : Fin n) : Finset (Fin n) := (univ.erase r).erase x

theorem twoPoleTests_notDiag {n : ℕ} (r x : Fin n) :
    ∀ e ∈ twoPoleTests r x, ¬ e.IsDiag := by
  intro e he
  rcases mem_union.mp he with he | he
  · exact crossingPairs_not_diag _ _ (by simp) _ he
  · exact crossingPairs_not_diag _ _ (by simp) _ he

theorem poleFree_internal_fresh {n : ℕ} (r x u v : Fin n)
    (hu : u ∈ poleFreeLabels r x) (hv : v ∈ poleFreeLabels r x) :
    s(u,v) ∉ twoPoleTests r x := by
  have hur := (mem_erase.mp (mem_erase.mp hu).2).1
  have hux := (mem_erase.mp hu).1
  have hvr := (mem_erase.mp (mem_erase.mp hv).2).1
  have hvx := (mem_erase.mp hv).1
  intro h
  rcases mem_union.mp h with h | h
  · obtain ⟨ab,hab,he⟩ := mem_image.mp h
    have ha := mem_singleton.mp (mem_product.mp hab).1
    rcases Sym2.eq_iff.mp he with he | he
    · exact hur (he.1 ▸ ha)
    · exact hvr (he.1 ▸ ha)
  · obtain ⟨ab,hab,he⟩ := mem_image.mp h
    have ha := mem_singleton.mp (mem_product.mp hab).1
    rcases Sym2.eq_iff.mp he with he | he
    · exact hux (he.1 ▸ ha)
    · exact hvx (he.1 ▸ ha)

/-- All graph tests on the pole-free population remain fresh after exposing
the exact two-pole stars, including the edge between the poles. -/
theorem conditional_twoPole_law {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) (r x : Fin n)
    (O : Finset (Sym2 (Fin n))) (hO : O ⊆ twoPoleTests r x)
    (hpos : (flagGraphLaw n p) {G | observedEdges (twoPoleTests r x) G = O} ≠ 0)
    (ι : V ↪ Fin n) (hι : ∀ a, ι a ∈ poleFreeLabels r x) :
    (cond (flagGraphLaw n p) {G | observedEdges (twoPoleTests r x) G = O}).map
      (fun G => G.comap ι) = SimpleGraph.binomialRandom V p :=
  conditional_induced_graph_law_general p (twoPoleTests r x) O hO
    (twoPoleTests_notDiag r x) hpos ι (fun a b _ => poleFree_internal_fresh r x _ _ (hι a) (hι b))

def poleClass {n : ℕ} (r x : Fin n) (O : Finset (Sym2 (Fin n))) (a b : Bool) : Finset (Fin n) :=
  (poleFreeLabels r x).filter (fun u => decide (s(r,u) ∈ O) = a ∧ decide (s(x,u) ∈ O) = b)

theorem poleClass_disjoint {n : ℕ} (r x : Fin n) (O : Finset (Sym2 (Fin n))) (a b a' b' : Bool)
    (h : (a,b) ≠ (a',b')) : Disjoint (poleClass r x O a b) (poleClass r x O a' b') := by
  rw [Finset.disjoint_left]
  intro u hu hu'
  have h1 := (mem_filter.mp hu).2
  have h2 := (mem_filter.mp hu').2
  exact h (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))

theorem poleClass_graph {n : ℕ} (r x : Fin n) (G : SimpleGraph (Fin n)) (a b : Bool) :
    poleClass r x (observedEdges (twoPoleTests r x) G) a b =
      (poleFreeLabels r x).filter (fun u => decide (G.Adj r u) = a ∧ decide (G.Adj x u) = b) := by
  ext u
  simp only [poleClass,mem_filter]
  constructor <;> intro h <;> refine ⟨h.1,?_⟩
  all_goals
    have hur : u ≠ r := (mem_erase.mp (mem_erase.mp h.1).2).1
    have hux : u ≠ x := (mem_erase.mp h.1).1
    have hr : s(r,u) ∈ twoPoleTests r x := mem_union.mpr (Or.inl
      (mem_image.mpr ⟨(r,u),mem_product.mpr ⟨mem_singleton_self _,mem_erase.mpr ⟨hur,mem_univ _⟩⟩,rfl⟩))
    have hx : s(x,u) ∈ twoPoleTests r x := mem_union.mpr (Or.inr
      (mem_image.mpr ⟨(x,u),mem_product.mpr ⟨mem_singleton_self _,mem_erase.mpr ⟨hux,mem_univ _⟩⟩,rfl⟩))
    simpa [observedEdges,hr,hx,mem_edgeSet] using h.2

/-- Concentration of any sum of pairwise-independent event indicators
with a common mean θ. -/
theorem independent_indicator_concentration {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Finset ι) (E : ι → Set Ω) (θ ε : ℝ)
    (hε : 0<ε) (hE : ∀ i ∈ F, MeasurableSet (E i))
    (hm : ∀ i ∈ F, μ.real (E i) = θ)
    (hd : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → μ.real (E i ∩ E j) = θ*θ) :
    μ.real {ω | ε ≤ |(blockSuccessCount F E ω:ℝ)-(F.card:ℝ)*θ|} ≤
      (F.card:ℝ)*θ/ε^2 := by
  let X : Ω → ℝ := fun ω => ∑ i ∈ F, (E i).indicator (1 : Ω → ℝ) ω
  have hX (ω : Ω) : X ω = (blockSuccessCount F E ω:ℝ) := by
    unfold X blockSuccessCount
    rw [card_filter,Nat.cast_sum]
    exact sum_congr rfl (fun i _ => by by_cases h : ω ∈ E i <;> simp [h])
  have hmean : ∫ ω, X ω ∂μ = (F.card:ℝ)*θ := by
    unfold X
    rw [PaperLib.ProbabilityTheory.integral_sum_indicator_one μ F E hE,
      sum_congr rfl hm]
    simp
  have hvar : Var[X;μ] ≤ (F.card:ℝ)*θ := by
    have h := variance_sum_indicator_one_le (P := μ) F hE
    have hzero : ∑ i ∈ F, ∑ j ∈ F with j ≠ i, (μ.real (E i ∩ E j)-μ.real (E i)*μ.real (E j)) = 0 := by
      apply sum_eq_zero
      intro i hi
      apply sum_eq_zero
      intro j hj
      obtain ⟨hj',hne⟩ := mem_filter.mp hj
      rw [hd i hi j hj' hne.symm,hm i hi,hm j hj',sub_self]
    rw [hzero,add_zero,sum_congr rfl hm] at h
    simpa [X] using h
  have hLp : MemLp X 2 μ := memLp_finsetSum F fun i hi =>
    (memLp_const (μ := μ) (p := 2) (1:ℝ)).indicator (hE i hi).nullMeasurableSet
  have h := meas_ge_le_variance_div_sq (μ := μ) hLp hε
  have h' : μ.real {ω | ε ≤ |X ω - ∫ ω, X ω ∂μ|} ≤ Var[X;μ]/ε^2 :=
    ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) h
  rw [hmean] at h'
  simp_rw [hX] at h'
  exact h'.trans (div_le_div_of_nonneg_right hvar (sq_nonneg _))


/-- Internal disjoint signed test families are independent in the actual
graph law. -/
theorem graphSignedEvent_independent {n : ℕ} (p : unitInterval)
    (A B C D : Finset (Sym2 (Fin n)))
    (hA : ∀ e ∈ A, ¬ e.IsDiag) (hB : ∀ e ∈ B, ¬ e.IsDiag)
    (hC : ∀ e ∈ C, ¬ e.IsDiag) (hD : ∀ e ∈ D, ¬ e.IsDiag)
    (hAB : Disjoint A B) (hCD : Disjoint C D) (hdis : Disjoint (A∪B) (C∪D)) :
    (flagGraphLaw n p).real (graphSignedEvent A B ∩ graphSignedEvent C D) =
      (flagGraphLaw n p).real (graphSignedEvent A B) * (flagGraphLaw n p).real (graphSignedEvent C D) := by
  have he : graphSignedEvent A B ∩ graphSignedEvent C D = graphSignedEvent (A∪C) (B∪D) := by
    ext G
    simp only [graphSignedEvent,Set.mem_inter_iff,Set.mem_ofPred_eq,mem_union]
    constructor
    · rintro ⟨⟨h1,h2⟩,h3,h4⟩
      exact ⟨fun e h => h.elim (h1 e) (h3 e),fun e h => h.elim (h2 e) (h4 e)⟩
    · rintro ⟨h1,h2⟩
      exact ⟨⟨fun e he => h1 e (Or.inl he),fun e he => h2 e (Or.inl he)⟩,
        fun e he => h1 e (Or.inr he),fun e he => h2 e (Or.inr he)⟩
  have hAC : Disjoint A C := hdis.mono (subset_union_left) (subset_union_left)
  have hBD : Disjoint B D := hdis.mono (subset_union_right) (subset_union_right)
  have hAD : Disjoint A D := hdis.mono (subset_union_left) (subset_union_right)
  have hBC : Disjoint B C := hdis.mono (subset_union_right) (subset_union_left)
  rw [he,graphSignedEvent_probability p _ _
    (fun e he => (mem_union.mp he).elim (hA e) (hC e))
    (fun e he => (mem_union.mp he).elim (hB e) (hD e))
    (by simpa [Finset.disjoint_union_left,Finset.disjoint_union_right] using
      (show (Disjoint A B ∧ Disjoint C B) ∧ Disjoint A D ∧ Disjoint C D from ⟨⟨hAB,hBC.symm⟩,hAD,hCD⟩)),
    graphSignedEvent_probability p _ _ hA hB hAB,
    graphSignedEvent_probability p _ _ hC hD hCD,
    card_union_of_disjoint hAC,card_union_of_disjoint hBD,pow_add,pow_add]
  ring

def polePositive {n : ℕ} (r x u : Fin n) (a b : Bool) : Finset (Sym2 (Fin n)) :=
  (if a then {s(r,u)} else ∅) ∪ (if b then {s(x,u)} else ∅)

def poleNegative {n : ℕ} (r x u : Fin n) (a b : Bool) : Finset (Sym2 (Fin n)) :=
  polePositive r x u (!a) (!b)

def poleRate (p : unitInterval) (a b : Bool) : ℝ :=
  (if a then (p:ℝ) else 1-(p:ℝ))*(if b then (p:ℝ) else 1-(p:ℝ))

theorem poleTest_union {n : ℕ} (r x u : Fin n) (a b : Bool) :
    polePositive r x u a b ∪ poleNegative r x u a b = {s(r,u),s(x,u)} := by
  cases a <;> cases b <;> simp [polePositive,poleNegative,union_comm]

theorem poleTest_disjoint {n : ℕ} (r x u : Fin n) (a b : Bool) (hrx : r≠x)
    (hur : u≠r) (_hux : u≠x) :
    Disjoint (polePositive r x u a b) (poleNegative r x u a b) := by
  have h : s(r,u) ≠ s(x,u) := by
    intro h
    rcases Sym2.eq_iff.mp h with h | h
    · exact hrx h.1
    · exact hur h.1.symm
  cases a <;> cases b <;> simp [polePositive,poleNegative,h,Ne.symm h]

theorem poleTest_notDiag {n : ℕ} (r x u : Fin n) (a b : Bool)
    (hu : u ∈ poleFreeLabels r x) :
    ∀ e ∈ polePositive r x u a b, ¬ e.IsDiag := by
  have hur := (mem_erase.mp (mem_erase.mp hu).2).1
  have hux := (mem_erase.mp hu).1
  intro e he
  have hE : e ∈ ({s(r,u),s(x,u)} : Finset (Sym2 (Fin n))) :=
    poleTest_union r x u a b ▸ mem_union.mpr (Or.inl he)
  rcases mem_insert.mp hE with h | h
  · subst e; exact fun h => hur (Sym2.mk_isDiag_iff.mp h).symm
  · rw [mem_singleton] at h; subst e; exact fun h => hux (Sym2.mk_isDiag_iff.mp h).symm

theorem poleTest_event {n : ℕ} (r x u : Fin n) (a b : Bool) :
    graphSignedEvent (polePositive r x u a b) (poleNegative r x u a b) =
      {G : SimpleGraph (Fin n) | decide (G.Adj r u) = a ∧ decide (G.Adj x u) = b} := by
  cases a <;> cases b <;> ext G <;> simp [graphSignedEvent,polePositive,poleNegative,mem_edgeSet,and_comm]

theorem poleTest_probability {n : ℕ} (p : unitInterval) (r x u : Fin n) (a b : Bool)
    (hrx : r≠x) (hu : u ∈ poleFreeLabels r x) :
    (flagGraphLaw n p).real (graphSignedEvent (polePositive r x u a b) (poleNegative r x u a b)) =
      poleRate p a b := by
  have hur := (mem_erase.mp (mem_erase.mp hu).2).1
  have hux := (mem_erase.mp hu).1
  have h : s(r,u) ≠ s(x,u) := by
    intro h
    rcases Sym2.eq_iff.mp h with h | h
    · exact hrx h.1
    · exact hur h.1.symm
  rw [graphSignedEvent_probability p (polePositive r x u a b) (poleNegative r x u a b) (poleTest_notDiag r x u a b hu)
    (poleTest_notDiag r x u (!a) (!b) hu) (poleTest_disjoint r x u a b hrx hur hux)]
  cases a <;> cases b <;> simp [polePositive,poleNegative,poleRate,h,pow_two]; ring

theorem poleTest_families_disjoint {n : ℕ} (r x u v : Fin n) (a b : Bool)
    (hu : u ∈ poleFreeLabels r x) (hv : v ∈ poleFreeLabels r x) (hne : u ≠ v) :
    Disjoint (polePositive r x u a b ∪ poleNegative r x u a b)
      (polePositive r x v a b ∪ poleNegative r x v a b) := by
  rw [poleTest_union,poleTest_union,Finset.disjoint_left]
  have hur := (mem_erase.mp (mem_erase.mp hu).2).1
  have hux := (mem_erase.mp hu).1
  have hvr := (mem_erase.mp (mem_erase.mp hv).2).1
  have hvx := (mem_erase.mp hv).1
  intro e he he'
  simp only [mem_insert,mem_singleton] at he he'
  rcases he with h | h <;> rcases he' with h' | h' <;> rw [h] at h' <;>
    rcases Sym2.eq_iff.mp h' with H | H <;> first | exact hne H.2 | exact hur H.2 | exact hux H.2

/-- Exact Chebyshev concentration for each of the four exposed popu-
lations after two-pole observation, with its true binomial mean. -/
theorem poleClass_concentration {n : ℕ} (p : unitInterval) (r x : Fin n) (a b : Bool)
    (hrx : r ≠ x) (ε : ℝ) (hε : 0<ε) :
    (flagGraphLaw n p).real {G |
      ε ≤ |((poleClass r x (observedEdges (twoPoleTests r x) G) a b).card:ℝ) -
        ((n-2:ℕ):ℝ)*poleRate p a b|} ≤ ((n-2:ℕ):ℝ)*poleRate p a b/ε^2 := by
  let F := poleFreeLabels r x
  let E := fun u => graphSignedEvent (polePositive r x u a b) (poleNegative r x u a b)
  have hF : F.card = n-2 := by
    unfold F poleFreeLabels
    rw [card_erase_of_mem (by simp [hrx.symm]),card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  have h := independent_indicator_concentration (flagGraphLaw n p) F E (poleRate p a b) ε hε
    (fun _ _ => (Set.toFinite _).measurableSet)
    (fun u hu => poleTest_probability p r x u a b hrx hu)
    (fun u hu v hv hne => by
      have hur := (mem_erase.mp (mem_erase.mp hu).2).1
      have hux := (mem_erase.mp hu).1
      have hvr := (mem_erase.mp (mem_erase.mp hv).2).1
      have hvx := (mem_erase.mp hv).1
      unfold E
      rw [graphSignedEvent_independent p (polePositive r x u a b) (poleNegative r x u a b) (polePositive r x v a b) (poleNegative r x v a b)
        (poleTest_notDiag r x u a b hu) (poleTest_notDiag r x u (!a) (!b) hu)
        (poleTest_notDiag r x v a b hv) (poleTest_notDiag r x v (!a) (!b) hv)
        (poleTest_disjoint r x u a b hrx hur hux) (poleTest_disjoint r x v a b hrx hvr hvx)
        (poleTest_families_disjoint r x u v a b hu hv hne),
        poleTest_probability p r x u a b hrx hu,poleTest_probability p r x v a b hrx hv])
  have hs (G : SimpleGraph (Fin n)) :
      blockSuccessCount F E G = (poleClass r x (observedEdges (twoPoleTests r x) G) a b).card := by
    unfold blockSuccessCount E F
    simp_rw [poleTest_event]
    rw [poleClass_graph]
    rfl
  simpa only [hs,hF] using h


open RootRelabel

/-- Canonical finite embedding of the labels in a given population. -/
def enumPopulation {n : ℕ} (F : Finset (Fin n)) : Fin F.card ↪ Fin n :=
  (Fintype.equivOfCardEq (α := Fin F.card) (β := (↑F : Set (Fin n)))
    (by simp)).toEmbedding.trans (Function.Embedding.subtype _)

theorem enumPopulation_mem {n : ℕ} (F : Finset (Fin n)) (i : Fin F.card) :
    enumPopulation F i ∈ F := ((Fintype.equivOfCardEq (α := Fin F.card) (β := (↑F : Set (Fin n)))
      (by simp)) i).property

/-- A disjoint union of two embedded populations, retaining the actual
original labels of both. -/
def disjointSumEmbedding {U V W : Type*} (f : U ↪ W) (g : V ↪ W)
    (h : ∀ u v, f u ≠ g v) : U ⊕ V ↪ W :=
  ⟨Sum.elim f g,by
    intro a b hab
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (f.injective hab)
    · exact (h _ _ hab).elim
    · exact (h _ _ hab.symm).elim
    · exact congrArg Sum.inr (g.injective hab)⟩

/-- The four exposed label populations and their actual embedding into
the original graph. States require at least two vertices for the
root-moment parametrization. -/
structure PolePool {n : ℕ} (r x : Fin n) (O : Finset (Sym2 (Fin n))) where
  m : ℕ
  A : ℕ
  B : ℕ
  D : ℕ
  embed : FullPool (m+1) A B D ↪ Fin n
  state_mem : ∀ u, embed (Sum.inl u) ∈ poleClass r x O true true
  left_mem : ∀ u, embed (Sum.inr (Sum.inl u)) ∈ poleClass r x O true false
  right_mem : ∀ u, embed (Sum.inr (Sum.inr (Sum.inl u))) ∈ poleClass r x O false true
  neither_mem : ∀ u, embed (Sum.inr (Sum.inr (Sum.inr u))) ∈ poleClass r x O false false
  state_card : m+2 = (poleClass r x O true true).card
  left_card : A = (poleClass r x O true false).card
  right_card : B = (poleClass r x O false true).card
  neither_card : D = (poleClass r x O false false).card

def actualPolePool {n : ℕ} (r x : Fin n) (O : Finset (Sym2 (Fin n)))
    (h : 2 ≤ (poleClass r x O true true).card) : PolePool r x O := by
  let S := poleClass r x O true true
  let A := poleClass r x O true false
  let B := poleClass r x O false true
  let D := poleClass r x O false false
  let m := S.card-2
  have hS : m+2 = S.card := by dsimp [m,S]; omega
  let s := (Fin.castOrderIso hS).toEquiv.toEmbedding.trans (enumPopulation S)
  let a := enumPopulation A
  let b := enumPopulation B
  let d := enumPopulation D
  have hs : ∀ u, s u ∈ S := fun u => enumPopulation_mem S _
  have ha : ∀ u, a u ∈ A := enumPopulation_mem A
  have hb : ∀ u, b u ∈ B := enumPopulation_mem B
  have hd : ∀ u, d u ∈ D := enumPopulation_mem D
  let bd := disjointSumEmbedding b d (fun i j he => by
    exact (Finset.disjoint_left.mp (poleClass_disjoint r x O false true false false (by decide)))
      (hb i) (he.symm ▸ hd j))
  let abd := disjointSumEmbedding a bd (fun i j he => by
    rcases j with j | j
    · change a i = b j at he
      exact (Finset.disjoint_left.mp (poleClass_disjoint r x O true false false true (by decide)))
        (ha i) (he.symm ▸ hb j)
    · change a i = d j at he
      exact (Finset.disjoint_left.mp (poleClass_disjoint r x O true false false false (by decide)))
        (ha i) (he.symm ▸ hd j))
  let f := disjointSumEmbedding s abd (fun i j he => by
    rcases j with j | (j | j)
    · change s i = a j at he
      exact (Finset.disjoint_left.mp (poleClass_disjoint r x O true true true false (by decide)))
        (hs i) (he.symm ▸ ha j)
    · change s i = b j at he
      exact (Finset.disjoint_left.mp (poleClass_disjoint r x O true true false true (by decide)))
        (hs i) (he.symm ▸ hb j)
    · change s i = d j at he
      exact (Finset.disjoint_left.mp (poleClass_disjoint r x O true true false false (by decide)))
        (hs i) (he.symm ▸ hd j))
  exact ⟨m,A.card,B.card,D.card,f,hs,ha,hb,hd,hS,rfl,rfl,rfl⟩

theorem PolePool.embed_poleFree {n : ℕ} {r x : Fin n} {O : Finset (Sym2 (Fin n))}
    (P : PolePool r x O) (u : FullPool (P.m+1) P.A P.B P.D) :
    P.embed u ∈ poleFreeLabels r x := by
  rcases u with u | (u | (u | u))
  · exact (mem_filter.mp (P.state_mem u)).1
  · exact (mem_filter.mp (P.left_mem u)).1
  · exact (mem_filter.mp (P.right_mem u)).1
  · exact (mem_filter.mp (P.neither_mem u)).1

theorem conditional_polePool_law {n : ℕ} (p : unitInterval) (r x : Fin n)
    (O : Finset (Sym2 (Fin n))) (hO : O ⊆ twoPoleTests r x)
    (hpos : (flagGraphLaw n p) {G | observedEdges (twoPoleTests r x) G = O} ≠ 0)
    (P : PolePool r x O) :
    (cond (flagGraphLaw n p) {G | observedEdges (twoPoleTests r x) G = O}).map
      (fun G => G.comap P.embed) = SimpleGraph.binomialRandom (FullPool (P.m+1) P.A P.B P.D) p :=
  conditional_twoPole_law p r x O hO hpos P.embed P.embed_poleFree

end RandomThresholds
