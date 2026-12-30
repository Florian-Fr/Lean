module

public import TopComb.Heawood.ConicForm
public import TopComb.Heawood.RandomCones
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Random complexes are skeleta of robustly conic complexes

Complexes are families of faces that are closed under subsets, and
`TopComb.ExteriorRank.faceCount X d` is the number of faces with `d` vertices, that is,
`f_{d-1}(X)`. Let `k ≥ 0`, let `a = a_{k+1} > 0` and `b = b_{k+1} ≤ 3` be the constants of the rank
inequality `TopComb.Heawood.rank_conicForm`, and let `c_k = a / 2`. A complex `X` of dimension at
most `k` has a conic completion (`TopComb.Heawood.HasConicCompletion k X`) if

* it is the `k`-skeleton of a robustly `(k+1)`-conic complex `K` on the same vertices, and
* `a f_k(X) - b f_{k-1}(X) ≥ c_k f_k(X)`.

Main results, for sequences `p(n)` of probabilities:

* `TopComb.Heawood.random_clique_conic`: if `n p^{4k+4} / log n → ∞`, then with probability tending
  to one the `k`-skeleton of the clique complex of the random graph `G(n, p)` has a conic
  completion;
* `TopComb.Heawood.random_linialMeshulam_conic`: if `n p^{binom(4k+4, k)} / log n → ∞`, then with
  probability tending to one the random complex `Y_k(n, p)` has a conic completion;
* `TopComb.Heawood.HasConicCompletion.rank`: for the complex `K` in a conic completion of `X`, every
  form on the cycles in degree `k` with the intersection properties has rank at least `c_k f_k(X)`.
-/

@[expose] public section

noncomputable section
open Finset MeasureTheory ProbabilityTheory Filter Topology TopComb.ExteriorRank TopComb.Expansion
open scoped Classical SimpleGraph

namespace TopComb.Heawood

variable {V : Type*} [Fintype V]

/-- The vertices outside of `U` that cone `U` in `K`. -/
def coneVertices (K : Set (Finset V)) (U : Finset V) : Finset V :=
  univ.filter fun a => a ∉ U ∧ ∀ s ∈ K, s ⊆ U → insert a s ∈ K

theorem coneVertices_anti (K : Set (Finset V)) {U U' : Finset V} (h : U ⊆ U') :
    coneVertices K U' ⊆ coneVertices K U := fun a ha => by
  simp only [coneVertices, mem_filter, mem_univ, true_and] at ha ⊢
  exact ⟨fun h' => ha.1 (h h'), fun s hs hsU => ha.2 s hs (hsU.trans h)⟩

theorem faceCount_eq_card (K : Set (Finset V)) (d : ℕ) :
    faceCount K d = #(univ.filter fun s : Finset V => s ∈ K ∧ #s = d) :=
  Fintype.card_of_subtype _ fun s => by simp

theorem faceCount_congr {K X : Set (Finset V)} {d : ℕ} (h : ∀ s : Finset V, #s = d →
    (s ∈ K ↔ s ∈ X)) : faceCount K d = faceCount X d := by
  rw [faceCount_eq_card, faceCount_eq_card]
  exact congrArg _ (filter_congr fun s _ => and_congr_left fun hs => h s hs)

/-- **Face numbers and cone vertices.** If every set of at most `k` vertices has at least `m` cone
vertices, then `m f_{k-1}(K) ≤ (k + 1) f_k(K)`. -/
theorem mul_faceCount_le {K : Set (Finset V)} {k m : ℕ}
    (h : ∀ U : Finset V, #U ≤ k → m ≤ #(coneVertices K U)) :
    m * faceCount K k ≤ (k + 1) * faceCount K (k + 1) := by
  rw [faceCount_eq_card, faceCount_eq_card, mul_comm m, mul_comm (k + 1)]
  refine card_mul_le_card_mul (fun s t : Finset V => s ⊆ t) (fun s hs => ?_) fun t ht => ?_
  · obtain ⟨hsK, hsc⟩ := (mem_filter.1 hs).2
    refine (h s hsc.le).trans (card_le_card_of_injOn (fun a => insert a s) (fun a ha => ?_) ?_)
    · obtain ⟨h1, h2⟩ := (mem_filter.1 ha).2
      exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h2 s hsK subset_rfl,
        by rw [card_insert_of_notMem h1, hsc]⟩, subset_insert _ _⟩
    · intro a ha b hb hab
      have h1 := (mem_filter.1 ha).2.1
      have h2 : a ∈ insert b s := by
        rw [← show insert a s = insert b s from hab]
        exact mem_insert_self a s
      exact (mem_insert.1 h2).resolve_right h1
  · obtain ⟨-, htc⟩ := (mem_filter.1 ht).2
    calc _ ≤ #(t.powersetCard k) := card_le_card fun s hs =>
          mem_powersetCard.2 ⟨(mem_filter.1 hs).2, (mem_filter.1 (mem_filter.1 hs).1).2.2⟩
      _ = k + 1 := by rw [card_powersetCard, htc, Nat.choose_succ_self_right]

/-- The complex `X` of dimension at most `k` is the `k`-skeleton of a robustly `(k+1)`-conic
complex, and `a f_k(X) - b f_{k-1}(X) ≥ (a / 2) f_k(X)` for the constants `a = a_{k+1}` and
`b = b_{k+1}`. -/
def HasConicCompletion (k : ℕ) (X : Set (Finset V)) : Prop :=
  (∃ K : Set (Finset V), (∀ s ∈ K, ∀ t ⊆ s, t ∈ K) ∧ X = {s | s ∈ K ∧ #s ≤ k + 1} ∧
    RobustlyConic K (k + 1)) ∧
  coeffA (k + 1) / 2 * (faceCount X (k + 1) : ℝ) ≤
    coeffA (k + 1) * (faceCount X (k + 1) : ℝ) - coeffB (k + 1) * (faceCount X k : ℝ)

/-- A complex with many cone vertices for all sets of at most `4k + 4` vertices gives a conic
completion of its `k`-skeleton. -/
theorem hasConicCompletion_of_coneVertices {K X : Set (Finset V)} {k m : ℕ}
    (hK : ∀ s ∈ K, ∀ t ⊆ s, t ∈ K) (hX : X = {s | s ∈ K ∧ #s ≤ k + 1})
    (h : ∀ U : Finset V, #U ≤ 4 * (k + 1) → m ≤ #(coneVertices K U))
    (h1 : 2 * (k + 1) + 3 ≤ m) (h2 : 2 * (k + 1) * coeffB (k + 1) / coeffA (k + 1) ≤ m) :
    HasConicCompletion k X := by
  have ha := coeffA_pos (k + 1) k.succ_pos
  refine ⟨⟨K, hK, hX, fun U hU => ⟨coneVertices K U, h1.trans (h U hU), fun v hv => ?_⟩⟩, ?_⟩
  · obtain ⟨h3, h4⟩ := (mem_filter.1 hv).2
    refine ⟨h3, fun s hs hsU => ?_⟩
    convert h4 s hs hsU
  · have hc : ∀ d ≤ k + 1, faceCount X d = faceCount K d := fun d hd =>
      faceCount_congr fun s hs => by
        rw [hX]
        exact ⟨fun h => h.1, fun h => ⟨h, hs.trans_le hd⟩⟩
    rw [hc _ le_rfl, hc _ k.le_succ]
    have h3 : (m : ℝ) * faceCount K k ≤ (k + 1) * faceCount K (k + 1) := by
      exact_mod_cast mul_faceCount_le fun U hU => h U (by omega)
    rw [div_le_iff₀ ha] at h2
    have h4 : (0 : ℝ) ≤ faceCount K k := Nat.cast_nonneg _
    have h5 : (0 : ℝ) < k + 1 := by positivity
    have h6 : (k + 1 : ℝ) * (2 * coeffB (k + 1) * faceCount K k) ≤
        (k + 1) * (coeffA (k + 1) * faceCount K (k + 1)) := by
      nlinarith [mul_le_mul_of_nonneg_right h2 h4, mul_le_mul_of_nonneg_left h3 ha.le]
    have h7 := le_of_mul_le_mul_left h6 h5
    linarith

/-- **Forms with the intersection properties.** Let `K` be a robustly `(k+1)`-conic complex with the
`k`-skeleton `X`, for which `a f_k(X) - b f_{k-1}(X) ≥ (a / 2) f_k(X)`.  Then every form on the
cycles of `K` in degree `k` with the intersection properties has rank at least `(a / 2) f_k(X)`. -/
theorem HasConicCompletion.rank {k : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    {X : Set (Finset V)} (h : HasConicCompletion k X) (F : Type*) [Field F] [CharP F 2] :
    ∃ K : Set (Finset V), (∀ s ∈ K, ∀ t ⊆ s, t ∈ K) ∧ X = {s | s ∈ K ∧ #s ≤ k + 1} ∧
      ∀ B : LinearMap.BilinForm F (cycleSpace F K (k + 1)), IsIntersectionForm K (k + 1) B →
        coeffA (k + 1) / 2 * (faceCount X (k + 1) : ℝ) ≤
          (Module.finrank F (LinearMap.range B) : ℝ) := by
  obtain ⟨⟨K, hK, hX, hc⟩, hf⟩ := h
  refine ⟨K, hK, hX, fun B hB => hf.trans ?_⟩
  have hcount : ∀ d ≤ k + 1, faceCount X d = faceCount K d := fun d hd =>
    faceCount_congr fun s hs => by
      rw [hX]
      exact ⟨fun h => h.1, fun h => ⟨h, hs.trans_le hd⟩⟩
  rw [hcount _ le_rfl, hcount _ k.le_succ]
  refine rank_conicForm_self hK (D := k + 1) (fun U hU => ?_) k.succ_pos le_rfl B hB
  obtain ⟨A, h1, h2⟩ := hc U hU
  refine ⟨A, h1, fun v hv => ⟨(h2 v hv).1, fun s hs hsU => ?_⟩⟩
  convert (h2 v hv).2 s hs hsU

/-! ### Sets of vertices as images of maps -/

theorem exists_subset_image {L n : ℕ} (hn : 1 ≤ n) (U : Finset (Fin n)) (hU : #U ≤ L) :
    ∃ τ : Fin L → Fin n, U ⊆ univ.image τ := by
  let e := U.equivFin
  refine ⟨fun i => if h : (i : ℕ) < #U then (e.symm ⟨i, h⟩ : Fin n) else ⟨0, hn⟩, fun u hu => ?_⟩
  refine mem_image.2 ⟨⟨e ⟨u, hu⟩, (e ⟨u, hu⟩).2.trans_le hU⟩, mem_univ _, ?_⟩
  simp

/-- The numbers of cone vertices are large if they are large for the images of all maps. -/
theorem le_card_coneVertices {n L m : ℕ} (hn : 1 ≤ n) {K : Set (Finset (Fin n))}
    (h : ∀ τ : Fin L → Fin n, m ≤ #(coneVertices K (univ.image τ))) (U : Finset (Fin n))
    (hU : #U ≤ L) : m ≤ #(coneVertices K U) := by
  obtain ⟨τ, hτ⟩ := exists_subset_image hn U hU
  exact (h τ).trans (card_le_card (coneVertices_anti K hτ))

theorem sub_le_card_compl {n L : ℕ} (τ : Fin L → Fin n) :
    (n : ℝ) - L ≤ #(univ \ univ.image τ) := by
  have h1 : #(univ.image τ) ≤ L := card_image_le.trans (by simp)
  have h2 : n ≤ #(univ \ univ.image τ) + #(univ.image τ) := by
    rw [card_sdiff_add_card, union_eq_left.2 (subset_univ _), card_univ, Fintype.card_fin]
  have h3 : (n : ℝ) ≤ #(univ \ univ.image τ) + L := by exact_mod_cast h2.trans (by omega)
  linarith

/-- The number of cone vertices that suffices for a conic completion. -/
def coneBound (k : ℕ) : ℕ :=
  max (2 * (k + 1) + 3) ⌈2 * (k + 1) * coeffB (k + 1) / coeffA (k + 1)⌉₊

/-- **Criterion for random complexes.** Let `K ω` be random complexes on `n` vertices.  Suppose that
for each `τ : [4k+4] → [n]` a number `N τ` that is at most the number of cone vertices of the image
of `τ` is at most `(n - (4k+4)) q / 4` with probability at most `exp (-(n - (4k+4)) q / 4)`.  If
`n q / log n → ∞`, then with probability tending to one the `k`-skeleton of `K` has a conic
completion. -/
theorem tendsto_hasConicCompletion {k : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (K X : ∀ n, Ω n → Set (Finset (Fin n))) (hK : ∀ n ω, ∀ s ∈ K n ω, ∀ t ⊆ s, t ∈ K n ω)
    (hX : ∀ n ω, X n ω = {s | s ∈ K n ω ∧ #s ≤ k + 1})
    (N : ∀ n, (Fin (4 * (k + 1)) → Fin n) → Ω n → ℕ)
    (hN : ∀ n τ ω, N n τ ω ≤ #(coneVertices (K n ω) (univ.image τ)))
    {q : ℕ → ℝ} (hq0 : ∀ n, 0 ≤ q n)
    (hq : Tendsto (fun n : ℕ => (n : ℝ) * q n / Real.log n) atTop atTop)
    (h : ∀ n τ, (μ n).real {ω | (N n τ ω : ℝ) ≤ ((n : ℝ) - (4 * (k + 1) : ℕ)) * q n / 4} ≤
      Real.exp (-(((n : ℝ) - (4 * (k + 1) : ℕ)) * q n / 4))) :
    Tendsto (fun n => (μ n).real {ω | HasConicCompletion k (X n ω)}) atTop (𝓝 1) := by
  refine tendsto_real_mono μ (tendsto_real_forall_le μ N hq0 hq (fun n _ => h n) (coneBound k)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn ω hω
  exact hasConicCompletion_of_coneVertices (hK n ω) (hX n ω)
    (le_card_coneVertices hn fun τ => (hω τ).trans (hN n τ ω)) (le_max_left _ _)
    ((Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _)))

/-! ### Clique complexes of random graphs -/

/-- The cliques of a graph, which are the faces of its clique complex and the empty set. -/
def cliqueFaces (G : SimpleGraph V) : Set (Finset V) := {s | G.IsClique (s : Set V)}

/-- The edges between `a` and `U`. -/
def edgeBlock (U : Finset V) (a : V) : Finset (Sym2 V) := U.image fun u => s(a, u)

theorem mem_coneVertices_cliqueFaces {G : SimpleGraph V} {U : Finset V} {a : V} (ha : a ∉ U)
    (h : (edgeBlock U a : Set (Sym2 V)) ⊆ G.edgeSet) : a ∈ coneVertices (cliqueFaces G) U := by
  refine mem_filter.2 ⟨mem_univ _, ha, fun s hs hsU => ?_⟩
  change G.IsClique _
  rw [coe_insert, SimpleGraph.isClique_insert]
  exact ⟨hs, fun b hb _ => h (mem_coe.2 (mem_image.2 ⟨b, hsU hb, rfl⟩))⟩

omit [Fintype V] in
theorem disjoint_edgeBlock {U : Finset V} {a b : V} (ha : a ∉ U) (hab : a ≠ b) :
    Disjoint (edgeBlock U a) (edgeBlock U b) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  obtain ⟨u, hu, rfl⟩ := mem_image.1 h1
  obtain ⟨w, hw, h⟩ := mem_image.1 h2
  rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨-, h⟩
  · exact hab h.symm
  · exact ha (h ▸ hw)

omit [Fintype V] in
theorem card_edgeBlock_le (U : Finset V) (a : V) : #(edgeBlock U a) ≤ #U := card_image_le

/-- The nondiagonal pairs. -/
def nondiag (V : Type*) [Fintype V] : Finset (Sym2 V) := univ.filter fun e => ¬ e.IsDiag

theorem coe_nondiag : (nondiag V : Set (Sym2 V)) = Sym2.diagSetᶜ := by
  ext e; simp [nondiag]

theorem edgeBlock_subset {U : Finset V} {a : V} (ha : a ∉ U) : edgeBlock U a ⊆ nondiag V := by
  intro e he
  obtain ⟨u, hu, rfl⟩ := mem_image.1 he
  refine mem_filter.2 ⟨mem_univ _, fun h => ha ?_⟩
  rw [Sym2.mk_isDiag_iff] at h
  exact h ▸ hu

/-- Probabilities of events that depend on the edges of a random graph. -/
theorem binomialRandom_real_edgeSet (p : unitInterval) (P : Set (Sym2 V) → Prop)
    (hP : ∀ Y, P (Y \ Sym2.diagSet) ↔ P Y) :
    G(V, p).real {G | P G.edgeSet} =
      (setBernoulli (nondiag V : Set (Sym2 V)) p).real {Y | P Y} := by
  rw [SimpleGraph.binomialRandom_eq_map, coe_nondiag, measureReal_def, measureReal_def,
    Measure.map_apply SimpleGraph.measurable_fromEdgeSet (Set.toFinite _).measurableSet]
  congr 2
  ext Y
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, SimpleGraph.edgeSet_fromEdgeSet]
  exact hP Y

/-- **Random clique complexes.** If `n p^{4k+4} / log n → ∞`, then with probability tending to one
the `k`-skeleton of the clique complex of `G(n, p)` is the `k`-skeleton of a robustly
`(k+1)`-conic complex, and `a f_k - b f_{k-1} ≥ (a / 2) f_k` for its face numbers. -/
theorem random_clique_conic (k : ℕ) (p : ℕ → unitInterval)
    (hp : Tendsto (fun n : ℕ => (n : ℝ) * (p n : ℝ) ^ (4 * k + 4) / Real.log n) atTop atTop) :
    Tendsto (fun n => G(Fin n, p n).real
      {G | HasConicCompletion k {s | s ∈ cliqueFaces G ∧ #s ≤ k + 1}}) atTop (𝓝 1) := by
  refine tendsto_hasConicCompletion (fun n => G(Fin n, p n)) (fun _ G => cliqueFaces G) _
    (fun n G s hs t hts => SimpleGraph.IsClique.subset (coe_subset.2 hts) hs) (fun _ _ => rfl)
    (fun n τ G => #((univ \ univ.image τ).filter fun a =>
      (edgeBlock (univ.image τ) a : Set (Sym2 (Fin n))) ⊆ G.edgeSet))
    (fun n τ G => card_le_card fun a ha => ?_) (q := fun n => (p n : ℝ) ^ (4 * k + 4))
    (fun n => pow_nonneg (p n).2.1 _) hp fun n τ => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 ha
    exact mem_coneVertices_cliqueFaces (mem_sdiff.1 h1).2 h2
  · have hW : ∀ a ∈ univ \ univ.image τ, a ∉ univ.image τ := fun a ha => (mem_sdiff.1 ha).2
    rw [binomialRandom_real_edgeSet (p n) (fun Y => (#((univ \ univ.image τ).filter fun a =>
      (edgeBlock (univ.image τ) a : Set (Sym2 (Fin n))) ⊆ Y) : ℝ) ≤
        ((n : ℝ) - (4 * (k + 1) : ℕ)) * (p n : ℝ) ^ (4 * k + 4) / 4) fun Y => ?_]
    · exact setBernoulli_real_card_le_of_le _ _ _ _ (fun a ha => edgeBlock_subset (hW a ha))
        (fun a ha b _ hab => disjoint_edgeBlock (hW a ha) hab)
        (fun a _ => (card_edgeBlock_le _ a).trans (card_image_le.trans (by simp; omega)))
        (sub_le_card_compl τ)
    · have hE : ∀ a ∈ univ \ univ.image τ,
          ((edgeBlock (univ.image τ) a : Set (Sym2 (Fin n))) ⊆ Y \ Sym2.diagSet ↔
            (edgeBlock (univ.image τ) a : Set (Sym2 (Fin n))) ⊆ Y) := fun a ha => by
        rw [Set.subset_sdiff]
        refine and_iff_left ?_
        have h := coe_subset.2 (edgeBlock_subset (hW a ha))
        rw [coe_nondiag] at h
        exact Set.disjoint_left.2 fun e he => h he
      rw [filter_congr hE]

/-! ### The random complexes of Linial and Meshulam -/

/-- The sets of vertices all of whose subsets with `k + 1` elements are in `Y`.  All sets with at
most `k` elements have this property. -/
def lmCompletion (k : ℕ) (Y : Set (Finset V)) : Set (Finset V) := {s | ∀ t ⊆ s, #t = k + 1 → t ∈ Y}

omit [Fintype V] in
theorem lmComplex_eq_skeleton (k : ℕ) (Y : Set (Finset V)) :
    lmComplex k Y = {s | s ∈ lmCompletion k Y ∧ #s ≤ k + 1} := by
  ext s
  rw [mem_lmComplex]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · refine ⟨fun t hts ht => ?_, by omega⟩
      have := card_le_card hts
      omega
    · exact ⟨fun t hts ht => eq_of_subset_of_card_le hts (by omega) ▸ h2, h1.le⟩
  · rintro ⟨h1, h2⟩
    rcases Nat.lt_or_ge k #s with h | h
    · have h3 : #s = k + 1 := by omega
      exact Or.inr ⟨h3, h1 s subset_rfl h3⟩
    · exact Or.inl h

/-- The sets with `k + 1` elements that contain `a` and `k` elements of `U`. -/
def faceBlock (k : ℕ) (U : Finset V) (a : V) : Finset (Finset V) :=
  (U.powersetCard k).image (insert a)

theorem mem_coneVertices_lmCompletion {k : ℕ} {Y : Set (Finset V)} {U : Finset V} {a : V}
    (ha : a ∉ U) (h : (faceBlock k U a : Set (Finset V)) ⊆ Y) :
    a ∈ coneVertices (lmCompletion k Y) U := by
  refine mem_filter.2 ⟨mem_univ _, ha, fun s hs hsU t ht htc => ?_⟩
  by_cases hat : a ∈ t
  · refine h (mem_coe.2 (mem_image.2 ⟨t.erase a, mem_powersetCard.2 ⟨fun x hx => ?_, ?_⟩,
      insert_erase hat⟩))
    · exact hsU (mem_of_mem_insert_of_ne (ht (mem_of_mem_erase hx)) (ne_of_mem_erase hx))
    · rw [card_erase_of_mem hat, htc, Nat.add_sub_cancel]
  · exact hs t ((subset_insert_iff_of_notMem hat).1 ht) htc

omit [Fintype V] in
theorem disjoint_faceBlock {k : ℕ} {U : Finset V} {a b : V} (ha : a ∉ U) (hab : a ≠ b) :
    Disjoint (faceBlock k U a) (faceBlock k U b) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  obtain ⟨R, -, rfl⟩ := mem_image.1 h1
  obtain ⟨Q, hQ, h⟩ := mem_image.1 h2
  have h3 : a ∈ insert b Q := h ▸ mem_insert_self a R
  exact (mem_insert.1 h3).elim hab fun h4 => ha ((mem_powersetCard.1 hQ).1 h4)

omit [Fintype V] in
theorem card_faceBlock_le (k : ℕ) (U : Finset V) (a : V) : #(faceBlock k U a) ≤ (#U).choose k :=
  card_image_le.trans (card_powersetCard _ _).le

theorem faceBlock_subset {k : ℕ} {U : Finset V} {a : V} (ha : a ∉ U) :
    faceBlock k U a ⊆ univ.powersetCard (k + 1) := by
  intro e he
  obtain ⟨R, hR, rfl⟩ := mem_image.1 he
  obtain ⟨h1, h2⟩ := mem_powersetCard.1 hR
  exact mem_powersetCard.2 ⟨subset_univ _, by
    rw [card_insert_of_notMem fun h => ha (h1 h), h2]⟩

/-- **Random complexes of Linial and Meshulam.** If `n p^{binom(4k+4, k)} / log n → ∞`, then with
probability tending to one the random complex `Y_k(n, p)` is the `k`-skeleton of a robustly
`(k+1)`-conic complex, and `a f_k - b f_{k-1} ≥ (a / 2) f_k` for its face numbers. -/
theorem random_linialMeshulam_conic (k : ℕ) (p : ℕ → unitInterval)
    (hp : Tendsto (fun n : ℕ => (n : ℝ) * (p n : ℝ) ^ (4 * k + 4).choose k / Real.log n)
      atTop atTop) :
    Tendsto (fun n => (linialMeshulam (Fin n) k (p n)).real
      {Y | HasConicCompletion k (lmComplex k Y)}) atTop (𝓝 1) := by
  refine tendsto_hasConicCompletion (fun n => linialMeshulam (Fin n) k (p n))
    (fun _ Y => lmCompletion k Y) _
    (fun n Y s hs t hts r hr => hs r (hr.trans hts)) (fun _ Y => lmComplex_eq_skeleton k Y)
    (fun n τ Y => #((univ \ univ.image τ).filter fun a =>
      (faceBlock k (univ.image τ) a : Set (Finset (Fin n))) ⊆ Y))
    (fun n τ Y => card_le_card fun a ha => ?_)
    (q := fun n => (p n : ℝ) ^ (4 * k + 4).choose k)
    (fun n => pow_nonneg (p n).2.1 _) hp fun n τ => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 ha
    exact mem_coneVertices_lmCompletion (mem_sdiff.1 h1).2 h2
  · have hW : ∀ a ∈ univ \ univ.image τ, a ∉ univ.image τ := fun a ha => (mem_sdiff.1 ha).2
    have hu : {s : Finset (Fin n) | #s = k + 1} =
        ((univ.powersetCard (k + 1) : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
      ext s; simp
    rw [linialMeshulam, hu]
    refine setBernoulli_real_card_le_of_le _ _ _ _ (fun a ha => faceBlock_subset (hW a ha))
      (fun a ha b _ hab => disjoint_faceBlock (hW a ha) hab) (fun a _ => ?_) (sub_le_card_compl τ)
    refine (card_faceBlock_le _ _ a).trans ?_
    exact Nat.choose_le_choose k (card_image_le.trans (by simp; omega))

end TopComb.Heawood
