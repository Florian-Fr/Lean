module

public import RandomInvolution.Defs
public import TopComb.Probability.RandomGraph.Restrict
public import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment

/-!
# Faces of `Z̃(G)` in `G(n, p)`: probabilities, first and second moments

Toward Theorem 28 of arXiv:2210.11316. A face of `Z̃(G)` with plus part `P` and minus part `U`
is a pair of disjoint cliques of `G` without edges between them (`IsSplitFace`). For `G ∼ G(V, p)`:

* `real_isSplitFace`: `P(IsSplitFace G P U) = p^{C(k,2) + C(ℓ,2)} (1 − p)^{kℓ}` for disjoint
  `P`, `U` of sizes `k`, `ℓ`;
* `splitCount G k ℓ`: the number of faces with `k` plus and `ℓ` minus vertices;
* `integral_splitCount`: its expectation;
* `variance_splitCount_le`: the second-moment bound, by the overlap counting of the paper's
  "standard concentration inequalities": two faces whose vertex sets share at most one vertex are
  independent, and two faces sharing `s ≥ 2` vertices share at most `s (K − 1)/2` pairs when
  `k, ℓ ≤ K`.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace RandomInvolution

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval Finset TopComb TopComb.RandomGraph

variable {V : Type}

/-! ### Pairs inside a set and between two sets -/

/-- The pairs of distinct vertices of `s`. -/
def pairsIn (s : Finset V) : Finset (Sym2 V) := s.offDiag.image (Function.uncurry Sym2.mk)

theorem mk_mem_pairsIn {s : Finset V} {a b : V} : s(a, b) ∈ pairsIn s ↔ a ∈ s ∧ b ∈ s ∧ a ≠ b := by
  simp only [pairsIn, mem_image, mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨hx, hy, hxy⟩, h⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hx, hy, hxy⟩
    · exact ⟨hy, hx, Ne.symm hxy⟩
  · rintro ⟨ha, hb, hab⟩
    exact ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩

theorem mem_pairsIn {s : Finset V} {e : Sym2 V} :
    e ∈ pairsIn s ↔ ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ s := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [mk_mem_pairsIn, Sym2.mk_isDiag_iff]
    simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]
    tauto

theorem card_pairsIn (s : Finset V) : #(pairsIn s) = (#s).choose 2 :=
  Sym2.card_image_offDiag s

theorem not_isDiag_of_mem_pairsIn {s : Finset V} {e : Sym2 V} (h : e ∈ pairsIn s) : ¬ e.IsDiag :=
  (mem_pairsIn.1 h).1

theorem pairsIn_mono {s t : Finset V} (h : s ⊆ t) : pairsIn s ⊆ pairsIn t := fun _ he =>
  mem_pairsIn.2 ⟨(mem_pairsIn.1 he).1, fun v hv => h ((mem_pairsIn.1 he).2 v hv)⟩

theorem pairsIn_inter (s t : Finset V) : pairsIn s ∩ pairsIn t = pairsIn (s ∩ t) := by
  ext e
  simp only [mem_inter, mem_pairsIn]
  constructor
  · rintro ⟨⟨h, hs⟩, -, ht⟩
    exact ⟨h, fun v hv => ⟨hs v hv, ht v hv⟩⟩
  · rintro ⟨h, hst⟩
    exact ⟨⟨h, fun v hv => (hst v hv).1⟩, h, fun v hv => (hst v hv).2⟩

theorem pairsIn_eq_empty_of_card_le_one {s : Finset V} (h : #s ≤ 1) : pairsIn s = ∅ := by
  rw [← card_eq_zero, card_pairsIn, Nat.choose_eq_zero_of_lt (by omega)]

/-- The pairs with one vertex in `P` and one in `U`. -/
def crossPairs (P U : Finset V) : Finset (Sym2 V) := (P ×ˢ U).image (Function.uncurry Sym2.mk)

theorem mk_mem_crossPairs {P U : Finset V} {a b : V} :
    s(a, b) ∈ crossPairs P U ↔ (a ∈ P ∧ b ∈ U) ∨ (b ∈ P ∧ a ∈ U) := by
  simp only [crossPairs, mem_image, mem_product, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨hx, hy⟩, h⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr ⟨hx, hy⟩
  · rintro (⟨ha, hb⟩ | ⟨hb, ha⟩)
    · exact ⟨a, b, ⟨ha, hb⟩, rfl⟩
    · exact ⟨b, a, ⟨hb, ha⟩, Sym2.eq_swap⟩

theorem card_crossPairs {P U : Finset V} (hPU : Disjoint P U) : #(crossPairs P U) = #P * #U := by
  rw [crossPairs, card_image_of_injOn, card_product]
  rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' h
  simp only [coe_product, Set.mem_prod, mem_coe] at hab hab'
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact absurd hab'.2 (Finset.disjoint_left.1 hPU hab.1)

theorem crossPairs_subset_pairsIn {P U : Finset V} (hPU : Disjoint P U) :
    crossPairs P U ⊆ pairsIn (P ∪ U) := by
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    rw [mk_mem_pairsIn]
    rcases mk_mem_crossPairs.1 he with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact ⟨mem_union_left _ ha, mem_union_right _ hb,
        fun h => Finset.disjoint_left.1 hPU ha (h ▸ hb)⟩
    · exact ⟨mem_union_right _ ha, mem_union_left _ hb,
        fun h => Finset.disjoint_left.1 hPU hb (h ▸ ha)⟩

/-- The pairs that must be edges for `P ⊔ U` to be a face: the pairs inside `P` and inside `U`. -/
def samePairs (P U : Finset V) : Finset (Sym2 V) := pairsIn P ∪ pairsIn U

theorem card_samePairs {P U : Finset V} (hPU : Disjoint P U) :
    #(samePairs P U) = (#P).choose 2 + (#U).choose 2 := by
  rw [samePairs, card_union_of_disjoint, card_pairsIn, card_pairsIn]
  rw [Finset.disjoint_iff_inter_eq_empty, pairsIn_inter, Finset.disjoint_iff_inter_eq_empty.1 hPU]
  exact pairsIn_eq_empty_of_card_le_one (by simp)

theorem samePairs_subset {P U : Finset V} : samePairs P U ⊆ pairsIn (P ∪ U) :=
  union_subset (pairsIn_mono subset_union_left) (pairsIn_mono subset_union_right)

theorem disjoint_samePairs_crossPairs {P U : Finset V} (hPU : Disjoint P U) :
    Disjoint (samePairs P U) (crossPairs P U) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  induction e using Sym2.ind with
  | _ a b =>
    rcases mem_union.1 h1 with h | h <;> obtain ⟨ha, hb, -⟩ := mk_mem_pairsIn.1 h <;>
      rcases mk_mem_crossPairs.1 h2 with ⟨ha', hb'⟩ | ⟨hb', ha'⟩
    · exact Finset.disjoint_left.1 hPU hb hb'
    · exact Finset.disjoint_left.1 hPU ha ha'
    · exact Finset.disjoint_left.1 hPU ha' ha
    · exact Finset.disjoint_left.1 hPU hb' hb

/-! ### Faces of `Z̃(G)` as pairs of sets -/

/-- `P ⊔ U` (plus part `P`, minus part `U`) is a face of `Z̃(G)` or empty: `P` and `U` are disjoint
cliques of `G` without edges between them. -/
def IsSplitFace (G : SimpleGraph V) (P U : Finset V) : Prop :=
  G.IsClique (P : Set V) ∧ G.IsClique (U : Set V) ∧ Sep G P U

theorem mem_sepJoin_iff (G : SimpleGraph V) (ω : Finset (Signed.Label V)) :
    ω ∈ sepJoin G (cliques G) ↔ IsSplitFace G ω.toLeft ω.toRight := Iff.rfl

theorem isSplitFace_iff (G : SimpleGraph V) {P U : Finset V} (hPU : Disjoint P U) :
    IsSplitFace G P U ↔
      (∀ e ∈ samePairs P U, e ∈ G.edgeSet) ∧ ∀ e ∈ crossPairs P U, e ∉ G.edgeSet := by
  constructor
  · rintro ⟨hP, hU, -, hn⟩
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · induction e using Sym2.ind with
      | _ a b =>
        rcases mem_union.1 he with h | h <;> obtain ⟨ha, hb, hab⟩ := mk_mem_pairsIn.1 h
        · exact hP ha hb hab
        · exact hU ha hb hab
    · induction e using Sym2.ind with
      | _ a b =>
        rcases mk_mem_crossPairs.1 he with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · exact hn a ha b hb
        · exact fun h => hn b hb a ha (G.adj_symm h)
  · rintro ⟨hs, hc⟩
    refine ⟨fun a ha b hb hab => hs _ (mem_union_left _ (mk_mem_pairsIn.2 ⟨ha, hb, hab⟩)),
      fun a ha b hb hab => hs _ (mem_union_right _ (mk_mem_pairsIn.2 ⟨ha, hb, hab⟩)), hPU,
      fun a ha b hb h => hc _ (mk_mem_crossPairs.2 (Or.inl ⟨ha, hb⟩)) h⟩

/-- Whether `P ⊔ U` is a face depends only on the pairs inside `P ∪ U`. -/
theorem isSplitFace_congr {G G' : SimpleGraph V} {P U : Finset V} (hPU : Disjoint P U)
    (h : G.edgeSet ∩ (pairsIn (P ∪ U) : Set (Sym2 V)) =
      G'.edgeSet ∩ (pairsIn (P ∪ U) : Set (Sym2 V))) (hG : IsSplitFace G P U) :
    IsSplitFace G' P U := by
  have key : ∀ e ∈ pairsIn (P ∪ U), (e ∈ G.edgeSet ↔ e ∈ G'.edgeSet) := by
    intro e he
    have := congrArg (e ∈ ·) h
    simpa [he] using this
  rw [isSplitFace_iff _ hPU] at hG ⊢
  exact ⟨fun e he => (key e (samePairs_subset he)).1 (hG.1 e he),
    fun e he h' => hG.2 e he ((key e (crossPairs_subset_pairsIn hPU he)).2 h')⟩

/-! ### Probabilities -/

variable [Fintype V]

theorem measurableSet_graph (E : Set (SimpleGraph V)) : MeasurableSet E :=
  (Set.toFinite E).measurableSet

/-- The probability that all pairs of `A` are edges. -/
theorem real_forall_mem_edgeSet (p : I) {A : Finset (Sym2 V)} (hA : ∀ e ∈ A, ¬ e.IsDiag) :
    (G(V, p)).real {G | ∀ e ∈ A, e ∈ G.edgeSet} = (p : ℝ) ^ #A := by
  rw [← inhomogeneousRandomMeasure_const_eq_binomialRandom]
  have hset : {G : SimpleGraph V | ∀ e ∈ A, e ∈ G.edgeSet} =
      {G | (∀ e ∈ A, e ∈ G.edgeSet) ∧ (∀ e ∈ (∅ : Finset (Sym2 V)), e ∉ G.edgeSet)} := by
    ext G; simp
  rw [hset, measureReal_def, inhomogeneousRandomMeasure_cylinder _ hA (by simp)
    (Finset.disjoint_empty_right _), prod_empty, mul_one, prod_const,
    ENNReal.toReal_ofReal (pow_nonneg p.2.1 _)]

/-- **The probability of a face.** For disjoint `P`, `U` of sizes `k`, `ℓ`, the probability that
`P ⊔ U` is a face of `Z̃(G)`, `G ∼ G(V, p)`, is `p^{C(k,2) + C(ℓ,2)} (1 − p)^{kℓ}`. -/
theorem real_isSplitFace (p : I) {P U : Finset V} (hPU : Disjoint P U) :
    (G(V, p)).real {G | IsSplitFace G P U} =
      (p : ℝ) ^ ((#P).choose 2 + (#U).choose 2) * (1 - p) ^ (#P * #U) := by
  rw [← inhomogeneousRandomMeasure_const_eq_binomialRandom]
  have hset : {G : SimpleGraph V | IsSplitFace G P U} =
      {G | (∀ e ∈ samePairs P U, e ∈ G.edgeSet) ∧ (∀ e ∈ crossPairs P U, e ∉ G.edgeSet)} := by
    ext G; exact isSplitFace_iff G hPU
  rw [hset, measureReal_def, inhomogeneousRandomMeasure_cylinder _
    (fun e he => not_isDiag_of_mem_pairsIn (samePairs_subset he))
    (fun e he => not_isDiag_of_mem_pairsIn (crossPairs_subset_pairsIn hPU he))
    (disjoint_samePairs_crossPairs hPU), prod_const, prod_const,
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg p.2.1 _)
      (pow_nonneg (sub_nonneg.2 p.2.2) _)), card_samePairs hPU, card_crossPairs hPU]

/-- Two faces whose vertex sets share at most one vertex are independent. -/
theorem real_isSplitFace_inter_of_card_le_one (p : I) {P U P' U' : Finset V} (hPU : Disjoint P U)
    (hPU' : Disjoint P' U') (h : #((P ∪ U) ∩ (P' ∪ U')) ≤ 1) :
    (G(V, p)).real ({G | IsSplitFace G P U} ∩ {G | IsSplitFace G P' U'}) =
      (G(V, p)).real {G | IsSplitFace G P U} * (G(V, p)).real {G | IsSplitFace G P' U'} := by
  rw [← inhomogeneousRandomMeasure_const_eq_binomialRandom]
  let S : Bool → Finset (Sym2 V) := fun b => if b then pairsIn (P ∪ U) else pairsIn (P' ∪ U')
  let E : Bool → Set (SimpleGraph V) := fun b =>
    if b then {G | IsSplitFace G P U} else {G | IsSplitFace G P' U'}
  have hdisj : Pairwise fun i j => Disjoint (S i) (S j) := by
    have h0 : Disjoint (pairsIn (P ∪ U)) (pairsIn (P' ∪ U')) := by
      rw [Finset.disjoint_iff_inter_eq_empty, pairsIn_inter]
      exact pairsIn_eq_empty_of_card_le_one h
    rintro (_ | _) (_ | _) hij
    · exact absurd rfl hij
    · exact h0.symm
    · exact h0
    · exact absurd rfl hij
  have hS : ∀ i, ∀ e ∈ S i, ¬ e.IsDiag := by
    rintro (_ | _) e he <;> exact not_isDiag_of_mem_pairsIn he
  have hE : ∀ i G G', G.edgeSet ∩ (S i : Set (Sym2 V)) = G'.edgeSet ∩ (S i : Set (Sym2 V)) →
      G ∈ E i → G' ∈ E i := by
    rintro (_ | _) G G' hG
    · exact isSplitFace_congr hPU' hG
    · exact isSplitFace_congr hPU hG
  have := real_iInter_inhomogeneousRandomMeasure (fun _ => p) hdisj hS E hE
  rw [Fintype.prod_bool] at this
  have hi : (⋂ i, E i) = {G | IsSplitFace G P U} ∩ {G | IsSplitFace G P' U'} := by
    ext G; simp [E, Set.mem_iInter, Bool.forall_bool, and_comm]
  rw [hi] at this
  simpa [E] using this

/-! ### The count of faces of a given split and its moments -/

variable (V) in
/-- The pairs `(P, U)` of disjoint vertex sets of sizes `k` and `ℓ`. -/
def splitIdx (k ℓ : ℕ) : Finset (Finset V × Finset V) :=
  univ.filter fun x => #x.1 = k ∧ #x.2 = ℓ ∧ Disjoint x.1 x.2

theorem mem_splitIdx {k ℓ : ℕ} {x : Finset V × Finset V} :
    x ∈ splitIdx V k ℓ ↔ #x.1 = k ∧ #x.2 = ℓ ∧ Disjoint x.1 x.2 := by
  simp [splitIdx]

/-- The event that `x.1 ⊔ x.2` is a face. -/
def splitEvent (x : Finset V × Finset V) : Set (SimpleGraph V) := {G | IsSplitFace G x.1 x.2}

/-- The number of faces of `Z̃(G)` with `k` plus and `ℓ` minus vertices. -/
def splitCount (k ℓ : ℕ) (G : SimpleGraph V) : ℝ :=
  ∑ x ∈ splitIdx V k ℓ, (splitEvent x).indicator 1 G

theorem splitCount_nonneg (k ℓ : ℕ) (G : SimpleGraph V) : 0 ≤ splitCount k ℓ G :=
  sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem card_splitIdx_le (k ℓ : ℕ) :
    (#(splitIdx V k ℓ) : ℝ) ≤ (Fintype.card V : ℝ) ^ (k + ℓ) := by
  have h : splitIdx V k ℓ ⊆ powersetCard k univ ×ˢ powersetCard ℓ univ := by
    intro x hx
    obtain ⟨h1, h2, -⟩ := mem_splitIdx.1 hx
    simp [h1, h2]
  have := card_le_card h
  rw [card_product, card_powersetCard, card_powersetCard, card_univ] at this
  calc (#(splitIdx V k ℓ) : ℝ) ≤ ((Fintype.card V).choose k * (Fintype.card V).choose ℓ : ℕ) := by
        exact_mod_cast this
    _ ≤ ((Fintype.card V ^ k * Fintype.card V ^ ℓ : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul (Nat.choose_le_pow _ _) (Nat.choose_le_pow _ _)
    _ = (Fintype.card V : ℝ) ^ (k + ℓ) := by push_cast; ring

theorem card_splitIdx_ge (k ℓ : ℕ) (hn : 4 * (k + ℓ) ≤ Fintype.card V) :
    ((Fintype.card V : ℝ) / 4) ^ (k + ℓ) / (k.factorial * ℓ.factorial) ≤ #(splitIdx V k ℓ) := by
  set n := Fintype.card V
  obtain ⟨L, -, hL⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := n / 2)
    (by rw [card_univ]; omega)
  have hR : #(univ \ L) = n - n / 2 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, hL]
  have h : powersetCard k L ×ˢ powersetCard ℓ (univ \ L) ⊆ splitIdx V k ℓ := by
    intro x hx
    simp only [mem_product, mem_powersetCard] at hx
    exact mem_splitIdx.2 ⟨hx.1.2, hx.2.2, Finset.disjoint_of_subset_left hx.1.1
      (Finset.disjoint_of_subset_right hx.2.1 disjoint_sdiff)⟩
  have hc := card_le_card h
  rw [card_product, card_powersetCard, card_powersetCard, hL, hR] at hc
  have h1 := Nat.pow_le_choose (α := ℝ) k (n / 2)
  have h2 := Nat.pow_le_choose (α := ℝ) ℓ (n - n / 2)
  have hk : (n : ℝ) / 4 ≤ ((n / 2 + 1 - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    have : ((n / 2 : ℕ) : ℝ) ≥ (n : ℝ) / 2 - 1 := by
      have := Nat.div_add_mod n 2
      have h2' : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) + ((n % 2 : ℕ) : ℝ) := by exact_mod_cast this.symm
      have : ((n % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : n % 2 ≤ 1)
      linarith
    have : (4 * (k + ℓ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast; nlinarith
  have hl : (n : ℝ) / 4 ≤ ((n - n / 2 + 1 - ℓ : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub (by omega)]
    have : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]; exact_mod_cast Nat.div_mul_le_self n 2
    have : (4 * (k + ℓ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast; nlinarith
  have hk0 : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hl0 : (0 : ℝ) < ℓ.factorial := by exact_mod_cast ℓ.factorial_pos
  have hn0 : (0 : ℝ) ≤ (n : ℝ) / 4 := by positivity
  calc ((n : ℝ) / 4) ^ (k + ℓ) / (k.factorial * ℓ.factorial)
      = ((n : ℝ) / 4) ^ k / k.factorial * (((n : ℝ) / 4) ^ ℓ / ℓ.factorial) := by
        rw [pow_add]; field_simp
    _ ≤ ((n / 2 + 1 - k : ℕ) : ℝ) ^ k / k.factorial *
          (((n - n / 2 + 1 - ℓ : ℕ) : ℝ) ^ ℓ / ℓ.factorial) := by gcongr
    _ ≤ ((n / 2).choose k : ℝ) * ((n - n / 2).choose ℓ : ℝ) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ ≤ #(splitIdx V k ℓ) := by exact_mod_cast hc

theorem integral_splitCount (p : I) (k ℓ : ℕ) :
    ∫ G, splitCount k ℓ G ∂(G(V, p)) =
      #(splitIdx V k ℓ) * ((p : ℝ) ^ (k.choose 2 + ℓ.choose 2) * (1 - p) ^ (k * ℓ)) := by
  rw [show (fun G => splitCount k ℓ G) =
      fun G => ∑ x ∈ splitIdx V k ℓ, (splitEvent x).indicator (1 : SimpleGraph V → ℝ) G from rfl,
    PaperLib.ProbabilityTheory.integral_sum_indicator_one _ _ _
      (fun _ _ => measurableSet_graph _), ← nsmul_eq_mul]
  rw [← sum_const]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨h1, h2, hd⟩ := mem_splitIdx.1 hx
  rw [splitEvent, real_isSplitFace p hd, h1, h2]

theorem memLp_splitCount (p : I) (k ℓ : ℕ) : MemLp (splitCount k ℓ) 2 (G(V, p)) :=
  memLp_finsetSum _ fun _ _ =>
    (memLp_const (1 : ℝ)).indicator (measurableSet_graph _).nullMeasurableSet

omit [Fintype V] in
/-- The pairs of a face of the split `y` that lie inside a set `S`. -/
theorem card_samePairs_inter_pairsIn_le {K : ℕ} {P U S : Finset V} (hPU : Disjoint P U)
    (hP : #P ≤ K) (hU : #U ≤ K) :
    2 * #(samePairs P U ∩ pairsIn S) ≤ #((P ∪ U) ∩ S) * (K - 1) := by
  have hsub : samePairs P U ∩ pairsIn S ⊆ pairsIn (P ∩ S) ∪ pairsIn (U ∩ S) := by
    rw [samePairs, union_inter_distrib_right, pairsIn_inter, pairsIn_inter]
  have hcard := card_le_card hsub
  have hu := card_union_le (pairsIn (P ∩ S)) (pairsIn (U ∩ S))
  rw [card_pairsIn, card_pairsIn] at hu
  have hPS : #(P ∩ S) ≤ K := (card_le_card inter_subset_left).trans hP
  have hUS : #(U ∩ S) ≤ K := (card_le_card inter_subset_left).trans hU
  have hsplit : #((P ∪ U) ∩ S) = #(P ∩ S) + #(U ∩ S) := by
    rw [union_inter_distrib_right, card_union_of_disjoint
      (Finset.disjoint_of_subset_left inter_subset_left
        (Finset.disjoint_of_subset_right inter_subset_left hPU))]
  have key : ∀ j : ℕ, j ≤ K → 2 * j.choose 2 ≤ j * (K - 1) := by
    intro j hj
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self j).two_dvd]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [hsplit, add_mul]
  have := key _ hPS
  have := key _ hUS
  omega

/-- **Second moment.** The variance of the count of faces of split `(k, ℓ)` is at most its mean
plus, for every pair of faces whose vertex sets share at least two vertices, the probability that
all pairs required by either of them are edges. -/
theorem variance_splitCount_le (p : I) (k ℓ : ℕ) :
    Var[splitCount k ℓ; G(V, p)] ≤ ∑ x ∈ splitIdx V k ℓ, (G(V, p)).real (splitEvent x) +
      ∑ x ∈ splitIdx V k ℓ, ∑ y ∈ splitIdx V k ℓ,
        if 2 ≤ #((x.1 ∪ x.2) ∩ (y.1 ∪ y.2)) then
          (p : ℝ) ^ #(samePairs x.1 x.2 ∪ samePairs y.1 y.2) else 0 := by
  have hv := variance_sum_indicator_one_le (P := G(V, p)) (splitIdx V k ℓ)
    (A := splitEvent) (fun _ _ => measurableSet_graph _)
  refine hv.trans (add_le_add_right (sum_le_sum fun x hx => ?_) _)
  obtain ⟨-, -, hx'⟩ := mem_splitIdx.1 hx
  have hle : ∀ y ∈ splitIdx V k ℓ,
      (G(V, p)).real (splitEvent x ∩ splitEvent y) -
        (G(V, p)).real (splitEvent x) * (G(V, p)).real (splitEvent y) ≤
      if 2 ≤ #((x.1 ∪ x.2) ∩ (y.1 ∪ y.2)) then
        (p : ℝ) ^ #(samePairs x.1 x.2 ∪ samePairs y.1 y.2) else 0 := by
    intro y hy
    obtain ⟨-, -, hy'⟩ := mem_splitIdx.1 hy
    split_ifs with h
    · have hsub : splitEvent x ∩ splitEvent y ⊆
          {G | ∀ e ∈ samePairs x.1 x.2 ∪ samePairs y.1 y.2, e ∈ G.edgeSet} := by
        rintro G ⟨hGx, hGy⟩ e he
        rcases mem_union.1 he with he | he
        · exact ((isSplitFace_iff G hx').1 hGx).1 e he
        · exact ((isSplitFace_iff G hy').1 hGy).1 e he
      have h1 := measureReal_mono (μ := G(V, p)) hsub (measure_ne_top _ _)
      rw [real_forall_mem_edgeSet p (fun e he => by
        rcases mem_union.1 he with he | he <;>
          exact not_isDiag_of_mem_pairsIn (samePairs_subset he))] at h1
      have h2 : 0 ≤ (G(V, p)).real (splitEvent x) * (G(V, p)).real (splitEvent y) :=
        mul_nonneg measureReal_nonneg measureReal_nonneg
      linarith
    · have := real_isSplitFace_inter_of_card_le_one p hx' hy' (by omega)
      simp only [splitEvent] at this ⊢
      rw [this, sub_self]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun y => y ≠ x) _)
    fun y _ _ => by split_ifs <;> first | exact le_rfl | exact pow_nonneg p.2.1 _)
  convert sum_le_sum fun y hy => hle y (mem_filter.1 hy).1 using 1
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

/-- The vertex sets of the faces of split `(k, ℓ)` meeting a fixed set `S` in exactly `s`
vertices: at most `4^{|S|} (2n)^{k + ℓ − s}` of them. -/
theorem card_splitIdx_inter_eq_le (k ℓ s : ℕ) (S : Finset V) :
    #((splitIdx V k ℓ).filter fun y => #(S ∩ (y.1 ∪ y.2)) = s) ≤
      4 ^ #S * (2 * Fintype.card V) ^ (k + ℓ - s) := by
  let f : Finset V × Finset V → (Finset V × Finset V) × Finset (V ⊕ V) :=
    fun y => ((y.1 ∩ S, y.2 ∩ S), (y.1 \ S).disjSum (y.2 \ S))
  have hmaps : ∀ y ∈ (splitIdx V k ℓ).filter (fun y => #(S ∩ (y.1 ∪ y.2)) = s),
      f y ∈ (S.powerset ×ˢ S.powerset) ×ˢ powersetCard (k + ℓ - s) univ := by
    intro y hy
    obtain ⟨hy, hs⟩ := mem_filter.1 hy
    rw [inter_comm] at hs
    obtain ⟨h1, h2, hd⟩ := mem_splitIdx.1 hy
    simp only [f, mem_product, mem_powerset, inter_subset_right, true_and, mem_powersetCard,
      subset_univ, card_disjSum]
    have e1 : #(y.1 \ S) + #(y.1 ∩ S) = k := by rw [card_sdiff_add_card_inter, h1]
    have e2 : #(y.2 \ S) + #(y.2 ∩ S) = ℓ := by rw [card_sdiff_add_card_inter, h2]
    have e3 : #((y.1 ∪ y.2) ∩ S) = #(y.1 ∩ S) + #(y.2 ∩ S) := by
      rw [union_inter_distrib_right, card_union_of_disjoint
        (Finset.disjoint_of_subset_left inter_subset_left
          (Finset.disjoint_of_subset_right inter_subset_left hd))]
    omega
  have hinj : Set.InjOn f ((splitIdx V k ℓ).filter fun y => #(S ∩ (y.1 ∪ y.2)) = s) := by
    intro y _ y' _ h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h4 := congrArg Finset.toLeft h3
    have h5 := congrArg Finset.toRight h3
    simp only [toLeft_disjSum, toRight_disjSum] at h4 h5
    ext1
    · rw [← sdiff_union_inter y.1 S, ← sdiff_union_inter y'.1 S, h1, h4]
    · rw [← sdiff_union_inter y.2 S, ← sdiff_union_inter y'.2 S, h2, h5]
  have hc := card_le_card_of_injOn f hmaps hinj
  rw [card_product, card_product, card_powerset, card_powersetCard, card_univ,
    Fintype.card_sum] at hc
  calc _ ≤ 2 ^ #S * 2 ^ #S * (Fintype.card V + Fintype.card V).choose (k + ℓ - s) := hc
    _ ≤ 4 ^ #S * (2 * Fintype.card V) ^ (k + ℓ - s) := by
        rw [← mul_pow, ← two_mul]
        exact Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)

end RandomInvolution
