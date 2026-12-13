module

public import RandomInvolution.AuxModel

/-!
# The law of the common link: the graph on the common neighbours is distributed as `H`

§4 of arXiv:2210.11316, before Definition 15: for a signed vertex set `{+v₁, …, +v_k, −u₁, …, −u_ℓ}`
of `Z̃(G)` without antipodal pair, the graph induced on its common neighbours is the graph on
`A ∪ B`, where `A` is the set of common neighbours of the `v_i` that are not adjacent to any `u_j`
(the plus vertices of the link), `B` the set of common neighbours of the `u_j` that are not
adjacent to any `v_i` (the minus vertices), with the edges of `G` inside `A` and inside `B` and the
non-edges of `G` between `A` and `B`. For `G ∼ G(n, p)` this graph "is distributed as
`H(n − k − ℓ, p^k (1 − p)^ℓ, p^ℓ (1 − p)^k, p)`".

* `Rest P U`: the ground set `V ∖ (P ∪ U)` (`P` the plus part, `U` the minus part);
* `slotOf P U a`, `linkSlot G P U w`: the slot of `w` (`A`, `B` or `out`);
* `linkGraph G P U`: the graph on `Rest P U` described above (edges only inside `A ∪ B`);
* `linkData G P U`: the pair (slots, graph), an outcome of the model `H`;
* `map_linkData_binomialRandom`: **the law identity**: the image of `G(V, p)` under `linkData`
  is `H(Rest P U, p^k (1 − p)^ℓ, p^ℓ (1 − p)^k, p, p, 1 − p)`, for disjoint `P`, `U` with
  `P ∪ U ≠ ∅`.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace RandomInvolution

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval Finset TopComb.RandomGraph

variable {V : Type} [Fintype V]

/-- The ground set `V ∖ (P ∪ U)` of the common link of a signed set with plus part `P` and minus
part `U`. -/
abbrev Rest (P U : Finset V) := {w : V // w ∉ P ∪ U}

/-- The slot of a vertex whose adjacency to `P ∪ U` is `a`: `A` if it is adjacent to all of `P` and
to none of `U`, `B` if it is adjacent to all of `U` and to none of `P`, `out` otherwise. -/
def slotOf (P U : Finset V) (a : V → Prop) : Slot :=
  if (∀ v ∈ P, a v) ∧ (∀ u ∈ U, ¬ a u) then .A
  else if (∀ u ∈ U, a u) ∧ (∀ v ∈ P, ¬ a v) then .B else .out

theorem slotOf_congr (P U : Finset V) {a a' : V → Prop} (h : ∀ x ∈ P ∪ U, a x ↔ a' x) :
    slotOf P U a = slotOf P U a' := by
  have hP : ∀ x ∈ P, a x ↔ a' x := fun x hx => h x (mem_union_left _ hx)
  have hU : ∀ x ∈ U, a x ↔ a' x := fun x hx => h x (mem_union_right _ hx)
  have h1 : ((∀ v ∈ P, a v) ∧ (∀ u ∈ U, ¬ a u)) ↔ ((∀ v ∈ P, a' v) ∧ (∀ u ∈ U, ¬ a' u)) :=
    and_congr (forall₂_congr fun v hv => hP v hv) (forall₂_congr fun u hu => not_congr (hU u hu))
  have h2 : ((∀ u ∈ U, a u) ∧ (∀ v ∈ P, ¬ a v)) ↔ ((∀ u ∈ U, a' u) ∧ (∀ v ∈ P, ¬ a' v)) :=
    and_congr (forall₂_congr fun u hu => hU u hu) (forall₂_congr fun v hv => not_congr (hP v hv))
  unfold slotOf
  rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl]

theorem slotOf_eq_A_iff (P U : Finset V) (a : V → Prop) :
    slotOf P U a = .A ↔ (∀ v ∈ P, a v) ∧ (∀ u ∈ U, ¬ a u) := by
  unfold slotOf
  split_ifs with h1 h2 <;> simp_all

theorem slotOf_eq_B_iff {P U : Finset V} (hne : (P ∪ U).Nonempty) (a : V → Prop) :
    slotOf P U a = .B ↔ (∀ u ∈ U, a u) ∧ (∀ v ∈ P, ¬ a v) := by
  unfold slotOf
  split_ifs with h1 h2
  · simp only [false_iff]
    rintro ⟨hU, hP⟩
    obtain ⟨x, hx⟩ := hne
    rcases mem_union.mp hx with hx | hx
    · exact hP x hx (h1.1 x hx)
    · exact h1.2 x hx (hU x hx)
  · simpa using h2
  · simpa using h2

/-- Adjacency in the common link, given the slots of the endpoints and whether the pair is an
edge of `G`: an edge of `G` inside `A` or inside `B`, a non-edge between `A` and `B`. -/
def slotAdj : Slot → Slot → Prop → Prop
  | .A, .A, b => b
  | .B, .B, b => b
  | .A, .B, b => ¬ b
  | .B, .A, b => ¬ b
  | _, _, _ => False

theorem slotAdj_comm (a b : Slot) (c : Prop) : slotAdj a b c ↔ slotAdj b a c := by
  cases a <;> cases b <;> rfl

theorem slotAdj_congr (a b : Slot) {c c' : Prop} (h : c ↔ c') : slotAdj a b c ↔ slotAdj a b c' := by
  cases a <;> cases b <;> simp [slotAdj, h]

variable (G : SimpleGraph V) (P U : Finset V)

/-- The slot of `w` in the common link of `P ∪ U` (plus part `P`, minus part `U`). -/
def linkSlot (w : V) : Slot := slotOf P U fun x => G.Adj x w

/-- The graph of the common link on the ground set `V ∖ (P ∪ U)`: edges of `G` inside `A` and
inside `B`, non-edges of `G` between `A` and `B`, nothing at the vertices left out. -/
def linkGraph : SimpleGraph (Rest P U) where
  Adj w w' := w ≠ w' ∧ slotAdj (linkSlot G P U w) (linkSlot G P U w') (G.Adj w w')
  symm := ⟨fun _ _ h =>
    ⟨h.1.symm, (slotAdj_comm _ _ _).mp ((slotAdj_congr _ _ (G.adj_comm _ _)).mp h.2)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The common link of `P ∪ U` as an outcome of the model `H`. -/
def linkData : (Rest P U → Slot) × SimpleGraph (Rest P U) :=
  (fun w => linkSlot G P U w, linkGraph G P U)

/-- The adjacency of the link graph with prescribed slots `τ`, as a predicate on pairs. -/
def linkEdge (τ : Rest P U → Slot) : Sym2 (Rest P U) → Prop :=
  Sym2.lift ⟨fun u v => slotAdj (τ u) (τ v) (G.Adj u v),
    fun _ _ => propext ((slotAdj_comm _ _ _).trans (slotAdj_congr _ _ (G.adj_comm _ _)))⟩

theorem linkData_eq_iff (τ : Rest P U → Slot) (H : SimpleGraph (Rest P U)) :
    linkData G P U = (τ, H) ↔ (∀ w : Rest P U, linkSlot G P U w = τ w) ∧
      ∀ e : {e : Sym2 (Rest P U) // ¬ e.IsDiag}, (e.1 ∈ H.edgeSet ↔ linkEdge G P U τ e.1) := by
  constructor
  · intro h
    simp only [linkData, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨fun w => rfl, ?_⟩
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa using he
      simp [linkGraph, linkEdge, huv]
  · rintro ⟨h1, h2⟩
    have hτ : (fun w : Rest P U => linkSlot G P U w) = τ := funext h1
    simp only [linkData, Prod.mk.injEq]
    refine ⟨hτ, ?_⟩
    ext u v
    by_cases huv : u = v
    · subst huv; simp
    have := h2 ⟨s(u, v), by simpa using huv⟩
    simp only [mem_edgeSet, linkEdge, Sym2.lift_mk] at this
    simp only [linkGraph, ne_eq, huv, not_false_eq_true, true_and, this]
    rw [← hτ]

variable {G P U}

/-! ### The law identity -/

omit [Fintype V] in
/-- Two graphs that agree on a set of pairs agree on each pair in it. -/
theorem adj_iff_of_inter_eq {G G' : SimpleGraph V} {S : Set (Sym2 V)}
    (h : G.edgeSet ∩ S = G'.edgeSet ∩ S) {x y : V} (hs : s(x, y) ∈ S) :
    G.Adj x y ↔ G'.Adj x y := by
  have := congrArg (s(x, y) ∈ ·) h
  simp only [Set.mem_inter_iff, mem_edgeSet, hs, and_true, eq_iff_iff] at this
  exact this

/-- `p^k (1 - p)^ℓ + p^ℓ (1 - p)^k ≤ 1` for `k + ℓ ≥ 1`. -/
theorem pA_add_pB_le_one (p : I) {k ℓ : ℕ} (hkl : 1 ≤ k + ℓ) :
    (p : ℝ) ^ k * (1 - p) ^ ℓ + (p : ℝ) ^ ℓ * (1 - p) ^ k ≤ 1 := by
  have key : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y = 1 → ∀ k ℓ : ℕ, k ≤ ℓ → 1 ≤ k + ℓ →
      x ^ k * y ^ ℓ + x ^ ℓ * y ^ k ≤ 1 := by
    intro x y hx hy hxy k ℓ hkl h1
    have hx1 : x ≤ 1 := by linarith
    have hy1 : y ≤ 1 := by linarith
    have hxy1 : x * y ≤ 1 := by nlinarith
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkl
    have hsplit : x ^ k * y ^ (k + j) + x ^ (k + j) * y ^ k = (x * y) ^ k * (y ^ j + x ^ j) := by
      ring
    rw [hsplit]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have hk : 1 ≤ k := by omega
      have h4 : 4 * (x * y) ≤ 1 := by nlinarith [sq_nonneg (x - y)]
      calc (x * y) ^ k * (y ^ 0 + x ^ 0) = 2 * (x * y) ^ k := by ring
        _ ≤ 2 * (x * y) := by gcongr; exact pow_le_of_le_one (by positivity) hxy1 (by omega)
        _ ≤ 1 := by linarith
    · calc (x * y) ^ k * (y ^ j + x ^ j) ≤ 1 * (y + x) := by
            gcongr
            · exact pow_le_one₀ (by positivity) hxy1
            · exact pow_le_of_le_one hy hy1 (by omega)
            · exact pow_le_of_le_one hx hx1 (by omega)
        _ = 1 := by linarith
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  have hp1 : (0 : ℝ) ≤ 1 - p := sub_nonneg.mpr p.2.2
  rcases le_total k ℓ with h | h
  · exact key _ _ hp0 hp1 (by ring) k ℓ h hkl
  · have := key _ _ hp0 hp1 (by ring) ℓ k h (by omega)
    linarith

section Law

variable (p : I) (P U)

/-- The slot probabilities of the common link. -/
theorem linkSlot_real (hPU : Disjoint P U) (hne : (P ∪ U).Nonempty) (w : V) (hw : w ∉ P ∪ U)
    (s : Slot) :
    (inhomogeneousRandomMeasure V fun _ => p).real {G | linkSlot G P U w = s} =
      slotProb ((p : ℝ) ^ #P * (1 - p) ^ #U) ((p : ℝ) ^ #U * (1 - p) ^ #P) s := by
  set μ := inhomogeneousRandomMeasure V fun _ => p
  have hinj : ∀ T : Finset V, Set.InjOn (fun v => s(v, w)) (T : Set V) := by
    intro T a _ b _ h
    rcases (by simpa using h : a = b ∨ a = w ∧ w = b) with h | ⟨h1, h2⟩
    · exact h
    · exact h1.trans h2
  have hinjP := hinj P
  have hinjU := hinj U
  have hndP : ∀ e ∈ P.image (fun v => s(v, w)), ¬ e.IsDiag := by
    intro e he
    obtain ⟨v, hv, rfl⟩ := mem_image.mp he
    simpa using fun h : v = w => hw (h ▸ mem_union_left _ hv)
  have hndU : ∀ e ∈ U.image (fun v => s(v, w)), ¬ e.IsDiag := by
    intro e he
    obtain ⟨v, hv, rfl⟩ := mem_image.mp he
    simpa using fun h : v = w => hw (h ▸ mem_union_right _ hv)
  have hdisj : Disjoint (P.image (fun v => s(v, w))) (U.image (fun v => s(v, w))) := by
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨a, ha, rfl⟩ := mem_image.mp he
    obtain ⟨b, hb, hab⟩ := mem_image.mp he'
    have : b = a := by
      rcases (by simpa using hab : b = a ∨ b = w ∧ w = a) with h | ⟨h1, h2⟩
      · exact h
      · exact h1.trans h2
    exact Finset.disjoint_left.mp hPU ha (this ▸ hb)
  have hA : μ.real {G | linkSlot G P U w = .A} = (p : ℝ) ^ #P * (1 - p) ^ #U := by
    have h := inhomogeneousRandomMeasure_cylinder (fun _ => p) hndP hndU hdisj
    have hset : {G : SimpleGraph V | linkSlot G P U w = .A} =
        {G | (∀ e ∈ P.image (fun v => s(v, w)), e ∈ G.edgeSet) ∧
          ∀ e ∈ U.image (fun v => s(v, w)), e ∉ G.edgeSet} := by
      ext G
      simp [linkSlot, slotOf_eq_A_iff]
    rw [measureReal_def, hset, h, prod_image hinjP, prod_image hinjU, ENNReal.toReal_ofReal]
    · simp
    · exact mul_nonneg (prod_nonneg fun _ _ => p.2.1)
        (prod_nonneg fun _ _ => sub_nonneg.mpr p.2.2)
  have hB : μ.real {G | linkSlot G P U w = .B} = (p : ℝ) ^ #U * (1 - p) ^ #P := by
    have h := inhomogeneousRandomMeasure_cylinder (fun _ => p) hndU hndP hdisj.symm
    have hset : {G : SimpleGraph V | linkSlot G P U w = .B} =
        {G | (∀ e ∈ U.image (fun v => s(v, w)), e ∈ G.edgeSet) ∧
          ∀ e ∈ P.image (fun v => s(v, w)), e ∉ G.edgeSet} := by
      ext G
      simp [linkSlot, slotOf_eq_B_iff hne]
    rw [measureReal_def, hset, h, prod_image hinjU, prod_image hinjP, ENNReal.toReal_ofReal]
    · simp
    · exact mul_nonneg (prod_nonneg fun _ _ => p.2.1)
        (prod_nonneg fun _ _ => sub_nonneg.mpr p.2.2)
  cases s with
  | A => exact hA
  | B => exact hB
  | out =>
    have hset : {G : SimpleGraph V | linkSlot G P U w = .out} =
        ({G | linkSlot G P U w = .A} ∪ {G | linkSlot G P U w = .B})ᶜ := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union]
      cases linkSlot G P U w <;> simp
    have hd : Disjoint {G : SimpleGraph V | linkSlot G P U w = .A}
        {G | linkSlot G P U w = .B} := by
      rw [Set.disjoint_left]
      intro G h1 h2
      simp only [Set.mem_ofPred_eq] at h1 h2
      rw [h1] at h2
      exact Slot.noConfusion h2
    rw [hset, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet,
      measureReal_union hd (Set.toFinite _).measurableSet, hA, hB]
    simp only [slotProb]
    ring

/-- The probability of the edge condition of the common link on a pair `s(u, v)`. -/
theorem linkEdge_real (τ : Rest P U → Slot) (H : SimpleGraph (Rest P U)) (u v : Rest P U)
    (huv : u ≠ v) :
    (inhomogeneousRandomMeasure V fun _ => p).real
        {G | s(u, v) ∈ H.edgeSet ↔ linkEdge G P U τ s(u, v)} =
      if s(u, v) ∈ H.edgeSet then (edgeProb τ p p (σ p) s(u, v) : ℝ)
      else 1 - (edgeProb τ p p (σ p) s(u, v) : ℝ) := by
  set μ := inhomogeneousRandomMeasure V fun _ => p
  have hne : ¬ (s(u.1, v.1)).IsDiag := by simpa [Subtype.ext_iff] using huv
  have hE : μ.real {G | G.Adj u.1 v.1} = p := by
    have := inhomogeneousRandomMeasure_real_edge_mem (V := V) (fun _ => p) hne
    simpa using this
  have hN : μ.real {G | ¬ G.Adj u.1 v.1} = 1 - p := by
    rw [← hE, ← probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
    rfl
  simp only [linkEdge, Sym2.lift_mk, edgeProb_mk, mem_edgeSet]
  by_cases hH : H.Adj u v <;> cases hu : τ u <;> cases hv : τ v <;>
    simp [hH, slotAdj, slotEdge, hE, hN, unitInterval.coe_symm_eq]

/-- **The law identity** (§4 of arXiv:2210.11316). For disjoint `P` (plus part, `k = |P|`) and `U`
(minus part, `ℓ = |U|`) with `P ∪ U ≠ ∅`, the common link of `P ∪ U` in `Z̃(G)`, `G ∼ G(V, p)`, is
distributed as `H(V ∖ (P ∪ U), p^k (1 − p)^ℓ, p^ℓ (1 − p)^k, p, p, 1 − p)`. -/
theorem map_linkData_binomialRandom (hPU : Disjoint P U) (hne : (P ∪ U).Nonempty) :
    (G(V, p)).map (fun G => linkData G P U) =
      auxMeasure (Rest P U) ((p : ℝ) ^ #P * (1 - p) ^ #U) ((p : ℝ) ^ #U * (1 - p) ^ #P) p p
        (σ p) := by
  set pA := (p : ℝ) ^ #P * (1 - p) ^ #U
  set pB := (p : ℝ) ^ #U * (1 - p) ^ #P
  rw [← inhomogeneousRandomMeasure_const_eq_binomialRandom]
  set μ := inhomogeneousRandomMeasure V fun _ => p
  have hmeas : Measurable fun G : SimpleGraph V => linkData G P U := Measurable.of_discrete
  refine Measure.ext_of_singleton fun x => ?_
  obtain ⟨τ, H⟩ := x
  -- the blocks of pairs and the events
  let ι := Rest P U ⊕ {e : Sym2 (Rest P U) // ¬ e.IsDiag}
  let S : ι → Finset (Sym2 V) := fun i => match i with
    | .inl w => (P ∪ U).image fun x => s(x, w.1)
    | .inr e => {e.1.map Subtype.val}
  let E : ι → Set (SimpleGraph V) := fun i => match i with
    | .inl w => {G | linkSlot G P U w = τ w}
    | .inr e => {G | e.1 ∈ H.edgeSet ↔ linkEdge G P U τ e.1}
  have hS : ∀ i, ∀ e ∈ S i, ¬ e.IsDiag := by
    rintro (w | ⟨e, he⟩) f hf
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hf
      simpa using fun h : x = w.1 => w.2 (h ▸ hx)
    · rw [mem_singleton.mp hf, Sym2.isDiag_map Subtype.val_injective]
      exact he
  have hdisj : Pairwise fun i j => Disjoint (S i) (S j) := by
    have hmix : ∀ (w : Rest P U) (e : Sym2 (Rest P U)) (x : V), x ∈ P ∪ U →
        s(x, w.1) ≠ e.map Subtype.val := by
      intro w e x hx h
      induction e using Sym2.ind with
      | _ a b =>
        rw [Sym2.map_mk] at h
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [h1] at hx; exact a.2 hx
        · rw [h1] at hx; exact b.2 hx
    rintro (w | ⟨e, he⟩) (w' | ⟨e', he'⟩) hij
    · rw [Finset.disjoint_left]
      intro f hf hf'
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hf
      obtain ⟨y, hy, hxy⟩ := mem_image.mp hf'
      rcases Sym2.eq_iff.mp hxy with ⟨_, h⟩ | ⟨_, h2⟩
      · exact hij (congrArg Sum.inl (Subtype.ext h.symm))
      · rw [← h2] at hx; exact w'.2 hx
    · rw [Finset.disjoint_left]
      intro f hf hf'
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hf
      exact hmix w e' x hx (mem_singleton.mp hf')
    · rw [Finset.disjoint_left]
      intro f hf hf'
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hf'
      exact hmix w' e x hx (mem_singleton.mp hf)
    · rw [disjoint_singleton]
      intro h
      exact hij (congrArg Sum.inr (Subtype.ext (Sym2.map.injective Subtype.val_injective h)))
  have hE : ∀ i G G', G.edgeSet ∩ (S i : Set (Sym2 V)) = G'.edgeSet ∩ (S i : Set (Sym2 V)) →
      G ∈ E i → G' ∈ E i := by
    rintro (w | ⟨e, he⟩) G G' h hG
    · simp only [E, Set.mem_ofPred_eq, linkSlot] at hG ⊢
      rw [← hG]
      refine slotOf_congr P U fun x hx => (adj_iff_of_inter_eq h ?_).symm
      exact mem_coe.mpr (mem_image_of_mem _ hx)
    · simp only [E, Set.mem_ofPred_eq] at hG ⊢
      rw [hG]
      induction e using Sym2.ind with
      | _ a b =>
        simp only [linkEdge, Sym2.lift_mk]
        refine slotAdj_congr _ _ (adj_iff_of_inter_eq h ?_)
        simp [S]
  -- the event `linkData G = (τ, H)` is the intersection of the block events
  have hset : (fun G : SimpleGraph V => linkData G P U) ⁻¹' {(τ, H)} = ⋂ i, E i := by
    ext G
    simp only [Set.mem_preimage, Set.mem_singleton_iff, linkData_eq_iff, Set.mem_iInter]
    constructor
    · rintro ⟨h1, h2⟩ (w | e)
      · exact h1 w
      · exact h2 e
    · intro h
      exact ⟨fun w => h (.inl w), fun e => h (.inr e)⟩
  have hreal : μ.real ((fun G : SimpleGraph V => linkData G P U) ⁻¹' {(τ, H)}) =
      (∏ w, slotProb pA pB (τ w)) * inhomogeneousWeight (edgeProb τ p p (σ p)) H := by
    rw [hset, real_iInter_inhomogeneousRandomMeasure _ hdisj hS E hE, Fintype.prod_sum_type]
    congr 1
    · exact Fintype.prod_congr _ _ fun w : Rest P U =>
        linkSlot_real P U p hPU hne w.1 w.2 (τ w)
    · rw [inhomogeneousWeight_def,
        prod_subtype (nonDiagSym2Finset (Rest P U)) (fun e => mem_nonDiagSym2Finset_iff)]
      refine Fintype.prod_congr _ _ fun e => ?_
      obtain ⟨e, he⟩ := e
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by simpa using he
        exact linkEdge_real P U p τ H a b hab
  have hprod_nonneg : 0 ≤ ∏ w, slotProb pA pB (τ w) := by
    rw [← Fintype.prod_congr _ _ fun w : Rest P U => linkSlot_real P U p hPU hne w.1 w.2 (τ w)]
    exact prod_nonneg fun _ _ => measureReal_nonneg
  -- the right-hand side
  have hrhs : auxMeasure (Rest P U) pA pB p p (σ p) {(τ, H)} =
      ENNReal.ofReal (∏ w, slotProb pA pB (τ w)) *
        ENNReal.ofReal (inhomogeneousWeight (edgeProb τ p p (σ p)) H) := by
    rw [auxMeasure, FunLike.coe_sum, Finset.sum_apply, sum_eq_single τ]
    · rw [smul_apply, Measure.map_apply (measurable_pair τ) (measurableSet_aux _),
        smul_eq_mul]
      congr 1
      rw [← inhomogeneousRandomMeasure_singleton]
      congr 1
      ext G
      simp
    · intro τ' _ hτ'
      rw [smul_apply, Measure.map_apply (measurable_pair τ') (measurableSet_aux _),
        smul_eq_mul]
      have : (fun G : SimpleGraph (Rest P U) => ((τ', G) : (Rest P U → Slot) × _)) ⁻¹'
          {(τ, H)} = ∅ := by
        ext G
        simp [hτ']
      rw [this, measure_empty, mul_zero]
    · simp
  rw [Measure.map_apply hmeas (MeasurableSet.singleton _), hrhs, ← ENNReal.ofReal_mul hprod_nonneg,
    ← hreal, ofReal_measureReal (measure_ne_top _ _)]

end Law

end RandomInvolution
