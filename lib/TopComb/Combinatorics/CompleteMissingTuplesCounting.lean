module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Bounds
public import TopComb.Combinatorics.TuranSystem

/-!
# Missing edges in uniform hypergraphs without large cliques

A `k`-uniform hypergraph on a finite vertex set `V` is given by a set `E : Set (Finset V)`; only the
members of `E` with `k` elements are used. A set of vertices is a clique if all its `k`-subsets
belong to `E`. A complete `m`-tuple of missing edges consists of pairwise disjoint `k`-sets
`τ₁, …, τₘ` that do not belong to `E`, such that all transversals `{t₁, …, tₘ}` with `tᵢ ∈ τᵢ` are
cliques.

* `IsUniformClique E k S`: all `k`-subsets of `S` belong to `E`.
* `IsCompleteMissingTuple E k τ`: the sets `τ i` form a complete tuple of missing edges.
* `card_missingEdgeTuples_ge`: if there are neither large cliques nor complete `m`-tuples of missing
  edges, then every set of vertices of linear size contains a positive proportion of all `k`-tuples
  as missing edges.

A maximal family `T` of disjoint missing edges in a set `S` covers `S` up to a clique. If there are
no large cliques, then `T` has linear size. Among any `m` members of `T` there are `k` that are
crossed by a missing edge, that is, the crossed `k`-subfamilies form a Turán system on `T`.

The section on counting contains the bound `C(n, s) / C(r, s)` for Turán systems and two formulas
for sets of tuples. The results are used in `TopComb.Combinatorics.CompleteMissingTuples`.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

variable {V ι : Type*}

/-- `S` is a clique of the `k`-uniform hypergraph with edge set `E`: all `k`-subsets of `S` are
edges. -/
def IsUniformClique (E : Set (Finset V)) (k : ℕ) (S : Set V) : Prop :=
  ∀ e : Finset V, (e : Set V) ⊆ S → e.card = k → e ∈ E

/-- The sets `τ i` form a complete tuple of missing edges of the `k`-uniform hypergraph with edge
set `E`: they are pairwise disjoint `k`-sets outside `E`, and all their transversals are cliques. -/
structure IsCompleteMissingTuple (E : Set (Finset V)) (k : ℕ) (τ : ι → Finset V) : Prop where
  /-- All members have `k` elements. -/
  card_eq : ∀ i, (τ i).card = k
  /-- The members are missing edges. -/
  notMem : ∀ i, τ i ∉ E
  /-- The members are pairwise disjoint. -/
  disjoint : ∀ i j, i ≠ j → Disjoint (τ i) (τ j)
  /-- All transversals are cliques. -/
  isUniformClique : ∀ t : ι → V, (∀ i, t i ∈ τ i) → IsUniformClique E k (Set.range t)

variable {E : Set (Finset V)} {k : ℕ}

theorem IsUniformClique.mono {S T : Set V} (h : IsUniformClique E k T) (hST : S ⊆ T) :
    IsUniformClique E k S := fun e he => h e (he.trans hST)

theorem isUniformClique_empty (hk : 0 < k) : IsUniformClique E k (∅ : Set V) := by
  intro e he hc
  rw [Set.subset_empty_iff, coe_eq_empty] at he
  simp [he] at hc
  omega

/-- A complete tuple of missing edges can be renumbered. -/
theorem IsCompleteMissingTuple.comp_equiv {ι' : Type*} {τ : ι → Finset V}
    (h : IsCompleteMissingTuple E k τ) (e : ι' ≃ ι) : IsCompleteMissingTuple E k (τ ∘ e) := by
  refine ⟨fun i => h.card_eq _, fun i => h.notMem _,
    fun i j hij => h.disjoint _ _ (e.injective.ne hij), fun t ht => ?_⟩
  have h1 := h.isUniformClique (t ∘ e.symm) fun i => by simpa using ht (e.symm i)
  rwa [e.symm.surjective.range_comp] at h1

/-! ### Counting -/

/-- A Turán system of `s`-sets for `r`-sets on `n ≥ r` points has at least `C(n, s) / C(r, s)`
members; in particular `s ≤ r`. -/
theorem IsTuranSystem.choose_le_card_mul_choose {α : Type*} [DecidableEq α] {X : Finset α}
    {r s : ℕ} {S : Finset (Finset α)} (h : IsTuranSystem X r s S) (hr : r ≤ X.card) :
    s ≤ r ∧ X.card.choose s ≤ S.card * r.choose s := by
  have hsr : s ≤ r := by
    obtain ⟨H, hH⟩ := powersetCard_nonempty.mpr hr
    obtain ⟨A, hA, hAH⟩ := h.2 H hH
    rw [← (mem_powersetCard.mp (h.1 hA)).2, ← (mem_powersetCard.mp hH).2]
    exact card_le_card hAH
  have h1 : X.card.choose r ≤ S.card * (X.card - s).choose (r - s) := by
    calc X.card.choose r = (powersetCard r X).card := (card_powersetCard _ _).symm
      _ ≤ (S.biUnion fun A => (powersetCard r X).filter (A ⊆ ·)).card := by
          refine card_le_card fun H hH => ?_
          obtain ⟨A, hA, hAH⟩ := h.2 H hH
          exact mem_biUnion.mpr ⟨A, hA, mem_filter.mpr ⟨hH, hAH⟩⟩
      _ ≤ ∑ A ∈ S, ((powersetCard r X).filter (A ⊆ ·)).card := card_biUnion_le
      _ = S.card * (X.card - s).choose (r - s) := by
          rw [sum_const_nat fun A hA => ?_]
          have hA' := mem_powersetCard.mp (h.1 hA)
          rw [card_filter_subset_powersetCard hA'.1 (hA'.2.trans_le hsr), hA'.2]
  have h2 := Nat.choose_mul (n := X.card) hsr
  have h3 : 0 < (X.card - s).choose (r - s) := Nat.choose_pos (by omega)
  refine ⟨hsr, Nat.le_of_mul_le_mul_right ?_ h3⟩
  calc _ = X.card.choose r * r.choose s := h2.symm
    _ ≤ S.card * (X.card - s).choose (r - s) * r.choose s := Nat.mul_le_mul_right _ h1
    _ = _ := by ring

/-- `(n / r) ^ r / r! ≤ C(n, r)` for `r ≤ n`. -/
theorem div_pow_div_factorial_le_choose {n r : ℕ} (h : r ≤ n) :
    ((n : ℝ) / r) ^ r / r.factorial ≤ n.choose r := by
  refine le_trans ?_ (Nat.pow_le_choose r n)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hn : (r : ℝ) ≤ n := by exact_mod_cast h
  have h1 : (n : ℝ) / r ≤ ((n + 1 - r : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), div_le_iff₀ (by linarith)]
    push_cast
    nlinarith
  gcongr

variable [Fintype V] [DecidableEq V]

/-- The number of tuples with one entry in a prescribed set. -/
theorem card_filter_apply_mem {κ : Type*} [Fintype κ] [DecidableEq κ] (z : κ) (S : Finset V) :
    (univ.filter fun x : κ → V => x z ∈ S).card
      = S.card * Fintype.card V ^ (Fintype.card κ - 1) := by
  have h : (univ.filter fun x : κ → V => x z ∈ S)
      = Fintype.piFinset (Function.update (fun _ => univ) z S) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine ⟨fun hx c => ?_, fun hx => by simpa using hx z⟩
    rcases eq_or_ne c z with rfl | hc
    · simpa using hx
    · simp [hc]
  rw [h, Fintype.card_piFinset]
  have h2 : ∀ c, (Function.update (fun _ => (univ : Finset V)) z S c).card
      = Function.update (fun _ => Fintype.card V) z S.card c := by
    intro c
    rcases eq_or_ne c z with rfl | hc
    · simp
    · simp [hc]
  rw [prod_congr rfl fun c _ => h2 c, prod_update_of_mem (mem_univ z)]
  simp [card_sdiff]

/-- Double counting along one coordinate. -/
theorem sum_card_filter_update_mem {W : Type*} [Fintype W] [Fintype ι] [DecidableEq ι]
    [DecidableEq W] (i : ι) (B : Finset (ι → W)) :
    ∑ w : ι → W, (univ.filter fun x : W => Function.update w i x ∈ B).card
      = Fintype.card W * B.card := by
  rw [← card_sigma, ← card_univ (α := W), mul_comm, ← card_product]
  refine card_nbij' (fun p => (Function.update p.1 i p.2, p.1 i))
    (fun q => ⟨Function.update q.1 i q.2, q.1 i⟩) ?_ ?_ ?_ ?_
  · rintro ⟨w, x⟩ h
    simpa using h
  · rintro ⟨w, x⟩ h
    simpa using h
  · rintro ⟨w, x⟩ h
    simp
  · rintro ⟨w, x⟩ h
    simp

/-! ### Missing edges in a set of vertices -/

/-- The injective `k`-tuples of elements of `S` whose image is a missing edge. -/
def missingEdgeTuples (E : Set (Finset V)) (k : ℕ) (S : Finset V) : Finset (Fin k → V) := by
  classical
  exact univ.filter fun x => Function.Injective x ∧ univ.image x ∉ E ∧ ∀ c, x c ∈ S

theorem mem_missingEdgeTuples {S : Finset V} {x : Fin k → V} : x ∈ missingEdgeTuples E k S ↔
    Function.Injective x ∧ univ.image x ∉ E ∧ ∀ c, x c ∈ S := by
  classical
  simp [missingEdgeTuples]

/-- A set `S` contains a clique `K` and at least `C(t, k) / C(m, k)` tuples that form missing edges,
where `|S| ≤ |K| + k t`, if there is no complete `m`-tuple of missing edges and `t ≥ m`. In this
case `k ≤ m`. -/
theorem exists_isUniformClique_and_choose_le (hk : 0 < k) (m : ℕ)
    (hE : ¬ ∃ τ : Fin m → Finset V, IsCompleteMissingTuple E k τ) (S : Finset V) :
    ∃ (K : Finset V) (t : ℕ), IsUniformClique E k (K : Set V) ∧ S.card ≤ K.card + k * t ∧
      (m ≤ t → k ≤ m ∧ t.choose k ≤ (missingEdgeTuples E k S).card * m.choose k) := by
  classical
  -- a maximal family of pairwise disjoint missing edges in `S`
  let P : Finset (Finset V) → Prop := fun T =>
    (∀ e ∈ T, e ⊆ S ∧ e.card = k ∧ e ∉ E) ∧ ∀ e ∈ T, ∀ f ∈ T, e ≠ f → Disjoint e f
  obtain ⟨T, hT, hmax⟩ := (univ.filter P).exists_max_image card ⟨∅, by simp [P]⟩
  replace hT : P T := (mem_filter.mp hT).2
  refine ⟨S \ T.biUnion id, T.card, ?_, ?_, fun hmT => ?_⟩
  · -- the rest is a clique
    intro e he hek
    by_contra heE
    have he' : ∀ v ∈ e, v ∈ S ∧ ∀ f ∈ T, v ∉ f := by
      intro v hv
      simpa using he hv
    have hdis : ∀ f ∈ T, Disjoint e f := fun f hf =>
      disjoint_left.mpr fun v hv => (he' v hv).2 f hf
    have heT : e ∉ T := fun h => by
      rw [disjoint_self.mp (hdis e h)] at hek
      simp at hek
      omega
    have hP : P (insert e T) := by
      refine ⟨fun f hf => ?_, fun f hf g hg hfg => ?_⟩
      · rcases mem_insert.mp hf with rfl | hf'
        · exact ⟨fun v hv => (he' v hv).1, hek, heE⟩
        · exact hT.1 f hf'
      · rcases mem_insert.mp hf with h1 | h1 <;> rcases mem_insert.mp hg with h2 | h2
        · exact absurd (h1.trans h2.symm) hfg
        · exact h1 ▸ hdis g h2
        · exact h2 ▸ (hdis f h1).symm
        · exact hT.2 f h1 g h2 hfg
    have := hmax _ (mem_filter.mpr ⟨mem_univ _, hP⟩)
    rw [card_insert_of_notMem heT] at this
    omega
  · have h1 : (T.biUnion id).card ≤ T.card * k :=
      card_biUnion_le_card_mul _ _ _ fun e he => (hT.1 e he).2.1.le
    have h2 := le_card_sdiff (T.biUnion id) S
    rw [mul_comm k]
    omega
  · -- the `k`-subfamilies that are crossed by a missing edge
    let F : (Fin k → V) → Finset (Finset V) := fun x =>
      T.filter fun e => ∃ c, x c ∈ e
    have hsys : IsTuranSystem T m k
        (((missingEdgeTuples E k S).image F).filter fun A => A.card = k) := by
      refine ⟨fun A hA => ?_, fun H hH => ?_⟩
      · rw [mem_filter, mem_image] at hA
        obtain ⟨⟨x, -, rfl⟩, hc⟩ := hA
        exact mem_powersetCard.mpr ⟨filter_subset _ _, hc⟩
      · obtain ⟨hHT, hHm⟩ := mem_powersetCard.mp hH
        let u : Fin m ≃ H := (H.equivFinOfCardEq hHm).symm
        have huT : ∀ i, (u i : Finset V) ∈ T := fun i => hHT (u i).2
        have hu : ∀ i j, i ≠ j → Disjoint (u i : Finset V) (u j) := fun i j hij =>
          hT.2 _ (huT i) _ (huT j) fun h => hij (u.injective (Subtype.ext h))
        have hn : ∃ t : Fin m → V, (∀ i, t i ∈ (u i : Finset V)) ∧
            ¬ IsUniformClique E k (Set.range t) := by
          by_contra hcon
          push Not at hcon
          exact hE ⟨fun i => u i, fun i => (hT.1 _ (huT i)).2.1, fun i => (hT.1 _ (huT i)).2.2,
            hu, hcon⟩
        obtain ⟨t, ht, hncl⟩ := hn
        rw [IsUniformClique] at hncl
        push Not at hncl
        obtain ⟨e, he, hek, heE⟩ := hncl
        let x : Fin k → V := fun c => (e.equivFinOfCardEq hek).symm c
        have hxinj : Function.Injective x :=
          Subtype.val_injective.comp (Equiv.injective _)
        have hxe : univ.image x = e := by
          ext v
          simp only [mem_image, mem_univ, true_and, x]
          refine ⟨?_, fun hv => ⟨e.equivFinOfCardEq hek ⟨v, hv⟩, by simp⟩⟩
          rintro ⟨c, rfl⟩
          exact Subtype.property _
        have hxe' : ∀ c, x c ∈ e := fun c => Subtype.property _
        choose q hq using fun c => he (hxe' c)
        have hqinj : Function.Injective q := fun a b hab =>
          hxinj (by rw [← hq a, ← hq b, hab])
        have hFx : F x = univ.image fun c => (u (q c) : Finset V) := by
          ext f
          simp only [F, mem_filter, mem_image, mem_univ, true_and]
          constructor
          · rintro ⟨hf, c, hc⟩
            refine ⟨c, ?_⟩
            by_contra hne
            refine disjoint_left.mp (hT.2 _ (huT (q c)) f hf hne) ?_ hc
            rw [← hq c]
            exact ht _
          · rintro ⟨c, rfl⟩
            exact ⟨huT _, c, hq c ▸ ht _⟩
        refine ⟨F x, mem_filter.mpr ⟨mem_image_of_mem F (mem_missingEdgeTuples.mpr
          ⟨hxinj, hxe ▸ heE, fun c => ?_⟩), ?_⟩, ?_⟩
        · rw [← hq c]
          exact (hT.1 _ (huT _)).1 (ht _)
        · rw [hFx, card_image_of_injective _ (f := fun c => (u (q c) : Finset V))
            ((Subtype.val_injective.comp u.injective).comp hqinj), card_univ, Fintype.card_fin]
        · rw [hFx]
          intro f hf
          obtain ⟨c, -, rfl⟩ := mem_image.mp hf
          exact (u (q c)).2
    refine (hsys.choose_le_card_mul_choose hmT).imp_right fun h => h.trans
      (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans card_image_le))

/-- If `S` contains at least `δ n` of the `n` vertices, all cliques have fewer than `β n` vertices
with `β ≤ δ / (2 k)`, some clique has `m` vertices, and there is no complete `m`-tuple of missing
edges, then `k ≤ m` and a positive proportion of all `k`-tuples are missing edges in `S`. -/
theorem card_missingEdgeTuples_ge (hk : 0 < k) {m : ℕ}
    (hE : ¬ ∃ τ : Fin m → Finset V, IsCompleteMissingTuple E k τ) {δ β : ℝ} (hδ : 0 < δ)
    (hβ : β ≤ δ / (2 * k))
    (hcl : ∀ K : Finset V, IsUniformClique E k (K : Set V) → (K.card : ℝ) < β * Fintype.card V)
    (hm : ∃ K : Finset V, IsUniformClique E k (K : Set V) ∧ K.card = m) {S : Finset V}
    (hS : δ * Fintype.card V ≤ S.card) :
    k ≤ m ∧ (δ / (2 * k * k)) ^ k / (k.factorial * m.choose k) * (Fintype.card V : ℝ) ^ k
      ≤ (missingEdgeTuples E k S).card := by
  obtain ⟨K, t, hK, hSK, ht⟩ := exists_isUniformClique_and_choose_le hk m hE S
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hβ2 : δ / (2 * k) ≤ δ / 2 :=
    div_le_div_of_nonneg_left hδ.le (by norm_num) (by linarith)
  have ht1 : δ / (2 * k) * Fintype.card V ≤ t := by
    have h1 : (S.card : ℝ) ≤ K.card + k * t := by exact_mod_cast hSK
    have h2 : (K.card : ℝ) ≤ δ / 2 * Fintype.card V :=
      (hcl K hK).le.trans (by gcongr; linarith)
    have h3 : δ / 2 * Fintype.card V ≤ k * t := by linarith
    calc δ / (2 * k) * Fintype.card V = δ / 2 * Fintype.card V / k := by field_simp
      _ ≤ t := by rw [div_le_iff₀ hk0]; linarith
  have hmt : m ≤ t := by
    obtain ⟨M, hM, hMm⟩ := hm
    have h1 := hcl M hM
    rw [hMm] at h1
    have h2 : (m : ℝ) ≤ t := h1.le.trans (le_trans (by gcongr) ht1)
    exact_mod_cast h2
  obtain ⟨hkm, h4⟩ := ht hmt
  refine ⟨hkm, ?_⟩
  have hc : (0 : ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos hkm
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have h5 : (t.choose k : ℝ) ≤ (missingEdgeTuples E k S).card * m.choose k := by exact_mod_cast h4
  have h6 := div_pow_div_factorial_le_choose (hkm.trans hmt)
  have h7 : δ / (2 * k * k) * Fintype.card V ≤ t / k := by
    rw [le_div_iff₀ hk0]
    refine le_trans (le_of_eq ?_) ht1
    field_simp
  have h8 : (δ / (2 * k * k) * Fintype.card V) ^ k ≤ ((t : ℝ) / k) ^ k := by gcongr
  rw [mul_pow] at h8
  calc _ = (δ / (2 * k * k)) ^ k * (Fintype.card V : ℝ) ^ k / k.factorial / m.choose k := by
        field_simp
    _ ≤ ((t : ℝ) / k) ^ k / k.factorial / m.choose k := by gcongr
    _ ≤ _ := by
        rw [div_le_iff₀ hc]
        exact h6.trans h5

end TopComb
