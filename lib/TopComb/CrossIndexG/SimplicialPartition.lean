module

public import TopComb.CrossIndexG.Levels
public import TopComb.CrossIndexG.Bounds
public import TopComb.CrossIndexG.SimplicialComparison
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# The simplicial index as a partition, and graphs `K × G`

Results of V. Bui, H. R. Daneshpajouh, R. Karasev, *The mapping index through the lens of the
cross-index*, arXiv:2605.12909, Section 2.1, for an arbitrary group `G`.

* `sind_orderComplex_le_iff_partition`, `sind_orderComplex_eq_iff_partition`
  (**Proposition 2.4**): `sind Δ P ≤ m` iff there is a `G`-invariant partition
  `P = A_0 ⊔ ⋯ ⊔ A_m` (the level sets `levelSet lev hlev i` of an invariant
  `lev : P → Fin (m + 1)`) whose parts have cross-index at most `0` (`0`, or `-1` for an empty
  part); `sind Δ P` is the least such `m`. Compare Proposition 2.5
  (`xind_le_iff_exists_isXPartition`), where `lev` must in addition be monotone.
* **Proposition 2.3**: for a graph `K` and a nontrivial group `G`, the graph `K × G`
  (`graphTimes K G`, vertices `(k, h)`, edges `{(k, h), (k', h')}` for adjacent `k, k'`, `G` acting
  on the second coordinate) is a free `G`-complex (`isFreeAction_realization_graphTimes`) with
  `sind (K × G) = χ(K) - 1` (`sind_graphTimes_eq`), while `xind F(K × G) ≤ 1`
  (`xind_face_graphTimes_le_one`) and `ind (K × G) ≤ 1` (`gIndex_graphTimes_le_one`). For the
  complete graph on `n + 1` vertices `sind = n` (`sind_graphTimes_top`), so the gap
  `sind K - xind F(K)` is unbounded (`exists_sind_eq_xind_face_le_one`).
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open TauCeti.SetLike

namespace TopComb.CrossIndexG

attribute [local instance] AbstractSimplicialComplex.realizationMulAction faceMulActionPre
  covariantClass_face

/-! ### Proposition 2.4 -/

section Partition

variable {G : Type} [Group G] {P : Type*} [Preorder P] [MulAction G P]

/-- `Δ P` has an equivariant simplicial map to `E_m G` exactly when `P` has a `G`-invariant
partition into `m + 1` parts of cross-index at most `0`. -/
theorem mapsToE_orderComplex_iff_partition {m : ℕ} : MapsToE G (orderComplex P) m ↔
    ∃ (lev : P → Fin (m + 1)) (hlev : ∀ (g : G) p, lev (g • p) = lev p),
      ∀ i, xind G (levelSet lev hlev i) ≤ 0 := by
  classical
  constructor
  · rintro ⟨f, hf, hface⟩
    have hlev (g : G) (p : P) : (f (g • p)).1 = (f p).1 := by rw [hf]; rfl
    refine ⟨fun p => (f p).1, hlev, fun i => xind_le_zero_iff.mpr
      ⟨fun p => (f p.1).2, fun g p => ?_, fun p q hpq => ?_⟩⟩
    · change (f (g • p.1)).2 = g * (f p.1).2
      rw [hf]
      rfl
    · have hedge : ({p.1, q.1} : Finset P) ∈ orderComplex P :=
        (pair_mem_orderComplex_iff p.1 q.1).mpr (.inl hpq)
      have := hface _ hedge p.1 (by simp) q.1 (by simp) (p.2.trans q.2.symm)
      change (f p.1).2 = (f q.1).2
      rw [this]
  · rintro ⟨lev, hlev, hpart⟩
    choose s hs hc using fun i => xind_le_zero_iff.mp (hpart i)
    have key (i : Fin (m + 1)) (q : P) (h : lev q = i) :
        s (lev q) ⟨q, rfl⟩ = s i ⟨q, h⟩ := by
      subst h
      rfl
    refine ⟨fun p => ⟨lev p, s (lev p) ⟨p, rfl⟩⟩, fun g p => ?_, fun σ hσ v hv w hw hvw => ?_⟩
    · have h1 : s (lev (g • p)) ⟨g • p, rfl⟩ = g * s (lev p) ⟨p, rfl⟩ := by
        rw [key (lev p) (g • p) (hlev g p)]
        exact hs (lev p) g ⟨p, rfl⟩
      exact Sigma.ext (hlev g p) (heq_of_eq h1)
    · have hvw' : lev v = lev w := hvw
      have hS : s (lev v) ⟨v, rfl⟩ = s (lev w) ⟨w, rfl⟩ := by
        rw [key (lev w) v hvw']
        rcases le_or_le_of_mem_orderComplex hσ hv hw with h | h
        · exact hc (lev w) ⟨v, hvw'⟩ ⟨w, rfl⟩ h
        · exact (hc (lev w) ⟨w, rfl⟩ ⟨v, hvw'⟩ h).symm
      exact Sigma.ext hvw' (heq_of_eq hS)

/-- **Proposition 2.4** of arXiv:2605.12909: `sind Δ P ≤ m` iff there is a `G`-invariant partition
`P = A_0 ⊔ ⋯ ⊔ A_m` whose parts have cross-index at most `0`. -/
theorem sind_orderComplex_le_iff_partition {m : ℕ} : sind G (orderComplex P) ≤ m ↔
    ∃ (lev : P → Fin (m + 1)) (hlev : ∀ (g : G) p, lev (g • p) = lev p),
      ∀ i, xind G (levelSet lev hlev i) ≤ 0 :=
  sind_le_natCast_iff.trans mapsToE_orderComplex_iff_partition

/-- **Proposition 2.4** of arXiv:2605.12909, equality form: for a nonempty `P`, `sind Δ P = m` iff
`m` is the least number with a `G`-invariant partition into `m + 1` parts of cross-index at most
`0`. -/
theorem sind_orderComplex_eq_iff_partition [Nonempty P] {m : ℕ} :
    sind G (orderComplex P) = m ↔
      (∃ (lev : P → Fin (m + 1)) (hlev : ∀ (g : G) p, lev (g • p) = lev p),
        ∀ i, xind G (levelSet lev hlev i) ≤ 0) ∧
      ∀ k < m, ¬ ∃ (lev : P → Fin (k + 1)) (hlev : ∀ (g : G) p, lev (g • p) = lev p),
        ∀ i, xind G (levelSet lev hlev i) ≤ 0 := by
  simp only [← sind_orderComplex_le_iff_partition]
  have hne : sind G (orderComplex P) ≠ ⊥ := fun h =>
    not_isEmpty_of_nonempty P (sind_eq_bot_iff.mp h)
  constructor
  · rintro h
    refine ⟨h.le, fun k hk hle => ?_⟩
    rw [h] at hle
    have : m ≤ k := by exact_mod_cast hle
    omega
  · rintro ⟨h1, h2⟩
    refine le_antisymm h1 ?_
    obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp hne
    rw [← ha] at h1 h2 ⊢
    induction a using ENat.recTopCoe with
    | top =>
      have h1' : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ ((m : ℕ∞) : WithBot ℕ∞) := h1
      rw [WithBot.coe_le_coe] at h1'
      exact absurd h1' (by simp)
    | coe a =>
      have ham : a ≤ m := by exact_mod_cast h1
      by_contra hlt
      have : a < m := lt_of_le_of_ne ham fun h => hlt (by rw [← h]; norm_cast)
      exact h2 a this (by norm_cast)

end Partition

/-! ### Proposition 2.3: the graphs `K × G` -/

section Graph

variable {V : Type*} (K : SimpleGraph V) (G : Type)

/-- The graph `K × G` as a `1`-dimensional complex on `Σ _ : V, G` (pairs `(k, h)`): the faces are
the vertices and the edges `{(k, h), (k', h')}` with `k, k'` adjacent in `K`. -/
def graphTimes : AbstractSimplicialComplex (Σ _ : V, G) where
  faces := {σ | σ.Nonempty ∧ σ.card ≤ 2 ∧ ∀ x ∈ σ, ∀ y ∈ σ, x ≠ y → K.Adj x.1 y.1}
  isRelLowerSet_faces := fun {_} hσ =>
    ⟨hσ.1, fun _ hτσ hτ => ⟨hτ, (Finset.card_le_card hτσ).trans hσ.2.1,
      fun x hx y hy hxy => hσ.2.2 x (hτσ hx) y (hτσ hy) hxy⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, by simp, by simp⟩

variable {K G}

theorem mem_graphTimes_iff {σ : Finset (Σ _ : V, G)} : σ ∈ graphTimes K G ↔
    σ.Nonempty ∧ σ.card ≤ 2 ∧ ∀ x ∈ σ, ∀ y ∈ σ, x ≠ y → K.Adj x.1 y.1 :=
  Iff.rfl

variable [Group G]

/-- `G` acts simplicially on `K × G` by left translation of the second coordinate. -/
instance isSimplicialAction_graphTimes : (graphTimes K G).IsSimplicialAction G where
  smul_mem g σ hσ := by
    rw [mem_graphTimes_iff] at hσ ⊢
    refine ⟨hσ.1.map, by rw [Finset.card_map]; exact hσ.2.1, fun a ha b hb hab => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
    have hxy : x ≠ y := fun h => hab (by rw [h])
    exact hσ.2.2 x hx y hy hxy

/-- A face of `K × G` mapped to itself by `g` is fixed pointwise, so `g = 1`. -/
theorem eq_one_of_map_eq_graphTimes (g : G) {σ : Finset (Σ _ : V, G)} (hσ : σ ∈ graphTimes K G)
    (h : σ.map ⟨(g • ·), MulAction.injective g⟩ = σ) : g = 1 := by
  obtain ⟨x, hx⟩ := hσ.1
  have hgx : g • x ∈ σ := h ▸ Finset.mem_map_of_mem _ hx
  have hfix : g • x = x := by
    by_contra hne
    have hadj : K.Adj (g • x).1 x.1 := hσ.2.2 (g • x) hgx x hx hne
    exact K.irrefl hadj
  obtain ⟨k, a⟩ := x
  have : g * a = a := by
    have := congrArg Sigma.snd hfix
    simpa using this
  exact mul_eq_right.mp this

/-- `K × G` is a free `G`-complex. -/
theorem isFreeAction_realization_graphTimes : IsFreeAction G (graphTimes K G).Realization :=
  IsSimplicialAction.isFreeAction_realization_of_trivial_stabilizer (graphTimes K G) G
    fun g _ hσ h => eq_one_of_map_eq_graphTimes g hσ h

/-- A proper colouring with `n + 1` colours gives an equivariant simplicial map
`K × G → E_n G`, `(k, h) ↦ (h, c(k))`. -/
theorem mapsToE_graphTimes_of_colorable {n : ℕ} (hK : K.Colorable (n + 1)) :
    MapsToE G (graphTimes K G) n := by
  obtain ⟨c⟩ := hK
  refine ⟨fun x => ⟨c x.1, x.2⟩, fun g x => rfl, fun σ hσ v hv w hw hvw => ?_⟩
  by_contra hne
  exact c.valid (hσ.2.2 v hv w hw fun h => hne (by rw [h])) hvw

/-- An equivariant simplicial map `K × G → E_n G` gives a proper colouring with `n + 1` colours,
for a nontrivial `G`: adjacent `k, k'` with `(k, e)`, `(k', e)` in the same join factor would give
`(k, e)` and `(k', g)` (an edge) the same image for every `g`. -/
theorem colorable_of_mapsToE_graphTimes [Nontrivial G] {n : ℕ}
    (h : MapsToE G (graphTimes K G) n) : K.Colorable (n + 1) := by
  classical
  obtain ⟨f, hf, hface⟩ := h
  refine ⟨SimpleGraph.Coloring.mk (fun k => (f ⟨k, 1⟩).1) fun {k k'} hadj heq => ?_⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hedge (a : G) : ({⟨k, 1⟩, ⟨k', a⟩} : Finset (Σ _ : V, G)) ∈ graphTimes K G := by
    refine ⟨Finset.insert_nonempty _ _, Finset.card_le_two, fun x hx y hy hxy => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hadj
    · exact hadj.symm
    · exact absurd rfl hxy
  have hval (a : G) : f ⟨k', a⟩ = a • f ⟨k', 1⟩ := by
    rw [← hf]
    change f ⟨k', a⟩ = f ⟨k', a * 1⟩
    rw [mul_one]
  have heq' (a : G) : f ⟨k, 1⟩ = f ⟨k', a⟩ := by
    refine hface _ (hedge a) _ (by simp) _ (by simp) ?_
    rw [hval]
    exact heq
  have h1 := heq' 1
  have h2 := heq' g
  rw [hval] at h1 h2
  rw [one_smul] at h1
  rw [h1] at h2
  have := congrArg Sigma.snd h2
  change (f ⟨k', 1⟩).2 = g * (f ⟨k', 1⟩).2 at this
  exact hg (mul_eq_right.mp this.symm)

/-- `sind (K × G) ≤ n` iff `K` is `(n + 1)`-colourable, for a nontrivial `G`. -/
theorem sind_graphTimes_le_iff [Nontrivial G] {n : ℕ} :
    sind G (graphTimes K G) ≤ n ↔ K.Colorable (n + 1) :=
  sind_le_natCast_iff.trans ⟨colorable_of_mapsToE_graphTimes, mapsToE_graphTimes_of_colorable⟩

/-- **Proposition 2.3** of arXiv:2605.12909, first part: `sind (K × G) = χ(K) - 1` for a nonempty
graph `K` and a nontrivial group `G`. -/
theorem sind_graphTimes_eq [Nontrivial G] [Nonempty V] :
    sind G (graphTimes K G) = ((K.chromaticNumber - 1 : ℕ∞) : WithBot ℕ∞) := by
  have : Nonempty (Σ _ : V, G) := ⟨⟨Classical.arbitrary V, 1⟩⟩
  have hne : sind G (graphTimes K G) ≠ ⊥ := fun h => by
    have := sind_eq_bot_iff.mp h
    exact not_isEmpty_of_nonempty (Σ _ : V, G) this
  have key (n : ℕ) : sind G (graphTimes K G) ≤ n ↔
      ((K.chromaticNumber - 1 : ℕ∞) : WithBot ℕ∞) ≤ n := by
    rw [sind_graphTimes_le_iff, ← SimpleGraph.chromaticNumber_le_iff_colorable]
    change _ ↔ ((K.chromaticNumber - 1 : ℕ∞) : WithBot ℕ∞) ≤ ((n : ℕ∞) : WithBot ℕ∞)
    rw [WithBot.coe_le_coe, tsub_le_iff_right, Nat.cast_add, Nat.cast_one]
  refine le_antisymm (le_of_forall_natCast_le (fun h => absurd h (by simp)) fun n hn =>
    (key n).mpr hn) (le_of_forall_natCast_le (fun h => absurd h hne) fun n hn => (key n).mp hn)

/-- `sind (K_{n+1} × G) = n` for the complete graph on `n + 1` vertices. -/
theorem sind_graphTimes_top [Nontrivial G] (n : ℕ) :
    sind G (graphTimes (⊤ : SimpleGraph (Fin (n + 1))) G) = n := by
  rw [sind_graphTimes_eq, SimpleGraph.chromaticNumber_top, Fintype.card_fin]
  norm_cast

/-- The face poset of `K × G` has cross-index at most `1`: a vertex goes to value `0` and an edge
to value `1`, with an equivariant sign on the free face poset. -/
theorem xind_face_graphTimes_le_one :
    xind G (Face (graphTimes K G).toPreAbstractSimplicialComplex) ≤ 1 := by
  obtain ⟨s, hs⟩ := exists_sign (G := G) (P := Face (graphTimes K G).toPreAbstractSimplicialComplex)
    fun g σ h => eq_one_of_map_eq_graphTimes g σ.2 (congrArg Subtype.val h)
  classical
  let v : Face (graphTimes K G).toPreAbstractSimplicialComplex → Fin 2 := fun σ =>
    if σ.1.card ≤ 1 then 0 else 1
  have hv (g : G) (σ : Face (graphTimes K G).toPreAbstractSimplicialComplex) : v (g • σ) = v σ := by
    change (if (σ.1.map _).card ≤ 1 then _ else _) = _
    rw [Finset.card_map]
  refine xind_le_of_map (n := 1) (GMap.ofSignVal s v hs hv fun σ τ hστ => ?_)
  have hst : σ.1 ⊆ τ.1 := hστ
  rcases (Finset.card_le_card hst).lt_or_eq with hlt | heq
  · have hτ : τ.1.card ≤ 2 := τ.2.2.1
    have hσ : 1 ≤ σ.1.card := Finset.card_pos.mpr σ.2.1
    right
    have h1 : v σ = 0 := by simp [v, show σ.1.card ≤ 1 by omega]
    have h2 : v τ = 1 := by simp [v, show ¬ τ.1.card ≤ 1 by omega]
    rw [h1, h2]
    decide
  · have : σ = τ := Subtype.ext (Finset.eq_of_subset_of_card_le hst heq.ge)
    exact .inl ⟨by rw [this], by rw [this]⟩

/-- `ind (K × G) ≤ 1`: `ind ‖K × G‖ ≤ xind F(K × G) ≤ 1`. -/
theorem gIndex_graphTimes_le_one : GIndex.gIndex G (graphTimes K G).Realization ≤ 1 :=
  (gIndex_le_xind_face (graphTimes K G)).trans (by exact_mod_cast xind_face_graphTimes_le_one)

/-- **Proposition 2.3** of arXiv:2605.12909: for every nontrivial group `G` and every `n` there is a
free `G`-complex `K` (`K_{n+1} × G`) with `sind K = n` and `xind F(K) ≤ 1`. -/
theorem exists_sind_eq_xind_face_le_one [Nontrivial G] (n : ℕ) :
    ∃ (W : Type) (L : AbstractSimplicialComplex W) (_ : MulAction G W)
      (_ : L.IsSimplicialAction G), IsFreeAction G L.Realization ∧ sind G L = n ∧
        xind G (Face L.toPreAbstractSimplicialComplex) ≤ 1 :=
  ⟨_, graphTimes (⊤ : SimpleGraph (Fin (n + 1))) G, inferInstance, inferInstance,
    isFreeAction_realization_graphTimes, sind_graphTimes_top n, xind_face_graphTimes_le_one⟩

end Graph

end TopComb.CrossIndexG
