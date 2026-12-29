module

public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import TopComb.NearlyNeighborly.Goodman

/-!
# The bound for triangles and missing triangles

Let `G` be a graph with `n` vertices, `e` edges and `t` triangles. Then `e (4 e - n²) / (3 n) ≤ t`,
the bound of A. W. Goodman, with equality if and only if `G` is a Turán graph whose parts all have
the same size.

* `TopComb.NearlyNeighborly.goodman_le_card_cliqueFinset`: the bound.
* `TopComb.NearlyNeighborly.goodman_eq_card_cliqueFinset_iff`: **the case of equality**.
* `TopComb.NearlyNeighborly.exists_goodman_eq_iff`: a graph with `n` vertices and `e` edges and
  with equality exists if and only if `e` is the number of edges of the Turán graph `T_r(n)` for a
  divisor `r` of `n`.
* `TopComb.NearlyNeighborly.goodman_le_missingFaceCount_two`: the number of missing triangles of a
  simplicial complex is at least `f₁ (4 f₁ - n²) / (3 n) - f₂`.
* `TopComb.NearlyNeighborly.fanoComplex_equality`: equality in the bound for missing faces of
  dimension `3` for the complex with `7` vertices whose missing triangles are the lines of the Fano
  plane.

## References

* I. Novik, H. Zheng, *Missing faces of neighborly and nearly neighborly polytopes and spheres*,
  arXiv:2505.20699, Section 5.1.
* A. W. Goodman, *On sets of acquaintances and strangers at any party*, Amer. Math. Monthly 66
  (1959), 778–783.
-/

@[expose] public section

open Finset SimpleGraph

namespace TopComb.NearlyNeighborly

/-! ### Triangles of graphs -/

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem pair_mem_cliqueFinset {v w : V} (h : v ≠ w) :
    ({v, w} : Finset V) ∈ G.cliqueFinset 2 ↔ G.Adj v w := by
  rw [mem_cliqueFinset_iff, isNClique_iff, card_pair h, and_iff_left rfl]
  simp only [coe_insert, coe_singleton]
  have := G.symm
  rw [IsClique, Set.pairwise_pair_of_symm]
  exact ⟨fun H => H h, fun H _ => H⟩

theorem card_cliqueFinset_two : #(G.cliqueFinset 2) = #G.edgeFinset := by
  symm
  refine card_bij (fun e _ => e.toFinset) (fun e he => ?_) (fun e _ e' _ h => ?_) fun s hs => ?_
  · induction e with
    | _ v w =>
    rw [mem_edgeFinset, mem_edgeSet] at he
    rw [Sym2.toFinset_mk_eq]
    exact (pair_mem_cliqueFinset he.ne).2 he
  · exact Sym2.ext fun x => by rw [← Sym2.mem_toFinset, h, Sym2.mem_toFinset]
  · obtain ⟨v, w, hvw, rfl⟩ := card_eq_two.1 (mem_cliqueFinset_iff.1 hs).card_eq
    refine ⟨s(v, w), ?_, Sym2.toFinset_mk_eq⟩
    rw [mem_edgeFinset, mem_edgeSet]
    exact (pair_mem_cliqueFinset hvw).1 hs

theorem powersetCard_two_subset_iff {t : Finset V} (ht : #t = 3) :
    t.powersetCard 2 ⊆ G.cliqueFinset 2 ↔ t ∈ G.cliqueFinset 3 := by
  rw [mem_cliqueFinset_iff, isNClique_iff, and_iff_left ht]
  constructor
  · intro h v hv w hw hvw
    exact (pair_mem_cliqueFinset hvw).1 (h (mem_powersetCard.2
      ⟨insert_subset hv (singleton_subset_iff.2 hw), card_pair hvw⟩))
  · intro h s hs
    obtain ⟨hst, hc⟩ := mem_powersetCard.1 hs
    obtain ⟨v, w, hvw, rfl⟩ := card_eq_two.1 hc
    exact (pair_mem_cliqueFinset hvw).2 (h (hst (mem_insert_self v _))
      (hst (mem_insert_of_mem (mem_singleton_self w))) hvw)

theorem supersetCount_singleton (v : V) :
    supersetCount (G.cliqueFinset 2) {v} = G.degree v := by
  rw [supersetCount, ← card_neighborFinset_eq_degree]
  symm
  refine card_bij (fun w _ => {v, w}) (fun w hw => ?_) (fun w hw w' hw' h => ?_) fun s hs => ?_
  · rw [mem_neighborFinset] at hw
    exact mem_filter.2 ⟨(pair_mem_cliqueFinset hw.ne).2 hw, by simp⟩
  · rw [mem_neighborFinset] at hw hw'
    have h1 : w ∈ ({v, w'} : Finset V) := h ▸ mem_insert_of_mem (mem_singleton_self w)
    exact mem_singleton.1 ((mem_insert.1 h1).resolve_left hw.ne')
  · obtain ⟨hs, hv⟩ := mem_filter.1 hs
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 (mem_cliqueFinset_iff.1 hs).card_eq
    have h1 := (pair_mem_cliqueFinset hxy).1 hs
    rcases mem_insert.1 (singleton_subset_iff.1 hv) with rfl | h2
    · exact ⟨y, (mem_neighborFinset _ _ _).2 h1, rfl⟩
    · obtain rfl := mem_singleton.1 h2
      exact ⟨x, (mem_neighborFinset _ _ _).2 h1.symm, pair_comm _ _⟩

/-- A map to `r` colours such that all colour classes have the same size and two vertices are
adjacent if and only if they have different colours. -/
def IsEquipartiteColoring (G : SimpleGraph V) {r : ℕ} (m : ℕ) (f : V → Fin r) : Prop :=
  (∀ i, #{v | f v = i} = m) ∧ ∀ v w, G.Adj v w ↔ f v ≠ f w

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem exists_isEquipartiteColoring_iff [Nonempty V] :
    (∃ (r m : ℕ) (f : V → Fin r), IsEquipartiteColoring G m f) ↔
      ∃ r, r ∣ Fintype.card V ∧ Nonempty (G ≃g turanGraph (Fintype.card V) r) := by
  constructor
  · rintro ⟨r, m, f, hf, hadj⟩
    have hr : Fintype.card V = m * r := by
      rw [← card_univ, card_eq_sum_card_fiberwise (f := f) (t := univ) fun _ _ => mem_univ _,
        sum_const_nat (m := m) fun i _ => hf i, card_univ, Fintype.card_fin, Nat.mul_comm]
    have he : ∀ i, Nonempty ({v // f v = i} ≃ Fin m) := fun i => by
      refine ⟨Fintype.equivFinOfCardEq ?_⟩
      rw [Fintype.card_subtype]
      exact hf i
    let φ : V ≃ Fin (Fintype.card V) := (Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight fun i => Classical.choice (he i)).trans
        ((Equiv.sigmaEquivProd _ _).trans ((Equiv.prodComm _ _).trans
          (finProdFinEquiv.trans (finCongr hr.symm)))))
    have hφ : ∀ v, (φ v : ℕ) % r = f v := fun v => by
      change (((f v : ℕ) + r * (_ : ℕ)) % r = f v)
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f v).2]
    refine ⟨r, hr ▸ dvd_mul_left r m, ⟨φ, fun {v w} => ?_⟩⟩
    rw [turanGraph_adj, hφ, hφ, hadj, ne_eq, ne_eq, Fin.val_inj]
  · rintro ⟨r, ⟨m, hm⟩, ⟨φ⟩⟩
    have hr : 0 < r := Nat.pos_of_ne_zero fun h => by
      rw [h, Nat.zero_mul] at hm
      exact Fintype.card_ne_zero hm
    refine ⟨r, m, fun v => ⟨φ v % r, Nat.mod_lt _ hr⟩, fun i => ?_, fun v w => ?_⟩
    · let ψ : V ≃ Fin m × Fin r := φ.toEquiv.trans
        ((finCongr (hm.trans (Nat.mul_comm r m))).trans finProdFinEquiv.symm)
      have hψ : ∀ v, (ψ v).2 = ⟨φ v % r, Nat.mod_lt _ hr⟩ := fun v => rfl
      rw [← card_fin m]
      refine card_bij' (fun v _ => (ψ v).1) (fun x _ => ψ.symm (x, i)) (fun _ _ => mem_univ _)
        (fun x _ => ?_) (fun v hv => ?_) fun x _ => ?_
      · exact mem_filter.2 ⟨mem_univ _, (hψ _).symm.trans (by rw [Equiv.apply_symm_apply])⟩
      · rw [← (hψ v).trans (mem_filter.1 hv).2, Prod.mk.eta, Equiv.symm_apply_apply]
      · rw [Equiv.apply_symm_apply]
    · rw [← φ.map_adj_iff, turanGraph_adj, ne_eq, ne_eq, Fin.mk.injEq]

omit [DecidableEq V] in
/-- The numbers of edges in triples and the degrees decide whether there is a colouring. -/
theorem exists_isEquipartiteColoring_iff_degree [Nonempty V] :
    (∃ (r m : ℕ) (f : V → Fin r), IsEquipartiteColoring G m f) ↔
      (∀ v w, G.degree v = G.degree w) ∧ ∀ x y z, ¬G.Adj x y → ¬G.Adj y z → ¬G.Adj x z := by
  have hdeg : ∀ v, G.degree v + #{w | ¬G.Adj v w} = Fintype.card V := fun v => by
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter_add_card_filter_not,
      card_univ]
  constructor
  · rintro ⟨r, m, f, hf, hadj⟩
    refine ⟨fun v w => ?_, fun x y z => ?_⟩
    · have h1 : ∀ v, #{w | ¬G.Adj v w} = m := fun v => by
        rw [← hf (f v)]
        exact congrArg card (filter_congr fun w _ => by rw [hadj, not_not, eq_comm])
      have := hdeg v
      have := hdeg w
      rw [h1] at *
      omega
    · simp only [hadj, not_not]
      exact fun h h' => h.trans h'
  · rintro ⟨h1, h2⟩
    let S : Setoid V := ⟨fun v w => ¬G.Adj v w, G.loopless.irrefl, fun h h' => h h'.symm,
      fun {x y z} => h2 x y z⟩
    have hS : ∀ v w, S v w ↔ ¬G.Adj v w := fun _ _ => Iff.rfl
    let : DecidableRel S.r := fun v w => inferInstanceAs (Decidable ¬G.Adj v w)
    let e := Fintype.equivFin (Quotient S)
    obtain ⟨v₀⟩ := ‹Nonempty V›
    refine ⟨_, Fintype.card V - G.degree v₀, fun v => e (Quotient.mk S v), fun i => ?_,
      fun v w => ?_⟩
    · obtain ⟨q, rfl⟩ := e.surjective i
      obtain ⟨v, rfl⟩ := Quotient.exists_rep q
      have h3 : #{w | e (Quotient.mk S w) = e (Quotient.mk S v)} = #{w | ¬G.Adj v w} := by
        refine congrArg card (filter_congr fun w _ => ?_)
        rw [e.apply_eq_iff_eq, eq_comm]
        exact Quotient.eq.trans (hS v w)
      have h4 := hdeg v
      rw [h1 v v₀, ← h3] at h4
      exact Nat.eq_sub_of_add_eq' h4
    · rw [ne_eq, e.apply_eq_iff_eq]
      exact (not_iff_comm.1 (Quotient.eq.trans (hS v w)).symm).symm

/-- A triple contains exactly one edge if two of its pairs are not edges and the third one is. -/
theorem forall_subsetCount_iff :
    (∀ t ∈ (univ : Finset V).powersetCard 3, subsetCount (G.cliqueFinset 2) t = 0 ∨
        subsetCount (G.cliqueFinset 2) t = 2 ∨ subsetCount (G.cliqueFinset 2) t = 3) ↔
      ∀ x y z, ¬G.Adj x y → ¬G.Adj y z → ¬G.Adj x z := by
  have key : ∀ x y z : V, x ≠ y → y ≠ z → x ≠ z →
      subsetCount (G.cliqueFinset 2) {x, y, z} = (if G.Adj x y then 1 else 0) +
        (if G.Adj y z then 1 else 0) + if G.Adj x z then 1 else 0 := by
    intro x y z hxy hyz hxz
    have h1 : {s ∈ G.cliqueFinset 2 | s ⊆ {x, y, z}} =
        {s ∈ ({{x, y}, {y, z}, {x, z}} : Finset (Finset V)) | s ∈ G.cliqueFinset 2} := by
      ext s
      simp only [mem_filter, mem_insert, mem_singleton]
      refine and_comm.trans (and_congr_left fun hs => ⟨fun h => ?_, ?_⟩)
      · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (mem_cliqueFinset_iff.1 hs).card_eq
        have ha := h (mem_insert_self a _)
        have hb := h (mem_insert_of_mem (mem_singleton_self b))
        simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          simp_all [pair_comm]
      · rintro (rfl | rfl | rfl) <;> intro a <;> simp <;> tauto
    have h2 : ({x, y} : Finset V) ≠ {y, z} := fun h => by
      have : x ∈ ({y, z} : Finset V) := h ▸ mem_insert_self x _
      simp [hxy, hxz] at this
    have h3 : ({x, y} : Finset V) ≠ {x, z} := fun h => by
      have : y ∈ ({x, z} : Finset V) := h ▸ mem_insert_of_mem (mem_singleton_self y)
      simp [hxy.symm, hyz] at this
    have h4 : ({y, z} : Finset V) ≠ {x, z} := fun h => by
      have : y ∈ ({x, z} : Finset V) := h ▸ mem_insert_self y _
      simp [hxy.symm, hyz] at this
    rw [subsetCount, h1, card_filter, sum_insert (by simp [h2, h3]), sum_insert (by simp [h4]),
      sum_singleton]
    simp only [pair_mem_cliqueFinset hxy, pair_mem_cliqueFinset hyz, pair_mem_cliqueFinset hxz,
      Nat.add_assoc]
  constructor
  · intro h x y z hxy hyz hxz
    have h1 : x ≠ y := fun e => hyz (e ▸ hxz)
    have h2 : y ≠ z := fun e => hxy (e ▸ hxz)
    have h3 := h {x, y, z} (mem_powersetCard.2 ⟨subset_univ _, by
      rw [card_eq_three]; exact ⟨x, y, z, h1, hxz.ne, h2, rfl⟩⟩)
    rw [key x y z h1 h2 hxz.ne] at h3
    simp [hxy, hyz, hxz] at h3
  · intro h t ht
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 (mem_powersetCard.1 ht).2
    rw [key x y z hxy hyz hxz]
    have h1 := h x y z
    have h2 := h y x z
    have h3 := h x z y
    rw [G.adj_comm y x] at h2
    rw [G.adj_comm z y] at h3
    by_cases a : G.Adj x y <;> by_cases b : G.Adj y z <;> by_cases c : G.Adj x z <;>
      simp_all

/-- The bound with a common denominator, and the case of equality. -/
theorem goodman_aux [Nonempty V] :
    ((#G.edgeFinset : ℚ) * (4 * #G.edgeFinset - Fintype.card V ^ 2) / (3 * Fintype.card V) ≤
        #(G.cliqueFinset 3)) ∧
      ((#G.edgeFinset : ℚ) * (4 * #G.edgeFinset - Fintype.card V ^ 2) / (3 * Fintype.card V) =
        #(G.cliqueFinset 3) ↔ ∃ (r m : ℕ) (f : V → Fin r), IsEquipartiteColoring G m f) := by
  have hn : (0 : ℚ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have h := family_bound (V := (univ : Finset V)) (A := G.cliqueFinset 2) (k := 1)
    (fun s hs => mem_powersetCard.2 ⟨subset_univ s, (mem_cliqueFinset_iff.1 hs).card_eq⟩)
  rcases Nat.lt_or_ge (Fintype.card V) 2 with h2 | h2
  · -- a graph with one vertex
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.1 (by omega)
    have h3 : ∀ v w, ¬G.Adj v w := fun v w h => h.ne (Subsingleton.elim v w)
    have h4 : #G.edgeFinset = 0 := by
      rw [← card_cliqueFinset_two, card_eq_zero, eq_empty_iff_forall_notMem]
      intro s hs
      obtain ⟨v, w, hvw, rfl⟩ := card_eq_two.1 (mem_cliqueFinset_iff.1 hs).card_eq
      exact hvw (Subsingleton.elim v w)
    have h5 : #(G.cliqueFinset 3) = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro s hs
      have := (mem_cliqueFinset_iff.1 hs).card_eq
      have := card_le_univ s
      omega
    rw [h4, h5]
    refine ⟨by simp, iff_of_true (by simp) (exists_isEquipartiteColoring_iff_degree.2
      ⟨fun v w => by rw [Subsingleton.elim v w], fun x _ z _ _ => h3 x z⟩)⟩
  · specialize h (by rwa [card_univ])
    have h3 : {t ∈ (univ : Finset V).powersetCard (1 + 2) |
        t.powersetCard (1 + 1) ⊆ G.cliqueFinset 2} = G.cliqueFinset 3 := by
      ext t
      rw [mem_filter, mem_powersetCard]
      constructor
      · exact fun h => (powersetCard_two_subset_iff h.1.2).1 h.2
      · intro h
        have := (mem_cliqueFinset_iff.1 h).card_eq
        exact ⟨⟨subset_univ t, this⟩, (powersetCard_two_subset_iff this).2 h⟩
    have h4 : (∀ L ∈ (univ : Finset V).powersetCard 1, ∀ L' ∈ (univ : Finset V).powersetCard 1,
        supersetCount (G.cliqueFinset 2) L = supersetCount (G.cliqueFinset 2) L') ↔
          ∀ v w, G.degree v = G.degree w := by
      constructor
      · intro h v w
        have := h {v} (by simp) {w} (by simp)
        rwa [supersetCount_singleton, supersetCount_singleton] at this
      · intro h L hL L' hL'
        obtain ⟨v, rfl⟩ := card_eq_one.1 (mem_powersetCard.1 hL).2
        obtain ⟨w, rfl⟩ := card_eq_one.1 (mem_powersetCard.1 hL').2
        rw [supersetCount_singleton, supersetCount_singleton, h v w]
    rw [h3, card_univ, card_cliqueFinset_two, Nat.choose_one_right, h4] at h
    have h5 : ((1 : ℕ) + 1 : ℚ) ^ 2 * #G.edgeFinset ^ 2 / Fintype.card V -
        (Fintype.card V * (1 : ℕ) - ((1 : ℕ) + 1) * ((1 : ℕ) - 1)) * #G.edgeFinset =
        3 * ((#G.edgeFinset : ℚ) * (4 * #G.edgeFinset - Fintype.card V ^ 2) /
          (3 * Fintype.card V)) := by
      field_simp
      push_cast
      ring
    have h6 : (((1 : ℕ) : ℚ) + 2) = 3 := by norm_num
    rw [h5, h6, mul_right_inj' three_ne_zero] at h
    refine ⟨le_of_mul_le_mul_left h.1 three_pos, h.2.trans ?_⟩
    rw [exists_isEquipartiteColoring_iff_degree]
    exact and_congr_right fun _ => forall_subsetCount_iff

/-- **The bound of Goodman** for the number of triangles of a graph with `n` vertices and `e` edges:
it is at least `e (4 e - n²) / (3 n)`. -/
theorem goodman_le_card_cliqueFinset :
    (#G.edgeFinset : ℚ) * (4 * #G.edgeFinset - Fintype.card V ^ 2) / (3 * Fintype.card V) ≤
      #(G.cliqueFinset 3) := by
  rcases isEmpty_or_nonempty V with h | h
  · rw [Fintype.card_eq_zero]
    simp
  · exact goodman_aux.1

/-- **The case of equality in the bound of Goodman**: `G` is isomorphic to the Turán graph `T_r(n)`
for a divisor `r` of `n`. -/
theorem goodman_eq_card_cliqueFinset_iff [Nonempty V] :
    (#G.edgeFinset : ℚ) * (4 * #G.edgeFinset - Fintype.card V ^ 2) / (3 * Fintype.card V) =
        #(G.cliqueFinset 3) ↔
      ∃ r, r ∣ Fintype.card V ∧ Nonempty (G ≃g turanGraph (Fintype.card V) r) :=
  goodman_aux.2.trans exists_isEquipartiteColoring_iff

/-- **The least number of triangles** (arXiv:2505.20699, Theorem 5.1): a graph with `n ≥ 1` vertices
and `e` edges that has exactly `e (4 e - n²) / (3 n)` triangles exists if and only if `e` is the
number of edges of the Turán graph `T_r(n)` for some divisor `r` of `n`; then `T_r(n)` is such a
graph. -/
theorem exists_goodman_eq_iff {n e : ℕ} (hn : 1 ≤ n) :
    ((∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), #G.edgeFinset = e ∧
        (e : ℚ) * (4 * e - n ^ 2) / (3 * n) = #(G.cliqueFinset 3)) ↔
      ∃ r, r ∣ n ∧ e = #(turanGraph n r).edgeFinset) ∧
    ∀ r, r ∣ n → (#(turanGraph n r).edgeFinset : ℚ) * (4 * #(turanGraph n r).edgeFinset - n ^ 2) /
      (3 * n) = #((turanGraph n r).cliqueFinset 3) := by
  have : NeZero n := ⟨by omega⟩
  have h2 : ∀ r, r ∣ n → (#(turanGraph n r).edgeFinset : ℚ) *
      (4 * #(turanGraph n r).edgeFinset - n ^ 2) / (3 * n) =
        #((turanGraph n r).cliqueFinset 3) := fun r hr => by
    have h := goodman_eq_card_cliqueFinset_iff (G := turanGraph n r)
    rw [Fintype.card_fin] at h
    exact h.2 ⟨r, hr, ⟨Iso.refl⟩⟩
  refine ⟨⟨?_, ?_⟩, h2⟩
  · rintro ⟨G, hG, rfl, h⟩
    have h1 := goodman_eq_card_cliqueFinset_iff (G := G)
    rw [Fintype.card_fin] at h1
    obtain ⟨r, hr, ⟨φ⟩⟩ := h1.1 h
    exact ⟨r, hr, φ.card_edgeFinset_eq⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨turanGraph n r, inferInstance, rfl, h2 r hr⟩

end Graph

/-! ### Missing triangles of complexes -/

section Complex

open PreAbstractSimplicialComplex

variable {ι : Type*} {K : PreAbstractSimplicialComplex ι}

/-- **A lower bound for the number of missing triangles** (arXiv:2505.20699, Corollary 5.2):
`f₁ (4 f₁ - n²) / (3 n) - f₂ ≤ m₂` for a finite complex with `n` vertices. -/
theorem goodman_le_missingFaceCount_two (hK : K.faces.Finite) :
    (K.faceCount 1 : ℚ) * (4 * K.faceCount 1 - K.faceCount 0 ^ 2) / (3 * K.faceCount 0) -
      K.faceCount 2 ≤ missingFaceCount K 2 := by
  have h := goodmanBound_le_missingFaceCount hK one_le_two
  rcases Nat.eq_zero_or_pos (K.faceCount 0) with h0 | h0
  · have h1 := faceCount_eq_zero_of_le hK (j := 1) (by omega)
    rw [h0, h1]
    simp only [Nat.cast_zero, zero_mul, zero_div, zero_sub]
    have : (0 : ℚ) ≤ missingFaceCount K 2 + K.faceCount 2 := by positivity
    linarith
  · have h0' : (0 : ℚ) < K.faceCount 0 := by exact_mod_cast h0
    refine le_trans (le_of_eq ?_) h
    rw [show 2 - 1 = 1 from rfl, Nat.choose_one_right]
    push_cast
    field_simp
    ring

/-- The lines of the Fano plane. -/
def fanoLines : Finset (Finset (Fin 7)) :=
  {{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}}

/-- **Equality for `k = 3`** (arXiv:2505.20699, Section 5.1): if every pair of the `7` vertices is a
face and a triple is a face if and only if it is not a line of the Fano plane, then there is
equality in the bound for the number of missing faces of dimension `3`. -/
theorem fanoComplex_equality {K : PreAbstractSimplicialComplex (Fin 7)}
    (h2 : ∀ s : Finset (Fin 7), #s = 2 → s ∈ K)
    (h3 : ∀ s : Finset (Fin 7), #s = 3 → (s ∈ K ↔ s ∉ fanoLines)) :
    ((3 : ℕ) : ℚ) ^ 2 / (((3 : ℕ) + 1) * (K.faceCount 0).choose (3 - 1)) *
        K.faceCount (3 - 1) ^ 2 -
      ((K.faceCount 0 : ℚ) * ((3 : ℕ) - 1) - (3 : ℕ) * ((3 : ℕ) - 2)) / ((3 : ℕ) + 1) *
        K.faceCount (3 - 1) - K.faceCount 3 = missingFaceCount K 3 := by
  have h1 : ∀ v : Fin 7, ({v} : Finset (Fin 7)) ∈ K := fun v => by
    obtain ⟨w, hw⟩ := exists_ne v
    exact (K.isRelLowerSet_faces (h2 {v, w} (card_pair hw.symm))).2 (by simp)
      (singleton_nonempty v)
  refine (goodmanBound_eq_missingFaceCount_iff K.faces.toFinite (by norm_num)).2
    ⟨fun L L' _ _ hL hL' => ?_, fun i hi hi3 t _ ht => ?_⟩
  · have key : ∀ M : Finset (Fin 7), #M = 2 →
        {s : Finset (Fin 7) | (∀ v ∈ s, ({v} : Finset (Fin 7)) ∈ K) ∧ #s = 3 ∧ s ∉ K ∧
          M ⊆ s}.ncard = 1 := fun M hM => by
      have h4 : {s : Finset (Fin 7) | (∀ v ∈ s, ({v} : Finset (Fin 7)) ∈ K) ∧ #s = 3 ∧ s ∉ K ∧
          M ⊆ s} = ({s ∈ fanoLines | M ⊆ s} : Finset (Finset (Fin 7))) := by
        ext s
        rw [mem_coe, mem_filter, Set.mem_ofPred_eq]
        have h5 : ∀ s ∈ fanoLines, #s = 3 := by decide +kernel
        constructor
        · rintro ⟨-, hs, hsK, hMs⟩
          exact ⟨not_not.1 fun h => hsK ((h3 s hs).2 h), hMs⟩
        · rintro ⟨hs, hMs⟩
          exact ⟨fun v _ => h1 v, h5 s hs, fun h => (h3 s (h5 s hs)).1 h hs, hMs⟩
      rw [h4, Set.ncard_coe_finset]
      have h6 : ∀ a b : Fin 7, a ≠ b → #{s ∈ fanoLines | {a, b} ⊆ s} = 1 := by
        decide +kernel
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hM
      exact h6 a b hab
    rw [key L hL, key L' hL']
  · have h4 : {s : Finset (Fin 7) | s ⊆ t ∧ #s = 3 ∧ s ∉ K} ⊆
        ({s ∈ fanoLines | s ⊆ t} : Finset (Finset (Fin 7))) := fun s hs =>
      mem_coe.2 (mem_filter.2 ⟨not_not.1 fun h => hs.2.2 ((h3 s hs.2.1).2 h), hs.1⟩)
    have h5 := Set.ncard_le_ncard h4 (finite_toSet _)
    rw [Set.ncard_coe_finset] at h5
    have h6 : ∀ s ∈ fanoLines, ∀ s' ∈ fanoLines, s ≠ s' → 5 ≤ #(s ∪ s') := by
      decide +kernel
    have h7 : #{s ∈ fanoLines | s ⊆ t} ≤ 1 := card_le_one.2 fun s hs s' hs' => by
      by_contra hne
      have h8 := h6 s (mem_filter.1 hs).1 s' (mem_filter.1 hs').1 hne
      have h9 := card_le_card (union_subset (mem_filter.1 hs).2 (mem_filter.1 hs').2)
      omega
    omega

end Complex

end TopComb.NearlyNeighborly
