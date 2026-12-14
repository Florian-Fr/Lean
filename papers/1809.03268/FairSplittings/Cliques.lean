module

public import FairSplittings.Path
public import TopComb.ColoredTverberg.Core
public import TopComb.Prescribable.Exact
public import Mathlib.Logic.Equiv.Fintype

/-!
# Splittings in unions of cliques and a path

The deleted-product obstruction of Blagojević, Matschke, and Ziegler supplies the form of
Theorem 5.2 used in arXiv:1809.03268. Vertex permutations identify arbitrary disjoint cliques
with blocks of the standard BMZ coloring.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace FairSplittings

variable {V : Type*} [Fintype V] [DecidableEq V] {q m n d N t : ℕ}

/-- A graph consisting of `n` disjoint cliques of size `q - 1` and one isolated vertex. -/
def IsCliqueUnion (G : SimpleGraph V) (q n : ℕ) : Prop :=
  ∃ C : Fin n → Finset V,
    (∀ i, (C i).card = q - 1) ∧
    (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
    (∀ v w, G.Adj v w ↔ v ≠ w ∧ ∃ i, v ∈ C i ∧ w ∈ C i) ∧
    (univ \ univ.biUnion C).card = 1

/-- A graph consisting of pairwise disjoint cliques of size `q - 1` and isolated vertices. -/
def IsCliqueSubunion (G : SimpleGraph V) (q : ℕ) : Prop :=
  ∃ (t : ℕ) (C : Fin t → Finset V),
    (∀ i, (C i).card = q - 1) ∧
    (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
    ∀ v w, G.Adj v w ↔ v ≠ w ∧ ∃ i, v ∈ C i ∧ w ∈ C i

theorem IsCliqueUnion.to_subunion {G : SimpleGraph V} (hG : IsCliqueUnion G q n) :
    IsCliqueSubunion G q := by
  obtain ⟨C, hcard, hdisj, hedges, -⟩ := hG
  exact ⟨n, C, hcard, hdisj, hedges⟩

/-- A tuple of distinct singleton vertices cannot be mapped to a zero-dimensional
representation sphere. -/
theorem not_exists_srMap_zero (G : SimpleGraph (Fin (N + 1))) (hqN : q ≤ N + 1) :
    ¬ ∃ F, IsSrMap tupAct tupAct (PiK (indCx G) (fun _ : Fin q => N)) (SW q 0) F := by
  let e : Fin q ↪ Fin (N + 1) := Fin.castLEEmb hqN
  let x : Fin q → Fin (N + 1) → ℝ := fun i => vertex (e i)
  have hx : x ∈ PiK (indCx G) (fun _ : Fin q => N) := by
    refine ⟨⟨fun i => vertex_mem_Simplex (e i), ?_, ?_⟩, ?_⟩
    · intro i j hij
      simpa only [x, supp_vertex, disjoint_singleton] using e.injective.ne hij
    · refine ⟨Equiv.refl _, fun i => ?_⟩
      simp only [suppCard, x, supp_vertex, card_singleton]
      omega
    · intro i
      simp only [x, supp_vertex, mem_indCx]
      refine ⟨singleton_nonempty _, ?_⟩
      intro v hv w hw hadj
      obtain rfl := mem_singleton.mp hv
      obtain rfl := mem_singleton.mp hw
      exact G.irrefl hadj
  rintro ⟨F, hF⟩
  simpa using (hF.mapsTo hx).2

/-- A vertex embedding that sends graph edges into BMZ color classes transports the
deleted-product obstruction. -/
theorem not_exists_srMap_of_bmz_embedding (hq : q.Prime) (hd : 1 ≤ d)
    (G : SimpleGraph (Fin (N + 1)))
    (e : Fin ((q - 1) * (d + 1) + 1) ↪ Fin (N + 1))
    (he : ∀ v w, G.Adj (e v) (e w) → bmzCol q d v = bmzCol q d w) :
    ¬ ∃ F, IsSrMap tupAct tupAct (PiK (indCx G) (fun _ : Fin q => N)) (SW q d) F := by
  have hmap : IsSrMap tupAct tupAct
      (PiK (bmzCx q d) (fun _ : Fin q => (q - 1) * (d + 1)))
      (PiK (indCx G) (fun _ : Fin q => N)) (pushJ e) := by
    apply IsSrMap.of_continuous (continuous_pushJ e) ?_ (fun _ _ => rfl)
    intro x hx
    refine ⟨⟨fun i => pushVert_mem_Simplex e (hx.1.1 i), ?_, ?_⟩, ?_⟩
    · intro i j hij
      simpa only [pushJ, supp_pushVert, disjoint_map] using hx.1.2.1 i j hij
    · refine ⟨Equiv.refl _, fun i => ?_⟩
      change (supp (pushJ e x i)).card ≤ N + 1
      simpa only [Fintype.card_fin] using card_le_univ (supp (pushJ e x i))
    · intro i
      change supp (pushVert e (x i)) ∈ (indCx G).faces
      rw [mem_indCx, supp_pushVert]
      refine ⟨(hx.2 i).1.map, ?_⟩
      intro v hv w hw hadj
      obtain ⟨v', hv', rfl⟩ := mem_map.mp hv
      obtain ⟨w', hw', rfl⟩ := mem_map.mp hw
      have hvw := (hx.2 i).2 hv' hw' (he v' w' hadj)
      exact G.ne_of_adj hadj (congrArg e hvw)
  rintro ⟨F, hF⟩
  exact not_exists_srMap_bmz hq hd ⟨F ∘ pushJ e, hF.comp hmap⟩

/-- Disjoint cliques can be assigned to any sufficiently large collection of standard blocks. -/
theorem exists_bmz_permutation_of_cliques
    (G : SimpleGraph (Fin ((q - 1) * (d + 1) + 1)))
    (C : Fin t → Finset (Fin ((q - 1) * (d + 1) + 1)))
    (hcard : ∀ i, (C i).card = q - 1)
    (hdisj : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hedges : ∀ v w, G.Adj v w → ∃ i, v ∈ C i ∧ w ∈ C i) (ht : t ≤ d + 1) :
    ∃ e : Equiv.Perm (Fin ((q - 1) * (d + 1) + 1)),
      ∀ v w, G.Adj (e v) (e w) → bmzCol q d v = bmzCol q d w := by
  classical
  let f : Fin t × Fin (q - 1) → Fin ((q - 1) * (d + 1) + 1) :=
    fun z => bmzVertex q d (Fin.castLE ht z.1) z.2
  let g : Fin t × Fin (q - 1) → Fin ((q - 1) * (d + 1) + 1) :=
    fun z => ((C z.1).equivFinOfCardEq (hcard z.1)).symm z.2
  have hgmem (i : Fin t) (k : Fin (q - 1)) : g (i, k) ∈ C i :=
    (((C i).equivFinOfCardEq (hcard i)).symm k).property
  have hf : Function.Injective f := by
    rintro ⟨i, k⟩ ⟨j, l⟩ hij
    have hc := congrArg (bmzCol q d) hij
    simp only [f, bmzCol_bmzVertex] at hc
    have heq : i = j := Fin.ext (congrArg (fun z : Fin (d + 2) => z.val) hc)
    subst j
    have hkl := bmzVertex_injective q d (Fin.castLE ht i) hij
    exact Prod.ext rfl hkl
  have hg : Function.Injective g := by
    rintro ⟨i, k⟩ ⟨j, l⟩ hij
    have heq : i = j := by
      by_contra hne
      exact disjoint_left.mp (hdisj i j hne) (hgmem i k) (by rw [hij]; exact hgmem j l)
    subst j
    have hkl : k = l := ((C i).equivFinOfCardEq (hcard i)).symm.injective
      (Subtype.ext hij)
    exact Prod.ext rfl hkl
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  refine ⟨e, fun v w hadj => ?_⟩
  obtain ⟨i, hv, hw⟩ := hedges (e v) (e w) hadj
  let k := (C i).equivFinOfCardEq (hcard i) ⟨e v, hv⟩
  let l := (C i).equivFinOfCardEq (hcard i) ⟨e w, hw⟩
  have hgv : g (i, k) = e v := by simp [g, k]
  have hgw : g (i, l) = e w := by simp [g, l]
  have hv' : f (i, k) = v := e.injective ((he (i, k)).trans hgv)
  have hw' : f (i, l) = w := e.injective ((he (i, l)).trans hgw)
  rw [← hv', ← hw']
  simp only [f, bmzCol_bmzVertex]

/-- Theorem 5.2 of arXiv:1809.03268 in deleted-product form. -/
theorem theorem_5_2_prod (hq : q.Prime) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin ((q - 1) * n + 1))) (hG : IsCliqueUnion G q n) :
    ¬ ∃ F, IsSrMap tupAct tupAct
      (PiK (indCx G) (fun _ : Fin q => (q - 1) * n)) (SW q (n - 1)) F := by
  by_cases hn₁ : n = 1
  · subst n
    exact not_exists_srMap_zero G (by have := hq.two_le; omega)
  have hn₂ : 2 ≤ n := by omega
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  obtain ⟨C, hcard, hdisj, hedges, -⟩ := hG
  obtain ⟨e, he⟩ := exists_bmz_permutation_of_cliques G C hcard hdisj
    (fun v w h => ((hedges v w).mp h).2) le_rfl
  have hdim : d + 1 - 1 = d := by omega
  rw [hdim]
  exact not_exists_srMap_of_bmz_embedding hq (by omega) G e.toEmbedding he

/-- The same obstruction holds when there are fewer disjoint cliques. -/
theorem not_exists_srMap_cliqueSubunion (hq : q.Prime) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin ((q - 1) * n + 1))) (hG : IsCliqueSubunion G q) :
    ¬ ∃ F, IsSrMap tupAct tupAct
      (PiK (indCx G) (fun _ : Fin q => (q - 1) * n)) (SW q (n - 1)) F := by
  by_cases hn₁ : n = 1
  · subst n
    exact not_exists_srMap_zero G (by have := hq.two_le; omega)
  have hn₂ : 2 ≤ n := by omega
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hdim : d + 1 - 1 = d := by omega
  rw [hdim]
  obtain ⟨t, C, hcard, hdisj, hedges⟩ := hG
  by_cases hq₂ : q = 2
  · have hnoedge (v w) : ¬ G.Adj v w := by
      intro hadj
      obtain ⟨hne, i, hv, hw⟩ := (hedges v w).mp hadj
      have hsmall : (C i).card ≤ 1 := by simp [hcard i, hq₂]
      exact hne (card_le_one_iff.mp hsmall hv hw)
    exact not_exists_srMap_of_bmz_embedding hq (by omega) G (Function.Embedding.refl _)
      (fun v w h => (hnoedge v w h).elim)
  · have hq' : 2 ≤ q - 1 := by have := hq.two_le; omega
    have htotal : t * (q - 1) ≤ (q - 1) * (d + 1) + 1 := by
      have hcount := card_biUnion (s := (univ : Finset (Fin t)))
        (fun i _ j _ hij => hdisj i j hij)
      have hbound := card_le_univ (univ.biUnion C)
      simpa only [hcount, hcard, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        using hbound
    have ht : t ≤ d + 1 := by
      by_contra hnot
      have hmul := Nat.mul_le_mul_right (q - 1) (show d + 2 ≤ t from by omega)
      nlinarith
    obtain ⟨e, he⟩ := exists_bmz_permutation_of_cliques G C hcard hdisj
      (fun v w h => ((hedges v w).mp h).2) ht
    exact not_exists_srMap_of_bmz_embedding hq (by omega) G e.toEmbedding he

/-- Theorem 5.3(b) of arXiv:1809.03268: the edge-disjoint union of a path and pairwise disjoint
cliques of size `q - 1`, for prime `q`, has an almost fair splitting by independent sets. -/
theorem theorem_5_3_b (hq : q.Prime) (hn : m + 1 ≤ n)
    (G P C : SimpleGraph (Fin ((q - 1) * n + 1)))
    (c : Fin ((q - 1) * n + 1) → Fin m)
    (hV : ∀ j, q - 1 ≤ (part c j).card)
    (hP : IsSimplePath P) (hC : IsCliqueSubunion C q)
    (hG : G = P ⊔ C) (_hdisjoint : Disjoint P C) :
    ∃ S : Fin q → Finset (Fin ((q - 1) * n + 1)), (∀ i, IsIndep G (S i)) ∧
      IsAlmostFairSplitting c S := by
  exact theorem_4_4_prod hq.two_le hn C c hV le_rfl
    (not_exists_srMap_cliqueSubunion hq (by omega) C hC) G P hP
    (by rw [hG, sup_comm])

end FairSplittings
