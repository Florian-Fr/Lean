module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TopComb.Leray.ExclusionSequences
public import TopComb.Leray.ThetaNumber

/-!
# The theta-number and Lew's invariant

For a complex `S`, Lew's invariant `d'(S)` is the greatest `k` for which there are vertices
`v₀, …, v_{k-1}` and maximal faces `τ₀, …, τₖ` with `vᵢ ∉ τᵢ` and `vᵢ ∈ τⱼ` for `i < j`.

* `TopComb.Leray.lewNumber S`: the invariant `d'(S)` as an element of `ℕ∞`;
* `TopComb.Leray.thetaNumber_le_lewNumber`: `θ(S) ≤ d'(S)` (Bıyıkoğlu–Civan), which refines Lew's
  inequality `C(S) ≤ d'(S)`;
* `TopComb.Leray.lewNumber_le_of_card_le`: `d'(S) ≤ dim S + 1`;
* `TopComb.Leray.independentFaces G`: the independence complex of a graph as a family of sets;
* `TopComb.Leray.exists_isExclusionSequence_independentFaces_iff`: Lew's description of `d'` of an
  independence complex by pairs of adjacent vertices.

## References

* A. Lew, *Collapsibility of simplicial complexes of hypergraphs*, arXiv:1810.11802.
* T. Bıyıkoğlu, Y. Civan, *Bounding the collapsibility number of simplicial complexes and graphs*,
  arXiv:2201.13046, Corollary 29.
* S. Selvaraja, *Collapsibility of Vietoris–Rips complexes of hypercube graphs in codimension two*,
  arXiv:2611.20820, Section 2.
-/

@[expose] public section

noncomputable section

open Finset TopComb.SetChain

namespace TopComb.Leray

variable {α : Type*} {S : Set (Finset α)} {d : ℕ}

/-- **Lew's invariant** `d'(S)`: the greatest number `k` of vertices `v₀, …, v_{k-1}` for which
there are maximal faces `τ₀, …, τₖ` with `vᵢ ∉ τᵢ` and `vᵢ ∈ τⱼ` for `i < j`. -/
def lewNumber (S : Set (Finset α)) : ℕ∞ :=
  ⨆ (k : ℕ) (_ : ∃ (v : Fin k → α) (τ : Fin (k + 1) → Finset α), IsExclusionSequence S v τ),
    (k : ℕ∞)

theorem lewNumber_le_iff : lewNumber S ≤ d ↔
    ∀ (k : ℕ) (v : Fin k → α) (τ : Fin (k + 1) → Finset α), IsExclusionSequence S v τ → k ≤ d := by
  simp only [lewNumber, iSup_le_iff, Nat.cast_le, forall_exists_index]

theorem IsExclusionSequence.le_lewNumber {k : ℕ} {v : Fin k → α} {τ : Fin (k + 1) → Finset α}
    (h : IsExclusionSequence S v τ) : (k : ℕ∞) ≤ lewNumber S :=
  le_iSup₂ (f := fun (k : ℕ) (_ : ∃ (v : Fin k → α) (τ : Fin (k + 1) → Finset α),
    IsExclusionSequence S v τ) => (k : ℕ∞)) k ⟨v, τ, h⟩

/-- The vertices of an exclusion sequence lie in the last maximal face. -/
theorem IsExclusionSequence.mem_last {k : ℕ} {v : Fin k → α} {τ : Fin (k + 1) → Finset α}
    (h : IsExclusionSequence S v τ) (i : Fin k) : v i ∈ τ (Fin.last k) :=
  h.mem i _ (Fin.castSucc_lt_last i)

/-- **`d'(S) ≤ dim S + 1`** (Lemma 2.12 of arXiv:2611.20820). -/
theorem lewNumber_le_of_card_le (h : ∀ s ∈ S, #s ≤ d) : lewNumber S ≤ d := by
  classical
  refine lewNumber_le_iff.2 fun k v τ hv => ?_
  have h1 : univ.image v ⊆ τ (Fin.last k) := fun x hx => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    exact hv.mem_last i
  have h2 := card_le_card h1
  rw [card_image_of_injective _ hv.injective, card_univ, Fintype.card_fin] at h2
  exact h2.trans (h _ (hv.maximal _).prop)

/-- Lew's theorem `C(S) ≤ d'(S)` (Theorem 2.10 of arXiv:2611.20820). -/
theorem collapsibilityNumber_le_lewNumber (hS : IsLowerSet S) (hfin : S.Finite) :
    collapsibilityNumber S ≤ lewNumber S := by
  by_cases h : lewNumber S = ⊤
  · simp [h]
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 h
  rw [← hd]
  exact (isCollapsible_of_isExclusionSequence_le hfin hS
    (lewNumber_le_iff.1 hd.symm.le)).collapsibilityNumber_le

section DecidableEq

variable [DecidableEq α]

/-- A finite complex all of whose vertices are cone points is a simplex. -/
theorem exists_eq_simplex (hS : IsLowerSet S) (hfin : S.Finite) (h0 : ∅ ∈ S)
    (h : ∀ v, {v} ∈ S → IsConePoint S v) : ∃ τ : Finset α, S = {ρ | ρ ⊆ τ} := by
  obtain ⟨τ, -, hτ⟩ := hfin.exists_le_maximal h0
  refine ⟨τ, Set.ext fun s => ⟨fun hs x hx => ?_, fun hs => hS hs hτ.prop⟩⟩
  have hx' : {x} ∈ S := hS (singleton_subset_iff.2 hx) hs
  exact hτ.le_of_ge (h x hx' τ hτ.prop) (subset_insert x τ) (mem_insert_self x τ)

/-- **`θ(S) ≤ d'(S)`** (Bıyıkoğlu–Civan; Theorem 2.13 of arXiv:2611.20820), for a finite complex. -/
theorem thetaLE_of_isExclusionSequence_le (hS : IsLowerSet S) (hfin : S.Finite) (h0 : ∅ ∈ S)
    (h : ∀ (k : ℕ) (v : Fin k → α) (τ : Fin (k + 1) → Finset α),
      IsExclusionSequence S v τ → k ≤ d) : ThetaLE d S := by
  induction hn : S.ncard using Nat.strong_induction_on generalizing S d with
  | _ n ih =>
  by_cases hc : ∀ v, {v} ∈ S → IsConePoint S v
  · obtain ⟨τ, rfl⟩ := exists_eq_simplex hS hfin h0 hc
    exact .simplex _ _
  push Not at hc
  obtain ⟨v, hv, hc⟩ := hc
  obtain ⟨s, hs, hvs⟩ : ∃ s ∈ S, insert v s ∉ S := by simpa [IsConePoint] using hc
  obtain ⟨τ₀, hsτ, hτ₀⟩ := hfin.exists_le_maximal hs
  have hvτ₀ : v ∉ τ₀ := fun h => hvs (hS (insert_subset h hsτ) hτ₀.prop)
  -- the exclusion sequences of the link, with `v` in front
  have hlink : ∀ (k : ℕ) (w : Fin k → α) (σ : Fin (k + 1) → Finset α),
      IsExclusionSequence (link S {v}) w σ → k + 1 ≤ d := fun k w σ hw => by
    refine h (k + 1) (Fin.cons v w) (Fin.cons τ₀ fun i => insert v (σ i)) ⟨?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hτ₀
      | succ i =>
        have h1 := (hw.maximal i).prop
        have h1' : insert v (σ i) ∈ S := by rw [insert_eq, union_comm]; exact h1.2
        refine ⟨h1', fun ρ hρ hle => ?_⟩
        have hvρ : v ∈ ρ := hle (mem_insert_self _ _)
        have h2 : ρ.erase v ∈ link S {v} := by
          refine ⟨disjoint_singleton_right.2 (notMem_erase v ρ), ?_⟩
          rwa [union_comm, ← insert_eq, insert_erase hvρ]
        have h3 := (hw.maximal i).le_of_ge h2
          (subset_erase.2 ⟨(subset_insert _ _).trans hle, disjoint_singleton_right.1 h1.1⟩)
        exact subset_insert_iff.2 h3
    · intro i
      cases i using Fin.cases with
      | zero => exact hvτ₀
      | succ i =>
        have h1 : w i ≠ v := fun he =>
          disjoint_singleton_right.1 (hw.maximal (Fin.last k)).prop.1 (he ▸ hw.mem_last i)
        simpa [h1] using hw.notMem i
    · intro i j hij
      cases j using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ j =>
        cases i using Fin.cases with
        | zero => simp
        | succ i =>
          simpa using Or.inr (hw.mem i j (by simpa [← Fin.succ_castSucc] using hij))
  have hd : 1 ≤ d := by
    obtain ⟨τ₁, -, hτ₁⟩ := (hfin.subset fun s (hs : s ∈ link S {v}) =>
      hS subset_union_left hs.2).exists_le_maximal (empty_mem_link hv)
    exact hlink 0 Fin.elim0 (fun _ => τ₁) ⟨fun _ => hτ₁, fun i => i.elim0, fun i => i.elim0⟩
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have hlt := ncard_vertexDeletion_lt hfin hv
  refine .step v hv hc (ih _ (hn ▸ hlt) (isLowerSet_vertexDeletion hS)
    (hfin.subset fun _ h => h.1) ⟨h0, notMem_empty v⟩ (fun k w σ hw => ?_) rfl)
    (ih _ ?_ (isLowerSet_link hS _) (hfin.subset fun s hs => hS subset_union_left hs.2)
      (empty_mem_link hv) (fun k w σ hw => by have := hlink k w σ hw; omega) rfl)
  · -- maximal faces of the deletion extend to maximal faces of `S`
    choose τ hστ hτ using fun i => hfin.exists_le_maximal (hw.maximal i).prop.1
    refine h k w τ ⟨hτ, fun i hi => ?_, fun i j hij => hστ j (hw.mem i j hij)⟩
    have h1 : w i ≠ v := fun he =>
      (hw.maximal (Fin.last k)).prop.2 (he ▸ hw.mem_last i)
    have h2 : (τ i.castSucc).erase v ∈ vertexDeletion S v :=
      ⟨hS (erase_subset _ _) (hτ _).prop, notMem_erase _ _⟩
    exact hw.notMem i ((hw.maximal i.castSucc).le_of_ge h2
      (subset_erase.2 ⟨hστ _, (hw.maximal i.castSucc).prop.2⟩) (mem_erase.2 ⟨h1, hi⟩))
  · rw [← hn]
    refine lt_of_le_of_lt (Set.ncard_le_ncard (fun s hs => ?_)
      (hfin.subset fun _ (h : _ ∈ vertexDeletion S v) => h.1)) hlt
    exact ⟨hS subset_union_left hs.2, disjoint_singleton_right.1 hs.1⟩

theorem thetaNumber_le_lewNumber (hS : IsLowerSet S) (hfin : S.Finite) (h0 : ∅ ∈ S) :
    thetaNumber S ≤ lewNumber S := by
  by_cases h : lewNumber S = ⊤
  · simp [h]
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 h
  rw [← hd]
  exact thetaNumber_le_iff.2 (thetaLE_of_isExclusionSequence_le hS hfin h0
    (lewNumber_le_iff.1 hd.symm.le))

end DecidableEq

/-! ### Independence complexes -/

variable {V : Type*} (G : SimpleGraph V)

/-- The **independence complex** of the graph `G`: the family of its finite independent sets. -/
def independentFaces : Set (Finset V) := {s | G.IsIndepSet (s : Set V)}

theorem isLowerSet_independentFaces : IsLowerSet (independentFaces G) :=
  fun _ _ hba ha => Set.Pairwise.mono (coe_subset.2 hba) ha

theorem empty_mem_independentFaces : ∅ ∈ independentFaces G := by
  simp [independentFaces, SimpleGraph.IsIndepSet]

theorem mem_independentFaces {s : Finset V} :
    s ∈ independentFaces G ↔ ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y := by
  refine ⟨fun h x hx y hy hxy => h hx hy hxy.ne hxy, fun h x hx y hy _ => h x hx y hy⟩

/-- **Lew's description of `d'` for induced subcomplexes of independence complexes** (Lemma 2.11 of
arXiv:2611.20820): for a finite set `Z` of vertices there is an exclusion sequence with `k` vertices
of the independence complex of `G[Z]` if and only if there are vertices `p₀, …, p_{k-1}` in `Z`,
different and pairwise nonadjacent, and `q₀, …, q_{k-1}` in `Z` such that `pᵢ` is adjacent to `qᵢ`,
and `pⱼ` is not adjacent to `qᵢ` for `j < i`. -/
theorem exists_isExclusionSequence_induced_iff (Z : Finset V) {k : ℕ} :
    (∃ (v : Fin k → V) (τ : Fin (k + 1) → Finset V),
      IsExclusionSequence (induced (independentFaces G) Z) v τ) ↔
    ∃ p q : Fin k → V, (∀ i, p i ∈ Z ∧ q i ∈ Z) ∧ Function.Injective p ∧
      (∀ i j, ¬ G.Adj (p i) (p j)) ∧
      (∀ i, G.Adj (p i) (q i)) ∧ ∀ i j, j < i → ¬ G.Adj (p j) (q i) := by
  classical
  constructor
  · rintro ⟨v, τ, h⟩
    have h0 : ∀ i, v i ∈ Z := fun i => (h.maximal (Fin.last k)).prop.2 (h.mem_last i)
    have h1 : ∀ i : Fin k, ∃ q ∈ τ i.castSucc, G.Adj (v i) q := fun i => by
      by_contra hcon
      push Not at hcon
      refine h.notMem i ((h.maximal i.castSucc).le_of_ge (y := insert (v i) (τ i.castSucc)) ?_
        (subset_insert _ _) (mem_insert_self _ _))
      have h2 := (mem_independentFaces G).1 (h.maximal i.castSucc).prop.1
      refine ⟨(mem_independentFaces G).2 fun x hx y hy hxy => ?_,
        insert_subset (h0 i) (h.maximal i.castSucc).prop.2⟩
      rcases mem_insert.1 hx with rfl | hx <;> rcases mem_insert.1 hy with rfl | hy
      · exact hxy.ne rfl
      · exact hcon y hy hxy
      · exact hcon x hx hxy.symm
      · exact h2 x hx y hy hxy
    choose q hq hadj using h1
    refine ⟨v, q, fun i => ⟨h0 i, (h.maximal i.castSucc).prop.2 (hq i)⟩, h.injective,
      fun i j => ?_, hadj, fun i j hji => ?_⟩
    · exact (mem_independentFaces G).1 (h.maximal (Fin.last k)).prop.1 _ (h.mem_last i) _
        (h.mem_last j)
    · exact (mem_independentFaces G).1 (h.maximal i.castSucc).prop.1 _
        (h.mem j i.castSucc (Fin.castSucc_lt_castSucc_iff.2 hji)) _ (hq i)
  · rintro ⟨p, q, hZ, hp, hpp, hpq, hpq'⟩
    have hfin : (induced (independentFaces G) Z).Finite :=
      Z.powerset.finite_toSet.subset fun s hs => mem_coe.2 (mem_powerset.2 hs.2)
    have h1 : ∀ i : Fin k,
        insert (q i) ((univ.filter (· < i)).image p) ∈ induced (independentFaces G) Z :=
      fun i => by
      refine ⟨(mem_independentFaces G).2 fun x hx y hy hxy => ?_, insert_subset (hZ i).2
        (image_subset_iff.2 fun j _ => (hZ j).1)⟩
      simp only [mem_insert, mem_image, mem_filter, mem_univ, true_and] at hx hy
      obtain rfl | ⟨a, ha, rfl⟩ := hx <;> obtain rfl | ⟨b, hb, rfl⟩ := hy
      · exact hxy.ne rfl
      · exact hpq' i b hb hxy.symm
      · exact hpq' i a ha hxy
      · exact hpp a b hxy
    have h2 : univ.image p ∈ induced (independentFaces G) Z := by
      refine ⟨(mem_independentFaces G).2 fun x hx y hy hxy => ?_,
        image_subset_iff.2 fun j _ => (hZ j).1⟩
      simp only [mem_image, mem_univ, true_and] at hx hy
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact hpp a b hxy
    choose τ hτ hmax using fun i => hfin.exists_le_maximal (h1 i)
    obtain ⟨σ, hσ, hmax'⟩ := hfin.exists_le_maximal h2
    refine ⟨p, Fin.snoc (α := fun _ => Finset V) τ σ, fun i => ?_, fun i hi => ?_,
      fun i j hij => ?_⟩
    · cases i using Fin.lastCases with
      | last => simpa using hmax'
      | cast i => simpa using hmax i
    · rw [Fin.snoc_castSucc] at hi
      exact (mem_independentFaces G).1 (hmax i).prop.1 _ hi _ (hτ i (mem_insert_self _ _)) (hpq i)
    · cases j using Fin.lastCases with
      | last => simpa using hσ (mem_image_of_mem p (mem_univ i))
      | cast j =>
        rw [Fin.snoc_castSucc]
        exact hτ j (mem_insert_of_mem (mem_image_of_mem p
          (mem_filter.2 ⟨mem_univ _, Fin.castSucc_lt_castSucc_iff.1 hij⟩)))

/-- **Lew's description of `d'` for independence complexes** (Lemma 2.11 of arXiv:2611.20820): there
is an exclusion sequence with `k` vertices if and only if there are vertices `p₀, …, p_{k-1}`,
different and pairwise nonadjacent, and `q₀, …, q_{k-1}` such that `pᵢ` is adjacent to `qᵢ`, and
`pⱼ` is not adjacent to `qᵢ` for `j < i`. -/
theorem exists_isExclusionSequence_independentFaces_iff [Finite V] {k : ℕ} :
    (∃ (v : Fin k → V) (τ : Fin (k + 1) → Finset V),
      IsExclusionSequence (independentFaces G) v τ) ↔
    ∃ p q : Fin k → V, Function.Injective p ∧ (∀ i j, ¬ G.Adj (p i) (p j)) ∧
      (∀ i, G.Adj (p i) (q i)) ∧ ∀ i j, j < i → ¬ G.Adj (p j) (q i) := by
  have := Fintype.ofFinite V
  have h : induced (independentFaces G) univ = independentFaces G := by
    ext s
    simp [mem_induced]
  rw [← h, exists_isExclusionSequence_induced_iff]
  simp only [mem_univ, and_self, implies_true, true_and]

end TopComb.Leray
