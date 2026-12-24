module

public import TopComb.Mackey.OrdinaryTheoryLie.CellularMaps
public import TopComb.Mackey.OrdinaryTheoryLie.ComplexPairs

/-!
# The homomorphism of a correspondence on relative complexes

Let `h` and `k` be ordinary homology theories for a topological group `G`, and let `S` be a span of
homology theories between them such that the correspondence `Γ_n = S.relation n` is the graph of a
homomorphism on the pairs `(X_{<n+1}, X_{<n})` of a relative `G`-complex `(X, A)`.

* `RelGCWComplex.overRelation`: the image of `Γ_n(X_{<n+1}, X_{<n})` in
  `h_n(X, X_{<n}) × k_n(X, X_{<n})`; it is a graph (`isAdditiveGraph_overRelation`);
* `RelGCWComplex.cellularRelation`: the pairs in `h_n(X, A) × k_n(X, A)` whose images in
  `h_n(X, X_{<n}) × k_n(X, X_{<n})` belong to it. This is the graph of a homomorphism
  `h_n(X, A) → k_n(X, A)` (`isAdditiveGraph_cellularRelation`);
* `RelGCWComplex.cellularRelation_map`: it is natural for all `G`-maps of pairs. In particular it
  does not depend on the cell structure.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Function

namespace TopComb

universe u v w x

variable {G : Type u} [Group G] [TopologicalSpace G]

open GTopPair

namespace RelGCWComplex

variable {P Q : GTopPair G}
  (K : RelGCWComplex.{u, u} G (univ : Set P.carrier) (P.sub : Set P.carrier))
  (K' : RelGCWComplex.{u, u} G (univ : Set Q.carrier) (Q.sub : Set Q.carrier))
  {h k : GHomologyTheory.{v} G} (S : TheorySpan.{u, v, w, x} h k)

/-- The image of `Γ_n(X_{<n+1}, X_{<n})` in `h_n(X, X_{<n}) × k_n(X, X_{<n})`. -/
def overRelation (n : ℕ) : AddSubgroup ((h.h n).obj (K.over n) × (k.h n).obj (K.over n)) :=
  (S.relation n (K.layer n)).map
    ((h.map n (K.layerToOver n)).prodMap (k.map n (K.layerToOver n)))

/-- The pairs in `h_n(X, A) × k_n(X, A)` whose images in `h_n(X, X_{<n}) × k_n(X, X_{<n})` come
from the correspondence `Γ_n(X_{<n+1}, X_{<n})`. -/
def cellularRelation (n : ℕ) : AddSubgroup ((h.h n).obj P × (k.h n).obj P) :=
  (K.overRelation S n).comap ((h.map n (K.toOver n)).prodMap (k.map n (K.toOver n)))

variable {K S}

theorem mem_overRelation {n : ℕ} {x y} : (x, y) ∈ K.overRelation S n ↔
    ∃ x' y', (x', y') ∈ S.relation n (K.layer n) ∧ h.map n (K.layerToOver n) x' = x ∧
      k.map n (K.layerToOver n) y' = y := by
  constructor
  · rintro ⟨⟨x', y'⟩, h1, h2⟩
    exact ⟨x', y', h1, congrArg Prod.fst h2, congrArg Prod.snd h2⟩
  · rintro ⟨x', y', h1, rfl, rfl⟩
    exact ⟨(x', y'), h1, rfl⟩

theorem mem_cellularRelation {n : ℕ} {x y} : (x, y) ∈ K.cellularRelation S n ↔
    (h.map n (K.toOver n) x, k.map n (K.toOver n) y) ∈ K.overRelation S n :=
  Iff.rfl

theorem overRelation_le {n : ℕ} {x y} (hxy : (x, y) ∈ K.overRelation S n) :
    (x, y) ∈ S.relation n (K.over n) := by
  obtain ⟨x', y', h1, rfl, rfl⟩ := mem_overRelation.1 hxy
  exact TheorySpan.relation_map _ h1

/-- If `(X, A)` has no cells of dimension less than `n`, the pairs of the cellular relation in
degree `n` belong to the correspondence `Γ_n(X, A)`. -/
theorem cellularRelation_le {n : ℕ} (hn : K.skel n ≤ P.sub) {x y}
    (hxy : (x, y) ∈ K.cellularRelation S n) : (x, y) ∈ S.relation n P := by
  let e : K.over n ⟶ P := ⟨EquivariantMap.id G _, fun x hx => hn hx⟩
  have h1 := TheorySpan.relation_map e (overRelation_le (mem_cellularRelation.1 hxy))
  rw [h.map_map, k.map_map] at h1
  have h2 : K.toOver n ≫ e = 𝟙 P := rfl
  rwa [h2, h.map_id, k.map_id] at h1

/-! ### Naturality -/

theorem overRelation_map_of_cellular (f : P ⟶ Q)
    (hf : ∀ n, ∀ x ∈ K.skeletonLT n, f.toMap x ∈ K'.skeletonLT n) {n : ℕ} {x y}
    (hxy : (x, y) ∈ K.overRelation S n) :
    (h.map n (⟨f.toMap, hf n⟩ : K.over n ⟶ K'.over n) x,
      k.map n (⟨f.toMap, hf n⟩ : K.over n ⟶ K'.over n) y) ∈ K'.overRelation S n := by
  obtain ⟨x', y', h1, rfl, rfl⟩ := mem_overRelation.1 hxy
  let f' : K.layer n ⟶ K'.layer n := withinMap f.toMap (hf (n + 1)) fun z _ hz => hf n z hz
  refine mem_overRelation.2 ⟨_, _, TheorySpan.relation_map f' h1, ?_, ?_⟩
  · rw [h.map_map, h.map_map]
    rfl
  · rw [k.map_map, k.map_map]
    rfl

variable [IsTopologicalGroup G]

/-- **The cellular relation is natural** for all `G`-maps of pairs. -/
theorem cellularRelation_map (f : P ⟶ Q) {n : ℕ} {x y} (hxy : (x, y) ∈ K.cellularRelation S n) :
    (h.map n f x, k.map n f y) ∈ K'.cellularRelation S n := by
  obtain ⟨f', hff', -, hf'⟩ := GTopPair.exists_cellular K K' f
  rw [h.map_eq_of_gHomotopic n hff', k.map_eq_of_gHomotopic n hff']
  have h1 := overRelation_map_of_cellular K' f' hf' (mem_cellularRelation.1 hxy)
  refine mem_cellularRelation.2 ?_
  rw [h.map_map, k.map_map] at h1 ⊢
  exact h1

/-! ### The graph property -/

variable {a : Prop} (hK : K.IsFiniteOr a) (ha : a → h.IsAdditive) (ha' : a → k.IsAdditive)
  (hh : h.IsOrdinary) (hk : k.IsOrdinary)
  (hS : ∀ n : ℕ, IsAdditiveGraph (S.relation n (K.layer n)))

include hK ha hh hS in
theorem isAdditiveGraph_overRelation (n : ℕ) : IsAdditiveGraph (K.overRelation S n) := by
  constructor
  · intro x
    obtain ⟨x, rfl⟩ := hh.surjective_layerToOver hK ha n x
    obtain ⟨y, hy⟩ := (hS n).1 x
    exact ⟨_, mem_overRelation.2 ⟨x, y, hy, rfl, rfl⟩⟩
  · intro y hy
    obtain ⟨x, y, hxy, hx, rfl⟩ := mem_overRelation.1 hy
    obtain ⟨z, rfl⟩ := hh.mem_ker_layerToOver hK ha hx
    obtain ⟨z', hz'⟩ := (hS (n + 1)).1 z
    have h1 : (h.map (n + 1) (K.layerToOver (n + 1)) z, k.map (n + 1) (K.layerToOver (n + 1)) z') ∈
        S.relation (n + 1) (K.over (n + 1)) := TheorySpan.relation_map _ hz'
    have h2 := TheorySpan.relation_tripleδ (K.skel n) (K.skel (n + 1)) h1
    rw [(hS n).unique hxy h2]
    exact (k.exact_tripleδ_incl (K.skel_mono n.le_succ) n _).2 ⟨_, rfl⟩

include hK ha ha' hh hk hS in
/-- **The cellular relation is the graph of a homomorphism** `h_n(X, A) → k_n(X, A)`. -/
theorem isAdditiveGraph_cellularRelation (n : ℕ) : IsAdditiveGraph (K.cellularRelation S n) := by
  have hg := isAdditiveGraph_overRelation hK ha hh hS n
  constructor
  · intro x
    obtain ⟨y, hy⟩ := hg.1 (h.map n (K.toOver n) x)
    suffices hs : ∃ y', k.map n (K.toOver n) y' = y by
      obtain ⟨y', rfl⟩ := hs
      exact ⟨y', hy⟩
    cases n with
    | zero =>
      exact (k.bijective_map_of_inverse 0 (K.toOver 0)
        ⟨EquivariantMap.id G _, fun x hx => K.skeletonLT_zero.subset hx⟩ (fun _ => rfl)
        fun _ => rfl).2 y
    | succ n =>
      refine hk.mem_range_toOver hK ha' ((hS n).2 _ ?_)
      have h1 := TheorySpan.relation_tripleδ (K.skel n) (K.skel (n + 1))
        (q := n) (overRelation_le hy)
      have h2 : h.tripleδ (K.skel n) (K.skel (n + 1)) n
          (h.map (n + 1) (K.toOver (n + 1)) x) = 0 := by
        have h3 : h.map (n + 1) (K.toOver (n + 1)) x =
            h.map (n + 1) (changeSub (K.skel_mono n.le_succ)) (h.map (n + 1) (K.toOver n) x) :=
          (h.map_map _ (K.toOver n) (changeSub (K.skel_mono n.le_succ)) x).symm
        rw [h3]
        exact (h.exact_proj_tripleδ (K.skel_mono n.le_succ) n _).2 ⟨_, rfl⟩
      exact h2 ▸ h1
  · intro y hy
    have hy := mem_cellularRelation.1 hy
    rw [map_zero] at hy
    exact (hk.injective_toOver hK ha' (m := n) le_rfl) ((hg.2 _ hy).trans (map_zero _).symm)

end RelGCWComplex

end TopComb
