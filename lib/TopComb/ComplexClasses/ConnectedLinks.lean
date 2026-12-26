module

public import TopComb.CohenMacaulay.Purity
public import PaperLib.AlgebraicTopology.SimplicialComplex.EdgePathGroup.Realization
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.LocallyPathConnected

/-!
# Complexes with connected links

Let `K` be a simplicial complex of finite dimension such that the link of every face, including the
empty face, is connected if its dimension is at least one. Then `K` is pure, and any two facets are
joined by a sequence of facets in which neighbours meet in a face of codimension one: `K` is
strongly connected. This is the lemma from which A. Björner, *Topological methods*, Handbook of
Combinatorics (1995), derives in 11.7 that Cohen–Macaulay complexes are pure and strongly connected.
The results on Cohen–Macaulay complexes over arbitrary rings are in `TopComb.CohenMacaulay.Purity`.

* `TopComb.ComplexClasses.connectedSpace_poly_iff`: the polyhedron of a complex is connected if and
  only if the complex has a vertex and any two vertices are joined by a path of edges;
* `TopComb.ComplexClasses.HasConnectedLinks`: the condition on the links;
* `TopComb.ComplexClasses.HasConnectedLinks.exists_isPure`,
  `TopComb.ComplexClasses.HasConnectedLinks.facet_reachable`: purity and strong connectedness.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti

namespace TopComb.ComplexClasses

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {σ τ : Finset ι}

/-! ### Connected complexes -/

/-- **Connected complexes.** The polyhedron of a complex is connected if and only if the complex has
a vertex and any two vertices are joined by a path of edges. -/
theorem connectedSpace_poly_iff : ConnectedSpace (Nerve.Poly K) ↔ (∃ v, {v} ∈ K) ∧
    ∀ v w, {v} ∈ K → {w} ∈ K →
      Relation.ReflTransGen (fun a b => ({a, b} : Finset ι) ∈ K) v w := by
  let e := PreCx.polyHomeomorph (⊤ : AbstractSimplicialComplex ι)
    (PreAbstractSimplicialComplex.le_top K)
  have hc : ConnectedSpace (Nerve.Poly K) ↔ PathConnectedSpace (PreCx.toCx K).Realization := by
    rw [pathConnectedSpace_iff_connectedSpace]
    exact ⟨fun h => e.symm.surjective.connectedSpace e.symm.continuous,
      fun h => e.surjective.connectedSpace e.continuous⟩
  have hedge : ∀ a b : {a : ι // ({a} : Finset ι) ∈ K}, (PreCx.toCx K).IsEdge a b ↔
      ({a.1, b.1} : Finset ι) ∈ K := by
    intro a b
    have hmem : ({a, b} : Finset {a : ι // ({a} : Finset ι) ∈ K}) ∈ PreCx.toCx K ↔
        ({a.1, b.1} : Finset ι) ∈ K := by
      rw [PreCx.mem_toCx, map_insert, map_singleton]
      rfl
    rw [← hmem, AbstractSimplicialComplex.isEdge_def]
    constructor
    · rintro ⟨s, hs, ha, hb⟩
      exact ((PreCx.toCx K).isRelLowerSet_faces hs).2
        (insert_subset ha (singleton_subset_iff.2 hb)) (insert_nonempty _ _)
    · exact fun h => ⟨_, h, mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _)⟩
  rw [hc]
  constructor
  · intro h
    obtain ⟨x⟩ := h.nonempty
    refine ⟨?_, fun v w hv hw => ?_⟩
    · obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces (e x).2).1
      exact ⟨v, singleton_mem_of_mem (e x).2 hv⟩
    · obtain ⟨p⟩ := AbstractSimplicialComplex.nonempty_edgePath_of_pathConnectedSpace_realization
        (PreCx.toCx K) ⟨v, hv⟩ ⟨w, hw⟩
      have key : ∀ {a b : {a : ι // ({a} : Finset ι) ∈ K}}, (PreCx.toCx K).EdgePath a b →
          Relation.ReflTransGen (fun a b => ({a, b} : Finset ι) ∈ K) a.1 b.1 := by
        intro a b p
        induction p with
        | nil => exact .refl
        | cons h _ ih => exact .head ((hedge _ _).1 h) ih
      exact key p
  · rintro ⟨⟨v, hv⟩, h⟩
    refine AbstractSimplicialComplex.pathConnectedSpace_realization_of_edgePath
      (PreCx.toCx K) ⟨v, hv⟩ fun w => ?_
    have key : ∀ b, Relation.ReflTransGen (fun a b => ({a, b} : Finset ι) ∈ K) v b →
        ∀ hb, Nonempty ((PreCx.toCx K).EdgePath ⟨v, hv⟩ ⟨b, hb⟩) := by
      intro b hb
      induction hb with
      | refl => exact fun _ => ⟨.nil⟩
      | @tail a b _ hab ih =>
        intro hb
        obtain ⟨p⟩ := ih (singleton_mem_of_mem hab (mem_insert_self a _))
        exact ⟨p.append (.cons ((hedge _ _).2 hab) .nil)⟩
    exact key w.1 (h v w.1 hv w.2) w.2

/-! ### Connected links -/

variable (K) in
/-- The links of all faces of `K`, including the empty face, that have dimension at least one are
connected. -/
def HasConnectedLinks : Prop :=
  ∀ σ ∈ augFaces K, ∀ τ ∈ link K σ, 2 ≤ τ.card → ConnectedSpace (Nerve.Poly (link K σ))

/-- The condition is inherited by links. -/
theorem HasConnectedLinks.link (h : HasConnectedLinks K) (σ : Finset ι) :
    HasConnectedLinks (link K σ) := by
  by_cases hσ : σ ∈ augFaces K
  · intro τ hτ ρ hρ h2
    rw [link_link ((mem_augFaces_link hσ).1 hτ).1.symm] at hρ ⊢
    exact h _ (union_mem_augFaces_of_mem_link hσ hτ) ρ hρ h2
  · rw [link_eq_bot_of_notMem_augFaces hσ]
    intro τ _ ρ hρ
    exact absurd (mem_link.1 hρ).1 notMem_bot

theorem HasConnectedLinks.reflTransGen (h : HasConnectedLinks K) (hτ : τ ∈ K) (h2 : 2 ≤ τ.card)
    {v w : ι} (hv : {v} ∈ K) (hw : {w} ∈ K) :
    Relation.ReflTransGen (fun a b => ({a, b} : Finset ι) ∈ K) v w := by
  have := h ∅ empty_mem_augFaces τ (by rwa [link_empty]) h2
  rw [link_empty] at this
  exact (connectedSpace_poly_iff.1 this).2 v w hv hw

/-- Complexes that are Cohen–Macaulay over some nontrivial ring have connected links. -/
theorem _root_.TopComb.IsCohenMacaulay.hasConnectedLinks {R : Type*} [CommRing R] [Nontrivial R]
    (h : IsCohenMacaulay R K) : HasConnectedLinks K := fun σ hσ _ hτ h2 =>
  connectedSpace_poly_iff.2 (isAcyclicBelow_two_iff.1 ((h σ hσ _ hτ).mono h2))

/-- In a complex with connected links no face has more vertices than a maximal face. -/
theorem HasConnectedLinks.card_le_of_maximal (h : HasConnectedLinks K)
    (hσ : Maximal (· ∈ K) σ) (hτ : τ ∈ K) : τ.card ≤ σ.card := by
  induction hn : σ.card using Nat.strong_induction_on generalizing K σ τ with
  | _ n ih =>
    subst hn
    by_contra! hlt
    have hσpos := card_pos.2 (K.isRelLowerSet_faces hσ.1).1
    -- all faces that contain a vertex of a maximal face of the size of `σ` are small
    have key : ∀ ρ, Maximal (· ∈ K) ρ → ρ.card = σ.card → ∀ v ∈ ρ, ∀ s ∈ K, v ∈ s →
        s.card ≤ σ.card := by
      intro ρ hρ hρσ v hv s hs hvs
      rcases (s.erase v).eq_empty_or_nonempty with he | hne
      · have := card_erase_add_one hvs
        rw [he, card_empty] at this
        omega
      · have hne' : (ρ.erase v).Nonempty := by
          rw [nonempty_iff_ne_empty]
          intro he
          have hρv : ρ ⊆ s := fun w hw => by
            by_cases hwv : w = v
            · rwa [hwv]
            · exact absurd (mem_erase.2 ⟨hwv, hw⟩) (he ▸ notMem_empty w)
          obtain ⟨w, hw⟩ := hne
          exact absurd (mem_erase.2 ⟨(mem_erase.1 hw).1, hρ.2 hs hρv (mem_erase.1 hw).2⟩)
            (he ▸ notMem_empty w)
        have h₁ := card_erase_add_one hv
        have h₂ := card_erase_add_one hvs
        have := ih _ (by omega) (h.link {v}) (maximal_erase_link hρ hv hne')
          (erase_mem_link hs hvs hne) rfl
        omega
    -- every vertex lies in a maximal face of the size of `σ`
    obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ.1).1
    obtain ⟨w, hw⟩ := (K.isRelLowerSet_faces hτ).1
    have hreach := h.reflTransGen hτ (by omega) (singleton_mem_of_mem hσ.1 hv)
      (singleton_mem_of_mem hτ hw)
    have hall : ∃ ρ, Maximal (· ∈ K) ρ ∧ ρ.card = σ.card ∧ w ∈ ρ := by
      clear hτ hlt hw
      induction hreach with
      | refl => exact ⟨σ, hσ, rfl, hv⟩
      | @tail a b _ hab ih' =>
        obtain ⟨ρ, hρ, hρσ, ha⟩ := ih'
        by_cases hba : b = a
        · exact ⟨ρ, hρ, hρσ, hba ▸ ha⟩
        -- a face of maximal size that contains the edge `{a, b}`
        have hbd := key ρ hρ hρσ a ha
        obtain ⟨μ, ⟨hμK, hμ⟩, hmax⟩ : ∃ μ, (μ ∈ K ∧ {a, b} ⊆ μ) ∧
            ∀ s, s ∈ K ∧ {a, b} ⊆ s → s.card ≤ μ.card := by
          have hb : ∀ n, (∃ μ, (μ ∈ K ∧ {a, b} ⊆ μ) ∧ μ.card = n) → n ≤ σ.card := by
            rintro _ ⟨μ, ⟨hμ, hμ'⟩, rfl⟩
            exact hbd μ hμ (hμ' (mem_insert_self a _))
          classical
          have h₀ : ∃ μ, (μ ∈ K ∧ {a, b} ⊆ μ) ∧ μ.card = ({a, b} : Finset ι).card :=
            ⟨{a, b}, ⟨hab, Subset.rfl⟩, rfl⟩
          obtain ⟨μ, hμ, hμn⟩ := Nat.findGreatest_spec
            (P := fun n => ∃ μ, (μ ∈ K ∧ {a, b} ⊆ μ) ∧ μ.card = n) (hb _ h₀) h₀
          exact ⟨μ, hμ, fun s hs => hμn ▸ Nat.le_findGreatest (hb _ ⟨s, hs, rfl⟩) ⟨s, hs, rfl⟩⟩
        have haμ : a ∈ μ := hμ (mem_insert_self a _)
        have hbμ : b ∈ μ := hμ (mem_insert_of_mem (mem_singleton_self b))
        have hμmax : Maximal (· ∈ K) μ :=
          ⟨hμK, fun s hs hle => (eq_of_subset_of_card_le hle (hmax s ⟨hs, hμ.trans hle⟩)).ge⟩
        refine ⟨μ, hμmax, le_antisymm (hbd μ hμK haμ) ?_, hbμ⟩
        have h₁ := card_erase_add_one ha
        have h₂ := card_erase_add_one haμ
        have hneμ : (μ.erase a).Nonempty := ⟨b, mem_erase.2 ⟨hba, hbμ⟩⟩
        by_contra! hlt'
        have hneρ : (ρ.erase a).Nonempty := by
          have := card_pos.2 hneμ
          exact card_pos.1 (by omega)
        have := ih _ (by omega) (h.link {a}) (maximal_erase_link hμmax haμ hneμ)
          (erase_mem_link hρ.1 ha hneρ) rfl
        omega
    obtain ⟨ρ, hρ, hρσ, hw'⟩ := hall
    exact (key ρ hρ hρσ w hw' τ hτ hw).not_gt hlt

/-- **Complexes of finite dimension with connected links are pure.** -/
theorem HasConnectedLinks.exists_isPure (h : HasConnectedLinks K) {n : ℕ}
    (hn : ∀ τ ∈ K, τ.card ≤ n) : ∃ d, IsPure K d := by
  by_cases hK : ∃ σ, σ ∈ K
  · obtain ⟨σ, hσ⟩ := hK
    obtain ⟨τ, -, hτ⟩ := exists_maximal_of_card_le hn hσ
    refine ⟨τ.card - 1, isPure_iff.2 fun ρ hρ => ?_⟩
    have hpos := card_pos.2 (K.isRelLowerSet_faces hτ.1).1
    obtain ⟨μ, hρμ, hμ⟩ := exists_maximal_of_card_le hn hρ
    have := (h.card_le_of_maximal hτ hμ.1).antisymm (h.card_le_of_maximal hμ hτ.1)
    exact ⟨μ, hμ.1, hρμ, by omega⟩
  · exact ⟨0, isPure_iff.2 fun σ hσ => absurd ⟨σ, hσ⟩ hK⟩

/-- **Pure complexes with connected links are strongly connected**: any two faces of the dimension
`d` of `K` are joined by a sequence of faces of dimension `d` in which neighbours have at least `d`
common vertices. -/
theorem HasConnectedLinks.facet_reachable {d : ℕ} (h : HasConnectedLinks K) (hK : IsPure K d)
    (hσ : σ ∈ K) (hτ : τ ∈ K) (hσd : σ.card = d + 1) (hτd : τ.card = d + 1) :
    Relation.ReflTransGen (FacetAdjacent K d) σ τ := by
  induction d generalizing K σ τ with
  | zero => exact .single ⟨hσ, hτ, hσd, hτd, Nat.zero_le _⟩
  | succ d ih =>
    -- facets with a common vertex are joined in the link of this vertex
    have key : ∀ {σ τ : Finset ι} (v : ι), σ ∈ K → τ ∈ K → σ.card = d + 2 → τ.card = d + 2 →
        v ∈ σ → v ∈ τ → Relation.ReflTransGen (FacetAdjacent K (d + 1)) σ τ := by
      intro σ τ v hσ hτ hσd hτd hvσ hvτ
      have hcard : ∀ {σ : Finset ι}, σ.card = d + 2 → v ∈ σ → (σ.erase v).card = d + 1 :=
        fun h h' => by rw [card_erase_of_mem h', h]; rfl
      have hpure : IsPure (K.link {v}) d := by simpa using hK.link (σ := {v})
      have := ih (h.link {v}) hpure
        (erase_mem_link hσ hvσ (card_pos.1 (by rw [hcard hσd hvσ]; omega)))
        (erase_mem_link hτ hvτ (card_pos.1 (by rw [hcard hτd hvτ]; omega)))
        (hcard hσd hvσ) (hcard hτd hvτ)
      have hlift := this.lift (insert v) (p := FacetAdjacent K (d + 1)) ?_
      · rwa [Function.onFun, insert_erase hvσ, insert_erase hvτ] at hlift
      · rintro s t ⟨hs, ht, hsd, htd, hst⟩
        have hv : ∀ {s : Finset ι}, s ∈ K.link {v} → v ∉ s := fun hs =>
          disjoint_singleton_right.1 (mem_link.1 hs).2.1
        have hm : ∀ {s : Finset ι}, s ∈ K.link {v} → insert v s ∈ K := fun hs => by
          rw [insert_eq, union_comm]
          exact (mem_link.1 hs).2.2
        refine ⟨hm hs, hm ht, by rw [card_insert_of_notMem (hv hs), hsd],
          by rw [card_insert_of_notMem (hv ht), htd], ?_⟩
        rw [← insert_inter_distrib, card_insert_of_notMem fun h' => hv hs (mem_inter.1 h').1]
        omega
    obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
    obtain ⟨w, hw⟩ := (K.isRelLowerSet_faces hτ).1
    have hconn := h.reflTransGen hσ (by omega)
      (singleton_mem_of_mem hσ hv) (singleton_mem_of_mem hτ hw)
    obtain ⟨ρ, hρ, hρd, hwρ, hσρ⟩ : ∃ ρ ∈ K, ρ.card = d + 2 ∧ w ∈ ρ ∧
        Relation.ReflTransGen (FacetAdjacent K (d + 1)) σ ρ := by
      clear hw
      induction hconn with
      | refl => exact ⟨σ, hσ, hσd, hv, .refl⟩
      | @tail a b _ hab ih' =>
        obtain ⟨ρ, hρ, hρd, haρ, hσρ⟩ := ih'
        obtain ⟨μ, hμ, hsub, hμd⟩ := isPure_iff.1 hK _ hab
        exact ⟨μ, hμ, hμd, hsub (mem_insert_of_mem (mem_singleton_self b)),
          hσρ.trans (key a hρ hμ hρd hμd haρ (hsub (mem_insert_self a _)))⟩
    exact hσρ.trans (key w hρ hτ hρd hτd hwρ hw)

end TopComb.ComplexClasses
