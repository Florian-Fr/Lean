module

public import TopComb.CohenMacaulay.Basic

/-!
# Cohen–Macaulay complexes are pure and connected in codimension one

Let `K` be Cohen–Macaulay over a nontrivial commutative ring.

* `TopComb.IsCohenMacaulay.card_le_of_maximal`: no face of `K` has more vertices than a maximal
  face. Hence all maximal faces have the same number of vertices, and
  `TopComb.IsCohenMacaulay.isPure`: **a Cohen–Macaulay complex with a maximal face is pure**.
  `TopComb.IsCohenMacaulay.exists_isPure` is the version for complexes of finite dimension.
* `TopComb.IsCohenMacaulay.facet_reachable`: **a pure Cohen–Macaulay complex of dimension `d` is
  connected in codimension one** (strongly connected): any two faces of dimension `d` are joined by
  a sequence of faces of dimension `d` in which neighbours are equal or meet in a face of dimension
  `d - 1`.

## References

* A. Björner, *Shellable and Cohen–Macaulay partially ordered sets*, Trans. Amer. Math. Soc. 260
  (1980), 159–183.
* M. L. Wachs, *Poset topology: tools and applications*, arXiv:math/0602226.
-/

@[expose] public section

open Finset TauCeti TauCeti.PreAbstractSimplicialComplex PreAbstractSimplicialComplex

namespace TopComb

variable {ι : Type*} [DecidableEq ι] {R : Type*} [CommRing R] [Nontrivial R]
  {K : PreAbstractSimplicialComplex ι} {σ τ : Finset ι}

omit [Nontrivial R] in
/-- If `σ` is a maximal face of `K` and `v ∈ σ`, then `σ \ {v}` is a maximal face of the link
of `v`, if it is not empty. -/
theorem maximal_erase_link (hσ : Maximal (· ∈ K) σ) {v : ι} (hv : v ∈ σ)
    (hne : (σ.erase v).Nonempty) : Maximal (· ∈ link K {v}) (σ.erase v) := by
  refine ⟨(mem_link_iff_of_nonempty hne).2 ⟨by simp, ?_⟩, fun ρ hρ hle => ?_⟩
  · rw [union_comm, singleton_union, insert_erase hv]
    exact hσ.1
  · obtain ⟨-, hdis, hρ⟩ := mem_link.1 hρ
    have h : σ ⊆ ρ ∪ {v} := fun w hw => by
      by_cases hwv : w = v
      · simp [hwv]
      · exact mem_union_left _ (hle (mem_erase.2 ⟨hwv, hw⟩))
    intro w hw
    refine mem_erase.2 ⟨?_, hσ.2 hρ h (mem_union_left _ hw)⟩
    rintro rfl
    exact disjoint_left.1 hdis hw (mem_singleton_self _)

theorem erase_mem_link (hσ : σ ∈ K) {v : ι} (hv : v ∈ σ) (hne : (σ.erase v).Nonempty) :
    σ.erase v ∈ link K {v} := by
  refine (mem_link_iff_of_nonempty hne).2 ⟨by simp, ?_⟩
  rwa [union_comm, singleton_union, insert_erase hv]

/-- **Purity.** In a Cohen–Macaulay complex, no face has more vertices than a maximal face. -/
theorem IsCohenMacaulay.card_le_of_maximal (h : IsCohenMacaulay R K)
    (hσ : Maximal (· ∈ K) σ) (hτ : τ ∈ K) : τ.card ≤ σ.card := by
  induction hn : σ.card using Nat.strong_induction_on generalizing K σ τ with
  | _ n ih =>
    subst hn
    by_contra! hlt
    have hσpos := card_pos.2 (K.isRelLowerSet_faces hσ.1).1
    have hconn : IsAcyclicBelow R K 2 := (h.isAcyclicBelow hτ).mono (by omega)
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
    have hreach := hconn.reflTransGen (singleton_mem_of_mem hσ.1 hv) (singleton_mem_of_mem hτ hw)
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

/-- All maximal faces of a Cohen–Macaulay complex have the same number of vertices. -/
theorem IsCohenMacaulay.card_eq_of_maximal (h : IsCohenMacaulay R K) (hσ : Maximal (· ∈ K) σ)
    (hτ : Maximal (· ∈ K) τ) : σ.card = τ.card :=
  (h.card_le_of_maximal hτ hσ.1).antisymm (h.card_le_of_maximal hσ hτ.1)

omit [DecidableEq ι] in
/-- If the numbers of vertices of the faces are bounded, every face lies in a maximal face. -/
theorem exists_maximal_of_card_le {n : ℕ} (hn : ∀ τ ∈ K, τ.card ≤ n) (hσ : σ ∈ K) :
    ∃ τ, σ ⊆ τ ∧ Maximal (· ∈ K) τ := by
  induction hk : n - σ.card using Nat.strong_induction_on generalizing σ with
  | _ k ih =>
    subst hk
    by_cases hmax : Maximal (· ∈ K) σ
    · exact ⟨σ, Subset.rfl, hmax⟩
    · obtain ⟨τ, hτ, hστ, hne⟩ : ∃ τ ∈ K, σ ⊆ τ ∧ ¬ τ ⊆ σ := by
        by_contra! H
        exact hmax ⟨hσ, fun τ hτ hle => H τ hτ hle⟩
      have h₁ := card_lt_card ⟨hστ, hne⟩
      have h₂ := hn τ hτ
      obtain ⟨ρ, hτρ, hρ⟩ := ih _ (by omega) hτ rfl
      exact ⟨ρ, hστ.trans hτρ, hρ⟩

/-- **Cohen–Macaulay complexes are pure.** If `σ` is a maximal face of a Cohen–Macaulay complex `K`,
then `K` is pure of the dimension of `σ`. -/
theorem IsCohenMacaulay.isPure (h : IsCohenMacaulay R K) (hσ : Maximal (· ∈ K) σ) :
    IsPure K (σ.card - 1) := by
  have hpos := card_pos.2 (K.isRelLowerSet_faces hσ.1).1
  refine isPure_iff.2 fun τ hτ => ?_
  obtain ⟨ρ, hτρ, hρ⟩ := exists_maximal_of_card_le (fun τ => h.card_le_of_maximal hσ) hτ
  exact ⟨ρ, hρ.1, hτρ, by rw [h.card_eq_of_maximal hρ hσ]; omega⟩

/-- A Cohen–Macaulay complex of finite dimension is pure. -/
theorem IsCohenMacaulay.exists_isPure (h : IsCohenMacaulay R K) {n : ℕ}
    (hn : ∀ τ ∈ K, τ.card ≤ n) : ∃ d, IsPure K d := by
  by_cases hK : ∃ σ, σ ∈ K
  · obtain ⟨σ, hσ⟩ := hK
    obtain ⟨τ, -, hτ⟩ := exists_maximal_of_card_le hn hσ
    exact ⟨_, h.isPure hτ⟩
  · exact ⟨0, isPure_iff.2 fun σ hσ => absurd ⟨σ, hσ⟩ hK⟩

variable (K) in
/-- Two faces of `K` of dimension `d` that are equal or meet in a face of dimension `d - 1`. -/
def FacetAdjacent (d : ℕ) (σ τ : Finset ι) : Prop :=
  σ ∈ K ∧ τ ∈ K ∧ σ.card = d + 1 ∧ τ.card = d + 1 ∧ d ≤ (σ ∩ τ).card

/-- **Connectedness in codimension one.** In a pure Cohen–Macaulay complex of dimension `d`, any two
faces of dimension `d` are joined by a sequence of faces of dimension `d` in which neighbours have
at least `d` common vertices. -/
theorem IsCohenMacaulay.facet_reachable {d : ℕ} (h : IsCohenMacaulay R K) (hK : IsPure K d)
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
    have hconn := ((h.isAcyclicBelow hσ).mono (by omega : 2 ≤ σ.card)).reflTransGen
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

end TopComb
