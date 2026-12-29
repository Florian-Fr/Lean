module

public import TopComb.EquitableKneser.Copies
public import TopComb.Index.KneserHypergraphIndex
import all TopComb.Kneser.ColorfulParts

/-!
# Prime uniformity and colorful parts

Each vertex has as many copies as its allowed multiplicity. Projecting a face
of the deleted join on the copies gives an equivariant, inclusion-preserving
tuple of shores. The two ranks use capped sizes of the shores and of their
color sets, respectively. The index obstruction and the functions for
marking shores are those of `TopComb.Kneser.ColorfulParts`.
-/

@[expose] public section

noncomputable section

namespace TopComb.EquitableKneser

open Finset AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TauCeti.SetLike
open TopComb.PFoldDeletedJoin TopComb.PFoldPoints TopComb.ColorfulParts

variable {α β : Type*} [DecidableEq α] [Fintype α] {F : Set (Finset α)}
  {s : α → ℕ} {c : Finset α → β} {p n : ℕ}

/-- The diagonal action on the faces of the deleted join. -/
local instance {G : Type} [Group G] :
    MulAction G (Face (GIndex.E G n).toPreAbstractSimplicialComplex) :=
  (GIndex.E G n).faceMulAction G

private theorem many_colors [Fact p.Prime] (hs : ∀ x, s x < p) (hc : Proper p s F c)
    (e : Fin (n+1) ≃ Σ x, Fin (s x)) (hn : (∑ x, s x) = n+1)
    (hd : 0 < defect p s F) :
    ∃ A : Z p → Finset α, Admissible s A ∧
      defect p s F ≤ capacity (fun i => colors F c (A i)) := by
  classical
  have : Nontrivial (Z p) := by
    have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (Fact.out : p.Prime).one_lt.ne'
    exact inferInstanceAs (Nontrivial (Multiplicative (ZMod p)))
  let b : Fin p ≃ Z p := (Fintype.equivFinOfCardEq (card_Z p)).symm
  let A (σ : Assignment (Z p) n) (i : Z p) : Finset α :=
    (slice σ.val i).image fun v => (e v).1
  let C (σ : Assignment (Z p) n) (i : Z p) := colors F c (A σ i)
  have had (σ) : Admissible s (A σ) := by
    apply admissible_image e
    have hinj : Set.InjOn Sigma.fst (σ.val : Set (Σ _ : Fin (n+1), Z p)) :=
      (TauCeti.mem_indexedJoin_iff.mp σ.property).2
    exact fun _ _ hij => disjoint_slice hinj hij
  have hA (σ) : ¬ ∀ i j, A σ i = A σ j := by
    obtain ⟨⟨v,i⟩,hv⟩ := (TauCeti.mem_indexedJoin_iff.mp σ.property).1
    exact (had σ).not_all (by rw [card_Z]; exact hs)
      ⟨i, _, mem_image_of_mem _ (mem_slice.mpr hv)⟩
  have hC (σ) (h : capacity (C σ) ≠ 0) : ¬ ∀ i j, C σ i = C σ j := by
    intro he
    have hne : (C σ 1).Nonempty := nonempty_iff_ne_empty.mpr fun hz =>
      h ((capacity_zero _).mpr fun i => (he i 1).trans hz)
    obtain ⟨a,ha⟩ := hne
    have hmem (i : Fin p) : a ∈ C σ (b i) := he 1 (b i) ▸ ha
    choose u hu hu' hcu using fun i => mem_colors.mp (hmem i)
    obtain ⟨i,j,hij⟩ := hc u hu (((had σ).reindex b).mono hu')
    exact hij ((hcu i).trans (hcu j).symm)
  let m := covered p s F
  have small (σ) (h : capacity (C σ) = 0) : capacity (A σ) ≤ m := by
    obtain ⟨a,ha,he,hb⟩ := balanced_counts (A σ) (capacity (A σ)) le_rfl
    choose D hD hcard using fun i => exists_subset_card_eq (ha (b i))
    have hav : Avoids s F D := by
      refine ⟨((had σ).reindex b).mono hD, fun i j => ?_, fun i E hE hsub => ?_⟩
      · rw [hcard,hcard]
        exact hb _ _
      · have hh : c E ∈ C σ (b i) := mem_colors.mpr ⟨E,hE,hsub.trans (hD i),rfl⟩
        rw [(capacity_zero _).mp h (b i)] at hh
        exact notMem_empty _ hh
    have hle := hav.le
    simp_rw [hcard] at hle
    rw [Equiv.sum_comp b a, he] at hle
    exact hle
  let rank (σ) := if capacity (C σ) = 0 then capacity (A σ) else m + capacity (C σ)
  let label (σ) := if capacity (C σ) = 0 then sign (mark (A σ)) else sign (mark (C σ))
  have ha (g : Z p) (σ) : A (g • σ) = A σ ∘ (Equiv.mulLeft g⁻¹) := by
    funext i
    change (slice (σ.val.map ⟨(g • ·), MulAction.injective g⟩) i).image (fun v => (e v).1) = _
    rw [slice_map_smul]
    rfl
  have hcol (g : Z p) (σ) : C (g • σ) = C σ ∘ (Equiv.mulLeft g⁻¹) := by
    funext i
    simp only [C, ha, Function.comp_apply]
  have hr (g : Z p) (σ) : rank (g • σ) = rank σ := by
    simp only [rank, hcol, ha, capacity_comp]
  have hl (g : Z p) (σ) : label (g • σ) = g * label σ := by
    simp only [label, hcol, capacity_comp, ha, mark_comp]
    split
    · exact sign_map g _ (mark_ne _) (mark_lt (hA σ))
    · exact sign_map g _ (mark_ne _) (mark_lt (hC σ ‹_›))
  have hcmp (σ τ) (hst : σ ≤ τ) (he : rank σ = rank τ) : label σ = label τ := by
    have hsub (i) : A σ i ⊆ A τ i := image_subset_image (slice_mono hst i)
    by_cases hσ : capacity (C σ) = 0 <;> by_cases hτ : capacity (C τ) = 0
    · simp only [rank, label, hσ, hτ, ↓reduceIte] at he ⊢
      exact congrArg sign (mark_eq hsub he)
    · have := small σ hσ
      simp only [rank,hσ,hτ,↓reduceIte] at he
      omega
    · have := small τ hτ
      simp only [rank,hσ,hτ,↓reduceIte] at he
      omega
    · simp only [rank,label,hσ,hτ,↓reduceIte,Nat.add_right_inj] at he ⊢
      refine congrArg sign (mark_eq ?_ he)
      intro i a ha'
      obtain ⟨E,hE,hEA,rfl⟩ := mem_colors.mp ha'
      exact mem_colors.mpr ⟨E,hE,hEA.trans (hsub i),rfl⟩
  have hpos (σ) : 0 < rank σ := by
    have : capacity (A σ) ≠ 0 := fun hz => hA σ fun i j =>
      ((capacity_zero _).mp hz i).trans ((capacity_zero _).mp hz j).symm
    unfold rank
    split <;> omega
  obtain ⟨σ,hσ⟩ := high_rank rank label hpos hr hl hcmp
  refine ⟨A σ,had σ,?_⟩
  change defect p s F ≤ capacity (C σ)
  change 0 < (∑ x, s x) - m at hd
  change (∑ x, s x) - m ≤ _
  unfold rank at hσ
  split at hσ
  · have := small σ ‹_›
    omega
  · omega


/-- An admissible tuple supports rainbow sets of total size equal to the
equitable defect. Support by a common tuple controls partial transversals
even when some of the rainbow sets are empty. -/
theorem rainbow_support (hp : p.Prime) (hs : ∀ x, s x < p) (hc : Proper p s F c) :
    ∃ (A : Fin p → Finset α) (R : Fin p → Finset (Finset α)), Admissible s A ∧
      (∀ i, ∀ E ∈ R i, E ∈ F ∧ E ⊆ A i) ∧
      (∑ i, #(R i)) = defect p s F ∧ Balanced R ∧ ∀ i, Set.InjOn c (R i) := by
  classical
  by_cases hz : defect p s F = 0
  · exact ⟨fun _ => ∅,fun _ => ∅, by simp [Admissible, Balanced, hz]⟩
  obtain ⟨n,hn⟩ : ∃ n, (∑ x, s x) = n+1 :=
    ⟨(∑ x, s x)-1, by unfold defect at hz; omega⟩
  have hcard : Fintype.card (Σ x, Fin (s x)) = n+1 := by
    simp only [Fintype.card_sigma,Fintype.card_fin,hn]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  have : Fact p.Prime := ⟨hp⟩
  let b := (Fintype.equivFinOfCardEq (card_Z p)).symm
  obtain ⟨A,ha,hcap⟩ := many_colors hs hc e hn (Nat.pos_of_ne_zero hz)
  obtain ⟨a,hcnt,he,hb⟩ := balanced_counts _ _ hcap
  choose R hr hi hcard using fun i => rainbow_selection F c (A i) (a i) (hcnt i)
  refine ⟨fun i => A (b i), fun i => R (b i), ha.reindex b, fun i => hr _,
    ?_, fun i j => ?_, fun i => hi _⟩
  · simp_rw [hcard]
    exact (Equiv.sum_comp b a).trans he
  · rw [hcard,hcard]
    exact hb _ _

end TopComb.EquitableKneser
