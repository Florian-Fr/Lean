import RandomThresholds.FlagLowerAssembly
import RandomThresholds.TopologySelectiveDensity
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds
open TriComplex AbstractSimplicialComplex

namespace MergePartition
variable {n : ℕ} (P : MergePartition (Fin n))

theorem classLabel_idem (v : Fin n) : P.classLabel (P.classLabel v) = P.classLabel v := by
  apply (P.classLabel_eq_iff _ _).mpr
  exact P.block_unique (P.block_mem v) (P.classLabel_mem v)

def blocksUsed (s : Finset (Fin n)) : Finset (Finset (Fin n)) := s.image P.block

theorem blocksUsed_subset (s : Finset (Fin n)) : P.blocksUsed s ⊆ P.blocks := by
  intro A hA
  obtain ⟨v,_,rfl⟩ := mem_image.mp hA
  exact P.block_mem v

theorem blocksUsed_card (s : Finset (Fin n))
    (hs : ∀ v ∈ s, P.classLabel v = v) :
    (P.blocksUsed s).card=s.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb h
  exact (hs a ha).symm.trans (((P.classLabel_eq_iff a b).mpr h).trans (hs b hb))

end MergePartition

namespace TriComplex
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
noncomputable local instance (P : Set F) : Fintype P := Fintype.ofFinite _
noncomputable local instance (P : Set F) : Fintype (X.SupportEdge P) := Fintype.ofFinite _
noncomputable local instance (P : Set F) : Fintype (X.SupportVertex P) := Fintype.ofFinite _

def supportLabels (S : Set F) : Finset V :=
  univ.image (fun v : X.SupportVertex S => v.1)

theorem supportLabels_card (S : Set F) :
    (X.supportLabels S).card=Nat.card (X.SupportVertex S) := by
  rw [supportLabels,card_image_of_injective _ Subtype.val_injective,Finset.card_univ,Nat.card_eq_fintype_card]

theorem supportLabels_mem_iff (S : Set F) (v : V) :
    v ∈ X.supportLabels S ↔ ∃ e : X.SupportEdge S, ∃ b, X.endpoint e.1 b=v := by
  simp [supportLabels,SupportVertex]

theorem supportLabels_card_ge_three (S : Set F) (h : Nonempty S) :
    3 ≤ (X.supportLabels S).card := by
  obtain ⟨f⟩ := h
  let A := (univ : Finset (Fin 3)).image (fun i => X.start (X.boundary f.1 i))
  have hA : A.card = 3 := by
    unfold A
    rw [Finset.card_image_of_injective _ (show Function.Injective (fun i => X.start (X.boundary f.1 i)) from X.corner_inj f.1)]
    simp
  rw [← hA]
  apply card_le_card
  intro v hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  exact (X.supportLabels_mem_iff S _).mpr
    ⟨⟨(X.boundary f.1 i).1,f.1,f.2,i,rfl⟩,(X.boundary f.1 i).2,rfl⟩

/-- A pure closed dense component is the actual flag merger obstruction. -/
def IsFlagMergerSupport (M : ℕ) (S : Set F) : Prop :=
  (X.supportLabels S).card ≤ M ∧
  (X.supportComplex S).DualConnected ∧
  (∀ e : X.SupportEdge S, 2 ≤ (X.supportComplex S).degree e) ∧
  (X.supportComplex S).normalizedChi ≤ 2 ∧
  (Nat.card (X.SupportEdge S):ℤ) > 3 * ((Nat.card (X.supportComplex S).NormalVertex:ℤ)-1)

/-- LM merger criterion, using actual normalized vertices and genuine
near-surface support; the boundary allowance is kept as an explicit
integer function of the number of quotient vertices. -/
def IsLMMergerSupport (M : ℕ) (allow : ℕ → ℕ) (S : Set F) : Prop :=
  (X.supportLabels S).card ≤ M ∧
  (X.supportComplex S).DualConnected ∧
  (X.supportComplex S).freeEdges.card ≤ allow (X.supportLabels S).card ∧
  (X.supportComplex S).normalizedChi ≤ 2 ∧
  (Nat.card S : ℤ) ≥ 2 * (Nat.card (X.supportComplex S).NormalVertex:ℤ)

end TriComplex

/-- The merger predicate is an actual support in an actual partition containing
the chosen classes. This is existential over the other classes to avoid
requiring a specific order of disjoint mergers. Original tests used by the
support meet the chosen classes only. -/
def flagMergerObstruction {n : ℕ} (G : SimpleGraph (Fin n)) (M : ℕ)
    (F : Finset (Finset (Fin n))) : Prop :=
  ∃ P : MergePartition (Fin n),
    let X := originalTriComplex (actualFlagQuotient G.cliqueComplex P.classLabel)
    ∃ S, X.IsFlagMergerSupport M S ∧
      (∀ T, X.IsFlagMergerSupport M T → Nat.card S ≤ Nat.card T) ∧
      F = P.blocksUsed (X.supportLabels S)

def lmMergerObstruction {n : ℕ} (Y : Set (Finset (Fin n))) (M : ℕ) (allow : ℕ → ℕ)
    (F : Finset (Finset (Fin n))) : Prop := by
  let X := actualLMTriComplex Y
  exact ∃ P : MergePartition (Fin n), ∃ S : Set (X.Trigon P.classLabel),
    letI : Finite (X.FoldedEdge P.classLabel) := by unfold TriComplex.FoldedEdge; infer_instance
    letI : Fintype (X.FoldedEdge P.classLabel) := Fintype.ofFinite _
    letI : Fintype (X.Trigon P.classLabel) := Fintype.ofFinite _
    let Q := X.digonQuotient P.classLabel
    Q.IsLMMergerSupport M allow S ∧ F=P.blocksUsed (Q.supportLabels S)

theorem flag_support_label_fixed {n : ℕ} (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n))
    (S : Set (OriginalTriangle (actualFlagQuotient G.cliqueComplex P.classLabel)))
    {v : Fin n}
    (hv : v ∈ (originalTriComplex (actualFlagQuotient G.cliqueComplex P.classLabel)).supportLabels S) :
    P.classLabel v=v := by
  obtain ⟨e,b,rfl⟩ := ((originalTriComplex _).supportLabels_mem_iff S v).mp hv
  obtain ⟨u,w,_,hu,hw⟩ := actualFlagQuotient_edge_lift G.cliqueComplex P.classLabel e.1.property.1.ne e.1.property.2
  cases b
  · change P.classLabel e.1.val.1=e.1.val.1
    rw [← hu]
    exact P.classLabel_idem u
  · change P.classLabel e.1.val.2=e.1.val.2
    rw [← hw]
    exact P.classLabel_idem w

theorem lm_folded_endpoint_fixed {n : ℕ} (Y : Set (Finset (Fin n))) (P : MergePartition (Fin n))
    (e : (actualLMTriComplex Y).FoldedEdge P.classLabel) (b : Bool) :
    P.classLabel ((actualLMTriComplex Y).foldedEndpoint P.classLabel e b) =
      (actualLMTriComplex Y).foldedEndpoint P.classLabel e b := by
  induction e using Quotient.inductionOn with
  | _ e =>
    cases b
    · change P.classLabel (min (P.classLabel _) (P.classLabel _)) = min (P.classLabel _) (P.classLabel _)
      rcases le_total (P.classLabel ((actualLMTriComplex Y).endpoint e.1 false))
        (P.classLabel ((actualLMTriComplex Y).endpoint e.1 true)) with h|h
      · rw [min_eq_left h, P.classLabel_idem]
      · rw [min_eq_right h, P.classLabel_idem]
    · change P.classLabel (max (P.classLabel _) (P.classLabel _)) = max (P.classLabel _) (P.classLabel _)
      rcases le_total (P.classLabel ((actualLMTriComplex Y).endpoint e.1 false))
        (P.classLabel ((actualLMTriComplex Y).endpoint e.1 true)) with h|h
      · rw [max_eq_right h, P.classLabel_idem]
      · rw [max_eq_left h, P.classLabel_idem]

/-- Termination really excludes every offending small normalized support in
the actual flag simplex-image quotient, not a formal abstract complex. -/
theorem flag_terminal_no_dense_support {n : ℕ} (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n))
    (M : ℕ) (ht : PartitionTerminal (flagMergerObstruction G M) P)
    (S : Set (OriginalTriangle (actualFlagQuotient G.cliqueComplex P.classLabel))) :
    ¬ (originalTriComplex (actualFlagQuotient G.cliqueComplex P.classLabel)).IsFlagMergerSupport M S := by
  intro h
  let X := originalTriComplex (actualFlagQuotient G.cliqueComplex P.classLabel)
  let ex (k : ℕ) := ∃ T, X.IsFlagMergerSupport M T ∧ Nat.card T=k
  have he : ∃ k, ex k := ⟨Nat.card S,S,h,rfl⟩
  obtain ⟨T,hT,hcardT⟩ := Nat.find_spec he
  have hmin (U : Set (OriginalTriangle (actualFlagQuotient G.cliqueComplex P.classLabel)))
      (hU : X.IsFlagMergerSupport M U) : Nat.card T ≤ Nat.card U := by
    rw [hcardT]
    exact Nat.find_min' he ⟨U,hU,rfl⟩
  let A := X.supportLabels T
  let F := P.blocksUsed A
  have hcard : F.card=A.card := P.blocksUsed_card A (fun v hv => flag_support_label_fixed G P T hv)
  have hF : 2 ≤ F.card := by
    rw [hcard]
    have h3 : 3 ≤ A.card := X.supportLabels_card_ge_three T hT.2.1.1
    omega
  exact ht F (P.blocksUsed_subset A) hF ⟨P,T,hT,hmin,rfl⟩

set_option linter.style.haveILetI false in
/-- Same exact terminal exclusion for the faithful digon LM quotient.
The near-surface function is a nonnegative integer bound. -/
theorem lm_terminal_no_dense_support {n : ℕ} (Y : Set (Finset (Fin n))) (P : MergePartition (Fin n))
    (M : ℕ) (allow : ℕ → ℕ) (ht : PartitionTerminal (lmMergerObstruction Y M allow) P)
    (S : Set ((actualLMTriComplex Y).Trigon P.classLabel)) :
    let X := actualLMTriComplex Y
    letI : Finite (X.FoldedEdge P.classLabel) := by unfold TriComplex.FoldedEdge; infer_instance
    letI : Fintype (X.FoldedEdge P.classLabel) := Fintype.ofFinite _
    letI : Fintype (X.Trigon P.classLabel) := Fintype.ofFinite _
    ¬ (X.digonQuotient P.classLabel).IsLMMergerSupport M allow S := by
  let X := actualLMTriComplex Y
  letI : Finite (X.FoldedEdge P.classLabel) := by unfold TriComplex.FoldedEdge; infer_instance
  letI : Fintype (X.FoldedEdge P.classLabel) := Fintype.ofFinite _
  letI : Fintype (X.Trigon P.classLabel) := Fintype.ofFinite _
  let Q := X.digonQuotient P.classLabel
  change ¬ Q.IsLMMergerSupport M allow S
  intro h
  let A := Q.supportLabels S
  let F := P.blocksUsed A
  have hfixed (v : Fin n) (hv : v ∈ A) : P.classLabel v=v := by
    obtain ⟨e,b,rfl⟩ := (Q.supportLabels_mem_iff S v).mp hv
    exact lm_folded_endpoint_fixed Y P e.1 b
  have hcard : F.card=A.card := P.blocksUsed_card A hfixed
  have hF : 2 ≤ F.card := by
    rw [hcard]
    have h3 : 3 ≤ A.card := Q.supportLabels_card_ge_three S h.2.1.1
    omega
  exact ht F (P.blocksUsed_subset A) hF ⟨P,S,h,rfl⟩

end RandomThresholds
