module

public import TopComb.Evasive.EdgeAction
public import TopComb.EvasiveProperties.OrbitSums
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-! # Graph query restrictions and the orbit Euler test -/
noncomputable section
open Set Finset TopComb TopComb.EvasiveProperties
namespace TopComb.Evasive.FourFifths

structure GraphProperty (V : Type) where
  value : Set (PotentialEdge V) → Bool
  mono : Monotone value
  invariant : ∀ (e : Equiv.Perm V) (S), value ((potentialEdgeEquiv e) '' S) = value S
  empty : value ∅ = false
  full : value Set.univ = true

def DecidesWithin {V : Type} (f : GraphProperty V) (k : ℕ) : Prop :=
  ∃ T : DecisionTree (PotentialEdge V) Bool, T.depth ≤ k ∧ ∀ S, T.run S = f.value S

theorem decidesWithin_iff {V : Type} (f : GraphProperty V) (k : ℕ) :
    DecidesWithin f k ↔ TopComb.DecidedWithin (id : Set (PotentialEdge V) → Set (PotentialEdge V))
      {S | f.value S = true} k := by
  rw [TopComb.decidedWithin_iff_depth]
  constructor
  · rintro ⟨T,hk,hT⟩
    exact ⟨T, fun S => by simp [hT S], hk⟩
  · rintro ⟨T,hT,hk⟩
    refine ⟨T,hk,fun S => ?_⟩
    have h := hT S
    change T.run S = true ↔ f.value S = true at h
    cases H:T.run S <;> cases F:f.value S <;> simp_all

def GraphProperty.dual {V : Type} (f : GraphProperty V) : GraphProperty V where
  value S := !(f.value Sᶜ)
  mono := by
    intro S T h
    have h' := f.mono (compl_subset_compl.mpr h)
    cases a:f.value Sᶜ <;> cases b:f.value Tᶜ <;> simp_all
  invariant e S := by
    have h : ((potentialEdgeEquiv e) '' S)ᶜ = (potentialEdgeEquiv e) '' Sᶜ := by
      ext x
      change (x ∉ (potentialEdgeEquiv e) '' S) ↔ x ∈ (potentialEdgeEquiv e) '' Sᶜ
      obtain ⟨y,rfl⟩ := (potentialEdgeEquiv e).surjective x
      simp
    rw [h,f.invariant]
  empty := by simp [f.full]
  full := by simp [f.empty]

def dualTree {ι : Type} : DecisionTree ι Bool → DecisionTree ι Bool
  | .answer b => .answer (!b)
  | .query e no yes => .query e (dualTree yes) (dualTree no)

theorem dualTree_depth {ι : Type} (T : DecisionTree ι Bool) :
    (dualTree T).depth = T.depth := by
  induction T with
  | answer b => rfl
  | query e no yes hn hy => simp [dualTree,DecisionTree.depth,hn,hy,max_comm]

theorem dualTree_run {ι : Type} (T : DecisionTree ι Bool) (S : Set ι) :
    (dualTree T).run S = !(T.run Sᶜ) := by
  induction T with
  | answer b => rfl
  | query e no yes hn hy =>
    classical
    by_cases h:e∈S <;> simp [dualTree,DecisionTree.run,h,hn,hy]

theorem DecidesWithin.dual {V : Type} {f : GraphProperty V} {k : ℕ}
    (hf : DecidesWithin f k) : DecidesWithin f.dual k := by
  obtain ⟨T,hk,hT⟩ := hf
  exact ⟨dualTree T, by rwa [dualTree_depth], fun S => by rw [dualTree_run,hT]; rfl⟩

open Classical in
def restrictTree {ι α : Type} (U F : Set ι) :
    DecisionTree ι α → DecisionTree U α
  | .answer a => .answer a
  | .query e no yes => if h : e ∈ U then
      .query ⟨e,h⟩ (restrictTree U F no) (restrictTree U F yes)
    else if e ∈ F then restrictTree U F yes else restrictTree U F no

theorem restrictTree_depth {ι α : Type} (U F : Set ι) (T : DecisionTree ι α) :
    (restrictTree U F T).depth ≤ T.depth := by
  induction T with
  | answer a => exact le_rfl
  | query e no yes hn hy =>
    simp only [restrictTree,DecisionTree.depth]
    split
    · exact Nat.succ_le_succ (max_le_max hn hy)
    · split
      · exact hy.trans (Nat.le_succ_of_le (le_max_right _ _))
      · exact hn.trans (Nat.le_succ_of_le (le_max_left _ _))

theorem restrictTree_run {ι α : Type} (U F : Set ι) (T : DecisionTree ι α)
    (S : Set U) : (restrictTree U F T).run S = T.run ((F \ U) ∪ Subtype.val '' S) := by
  induction T with
  | answer a => rfl
  | query e no yes hn hy =>
    simp only [restrictTree]
    split
    · rename_i hU
      have he : e ∈ (F\U) ∪ Subtype.val '' S ↔ (⟨e,hU⟩ : U) ∈ S := by
        simp [hU,Set.mem_image]
      by_cases hS : (⟨e,hU⟩ : U)∈S
      · rw [DecisionTree.run_query_of_mem hS,DecisionTree.run_query_of_mem (he.mpr hS),hy]
      · rw [DecisionTree.run_query_of_notMem hS,DecisionTree.run_query_of_notMem (mt he.mp hS),hn]
    · rename_i hU
      have he : e ∈ (F\U) ∪ Subtype.val '' S ↔ e∈F := by
        simp only [Set.mem_union,Set.mem_sdiff,hU,not_false_eq_true,and_true]
        exact or_iff_left_of_imp (fun ⟨x,_,hx⟩ => False.elim (hU (hx ▸ x.property)))
      split
      · rename_i hF
        rw [DecisionTree.run_query_of_mem (he.mpr hF),hy]
      · rename_i hF
        rw [DecisionTree.run_query_of_notMem (mt he.mp hF),hn]

def restrictedValue {V : Type} (f : GraphProperty V) (U F : Set (PotentialEdge V))
    (S : Set U) : Bool := f.value ((F\U) ∪ Subtype.val '' S)

theorem restrictedValue_mono {V : Type} (f : GraphProperty V) (U F : Set (PotentialEdge V)) :
    Monotone (restrictedValue f U F) := fun _ _ h =>
  f.mono (Set.union_subset_union_right _ (Set.image_mono h))

theorem restricted_decidedWithin {V : Type} (f : GraphProperty V) {k : ℕ}
    (hf : DecidesWithin f k) (U F : Set (PotentialEdge V)) :
    TopComb.DecidedWithin (askFinset : Finset U→Set U)
      {S : Finset U | restrictedValue f U F S = false} k := by
  obtain ⟨T,hk,hT⟩ := hf
  have h : TopComb.DecidedWithin (askFinset : Finset U→Set U)
      {S : Finset U | restrictedValue f U F S = true} k := by
    rw [TopComb.decidedWithin_iff_depth]
    refine ⟨restrictTree U F T,fun S => ?_,(restrictTree_depth U F T).trans hk⟩
    change (restrictTree U F T).run ↑S = true ↔ restrictedValue f U F ↑S = true
    rw [restrictTree_run,hT]
    rfl
  have hc := decidedWithin_compl_iff.mpr h
  convert hc using 1
  ext S
  cases hS:restrictedValue f U F (S : Set U) <;> simp [hS]

theorem restriction_lower {V : Type} (f : GraphProperty V) (U F : Set (PotentialEdge V)) :
    IsLowerSet {S : Finset U | restrictedValue f U F S = false} := by
  intro S T hTS hS
  change restrictedValue f U F (S:Set U)=false at hS
  change restrictedValue f U F (T:Set U)=false
  have h := restrictedValue_mono f U F (Finset.coe_subset.mpr hTS)
  rw [hS] at h
  cases he:restrictedValue f U F (T:Set U)
  · rfl
  · rw [he] at h
    exact False.elim ((by decide : ¬true ≤ false) h)

open Classical in
theorem orbit_test {V : Type} (f : GraphProperty V) {k : ℕ} (hf : DecidesWithin f k)
    (U F : Set (PotentialEdge V)) [Fintype U] [Nonempty U] (hk : k < Fintype.card U)
    {G : Type} [Group G] [Finite G] [MulAction G U] {p : ℕ} [Fact p.Prime]
    (H : Subgroup G) [H.Normal] (hH : IsPGroup p H) [IsCyclic (G ⧸ H)]
    {κ : Type} [Fintype κ] [DecidableEq κ] (q : U→κ) (hq : Function.Surjective q)
    (horb : ∀ x y, q x=q y ↔ ∃g:G,g•x=y)
    (hinv : ∀ g : G, ∀ S : Finset U,
      restrictedValue f U F (S.map ⟨(g•·),MulAction.injective g⟩ : Finset U) =
        restrictedValue f U F S) :
    ∑ J : Finset κ, (-1:ℤ)^J.card *
      (if restrictedValue f U F (orbitUnion q J : Finset U) then 1 else 0)=0 := by
  let 𝒜 := {S : Finset U | restrictedValue f U F S = false}
  let : Nonempty κ := ⟨q (Classical.choice inferInstance)⟩
  have htotal : ∑ J : Finset κ, (-1:ℤ)^J.card = 0 := by
    rw [← Finset.powerset_univ]
    exact Finset.sum_powerset_neg_one_pow_card_of_nonempty Finset.univ_nonempty
  by_cases hne : 𝒜.Nonempty
  · have hev : ¬IsEvasiveFamily 𝒜 :=
      (restricted_decidedWithin f hf U F).not_isEvasiveProblem (by rwa [Nat.card_eq_fintype_card])
    have hinv' : ∀ g : G, ∀ S ∈ 𝒜, S.map ⟨(g • ·),MulAction.injective g⟩ ∈ 𝒜 := by
      intro g S hS
      change restrictedValue f U F _ = false
      rw [hinv]
      exact hS
    have hs := sum_orbitUnion_eq_zero (restriction_lower f U F) hne hev hinv' H hH hq horb
    have hsum : ∑ J : Finset κ, (-1:ℤ)^J.card =
        (∑ J : Finset κ with orbitUnion q J ∈ 𝒜, (-1:ℤ)^J.card) +
        ∑ J : Finset κ, (-1:ℤ)^J.card *
          (if restrictedValue f U F (orbitUnion q J : Finset U) then 1 else 0) := by
      rw [Finset.sum_filter,←Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun J _ => ?_
      change (-1:ℤ)^J.card = (if restrictedValue f U F _ = false then _ else _) + _
      cases h:restrictedValue f U F (orbitUnion q J : Finset U) <;> simp
    have hs' : ∑ J : Finset κ with orbitUnion q J ∈ 𝒜, (-1:ℤ)^J.card = 0 := by
      convert hs using 1
      apply Finset.sum_congr
      · ext J; simp [𝒜]
      · intro J _; rfl
    rw [htotal,hs',zero_add] at hsum
    exact hsum.symm
  · have hh : ∀ J : Finset κ, restrictedValue f U F (orbitUnion q J : Finset U)=true := by
      intro J
      cases he:restrictedValue f U F (orbitUnion q J : Finset U) with
      | false => exact False.elim (hne ⟨orbitUnion q J,he⟩)
      | true => rfl
    simpa [hh] using htotal

end TopComb.Evasive.FourFifths

/-- info: 'TopComb.Evasive.FourFifths.decidesWithin_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.decidesWithin_iff

/-- info: 'TopComb.Evasive.FourFifths.GraphProperty.dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.GraphProperty.dual

/-- info: 'TopComb.Evasive.FourFifths.dualTree_depth' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.dualTree_depth

/-- info: 'TopComb.Evasive.FourFifths.dualTree_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.dualTree_run

/-- info: 'TopComb.Evasive.FourFifths.DecidesWithin.dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.DecidesWithin.dual

/-- info: 'TopComb.Evasive.FourFifths.restrictTree_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.restrictTree_depth

/-- info: 'TopComb.Evasive.FourFifths.restrictTree_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.restrictTree_run

/-- info: 'TopComb.Evasive.FourFifths.restricted_decidedWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.restricted_decidedWithin

/-- info: 'TopComb.Evasive.FourFifths.restriction_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.restriction_lower

/-- info: 'TopComb.Evasive.FourFifths.orbit_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.orbit_test
