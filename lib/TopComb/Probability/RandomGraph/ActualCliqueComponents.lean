module

public import TopComb.Probability.RandomGraph.CollapseComponentTransfer
public import TopComb.Probability.RandomGraph.CoreLocalization
public import TopComb.Probability.RandomGraph.DeferredCliqueBreadth
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex

/-!
# Clique complexes, actual dual components, and ridge peeling

The face-set model of the collapse and core localization arguments agrees
with the ordinary clique complex of a graph (with its empty face restored).
A maximal ridge-peel sequence exists for any finite face set. In the
remaining complex every ridge of every d-face has another d-face coface.
The strong components of high faces are the components of the actual
d-face adjacency graph.
-/

@[expose] public section
noncomputable section

open Set Finset Relation
open scoped Classical

namespace TopComb.RandomGraph

variable {α : Type*}

/-- The faces of a graph's flag complex, including the empty face. -/
def allCliqueFaces (G : SimpleGraph α) : Set (Finset α) :=
  {s | G.IsClique (s : Set α)}

@[simp] theorem mem_allCliqueFaces {G : SimpleGraph α} {s : Finset α} :
    s ∈ allCliqueFaces G ↔ G.IsClique (s : Set α) := Iff.rfl

theorem allCliqueFaces_downward (G : SimpleGraph α) :
    ∀ a ∈ allCliqueFaces G, ∀ b ⊆ a, b ∈ allCliqueFaces G :=
  fun _ ha _ hb => ha.subset (Finset.coe_subset.mpr hb)

/-- The raw induced faces are exactly the supported cliques. -/
theorem mem_induced_allCliqueFaces {G : SimpleGraph α} {W : Set α} {s : Finset α} :
    s ∈ inducedFaces (allCliqueFaces G) W ↔ G.IsClique (s : Set α) ∧ (s : Set α) ⊆ W :=
  Iff.rfl

/-- Remove the empty face, giving an actual Mathlib precomplex. -/
def toNonemptyComplex (K : Set (Finset α))
    (hK : ∀ a ∈ K, ∀ b ⊆ a, b ∈ K) : PreAbstractSimplicialComplex α where
  faces := {s | s ∈ K ∧ s.Nonempty}
  isRelLowerSet_faces := fun {_} hs => ⟨hs.2,fun _ hst ht => ⟨hK _ hs.1 _ hst,ht⟩⟩

@[simp] theorem mem_toNonemptyComplex {K : Set (Finset α)}
    {hK : ∀ a ∈ K, ∀ b ⊆ a, b ∈ K} {s : Finset α} :
    s ∈ toNonemptyComplex K hK ↔ s ∈ K ∧ s.Nonempty := Iff.rfl

/-- The ordinary clique complex is precisely the nonempty part of the
face-set model. -/
theorem toNonemptyComplex_allCliqueFaces (G : SimpleGraph α) :
    toNonemptyComplex (allCliqueFaces G) (allCliqueFaces_downward G) =
      G.cliqueComplex.toPreAbstractSimplicialComplex := by
  ext s
  change (s ∈ allCliqueFaces G ∧ s.Nonempty) ↔ s ∈ G.cliqueComplex
  rw [SimpleGraph.mem_cliqueComplex_iff,mem_allCliqueFaces,and_comm]

theorem FreePair.toNonemptyComplex {K : Set (Finset α)}
    {hK : ∀ a ∈ K, ∀ b ⊆ a, b ∈ K} {ρ τ : Finset α} (h : FreePair K ρ τ)
    (hρ : ρ.Nonempty) : (toNonemptyComplex K hK).IsFreePair ρ τ := by
  refine ⟨⟨h.lower_mem,hρ⟩,⟨h.upper_mem,hρ.mono h.proper.subset⟩,h.proper,?_⟩
  intro u hu hsub
  by_cases he : u = ρ
  · exact Or.inl he
  · exact Or.inr (h.unique u hu.1 (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,Ne.symm he⟩))

/-- A high-collapse sequence with positive ridge cardinality is an
ordinary simplicial collapse sequence in the library's precomplex type. -/
theorem HighCollapses.toNonemptyComplex {d : ℕ} (hd : 0 < d) {K T : Set (Finset α)}
    (h : HighCollapses d K T) (hK : ∀ a ∈ K, ∀ b ⊆ a, b ∈ K) :
    PreAbstractSimplicialComplex.CollapsesTo (toNonemptyComplex K hK)
      (toNonemptyComplex T (h.downwardClosed hK)) := by
  induction h with
  | refl K => exact .refl _
  | @cons K T ρ τ hp high tail ih =>
    let hK' := erasePair_downwardClosed hK hp
    have hρ : ρ.Nonempty := Finset.card_pos.mp (hd.trans_le high)
    have hpair := hp.toNonemptyComplex (hK := hK) hρ
    have he : TopComb.RandomGraph.toNonemptyComplex (erasePair K ρ τ) hK' =
        PreAbstractSimplicialComplex.deletion (TopComb.RandomGraph.toNonemptyComplex K hK) ρ := by
      ext s
      change (s ∈ TopComb.RandomGraph.toNonemptyComplex (erasePair K ρ τ) hK') ↔
        s ∈ PreAbstractSimplicialComplex.deletion (TopComb.RandomGraph.toNonemptyComplex K hK) ρ
      rw [PreAbstractSimplicialComplex.mem_deletion,
        PreAbstractSimplicialComplex.mem_deletion_of_isFreePair _ hpair]
      simp only [mem_toNonemptyComplex,mem_erasePair]
      tauto
    exact PreAbstractSimplicialComplex.CollapsesTo.head
      (PreAbstractSimplicialComplex.ElementaryCollapsesTo.of_isFreePair hpair he) (ih hK')

/-- There are no more elementary ridge peeling steps at this dimension. -/
def RidgePeelTerminal (d : ℕ) (K : Set (Finset α)) : Prop :=
  ∀ ρ τ, ρ.card = d → ¬ FreePair K ρ τ

/-- Every finite face set can be peeled to a terminal one. -/
theorem exists_terminal_ridgePeels [Finite α] (d : ℕ) (K : Set (Finset α)) :
    ∃ T, RidgePeels d K T ∧ RidgePeelTerminal d T := by
  classical
  let := Fintype.ofFinite α
  let measure (K : Set (Finset α)) := K.toFinset.card
  have haux (n : ℕ) : ∀ K : Set (Finset α), measure K = n →
      ∃ T, RidgePeels d K T ∧ RidgePeelTerminal d T := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro K hn
      by_cases ht : RidgePeelTerminal d K
      · exact ⟨K,.refl _,ht⟩
      unfold RidgePeelTerminal at ht
      push Not at ht
      obtain ⟨ρ,τ,hr,hpair⟩ := ht
      have hsub : (erasePair K ρ τ).toFinset ⊂ K.toFinset := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨fun s hs => Set.mem_toFinset.mpr
          ((erasePair_subset K ρ τ) (Set.mem_toFinset.mp hs)),?_⟩
        intro he
        have hρ : ρ ∈ K.toFinset := Set.mem_toFinset.mpr hpair.lower_mem
        rw [← he] at hρ
        exact (Set.mem_toFinset.mp hρ).2.1 rfl
      have hlt : measure (erasePair K ρ τ) < n := by
        rw [← hn]
        exact Finset.card_lt_card hsub
      obtain ⟨T,hT,hterm⟩ := ih _ hlt _ rfl
      exact ⟨T,.cons hpair hr hT,hterm⟩
  exact haux _ K rfl

/-- The actual d-dimensional faces of a face set. -/
abbrev DFace (d : ℕ) (K : Set (Finset α)) :=
  {s : Finset α // s ∈ K ∧ s.card = d+1}

/-- A d-vertex ridge in the ambient vertex set. -/
abbrev DRidge (d : ℕ) (α : Type*) := {s : Finset α // s.card = d}

/-- Incidence between a d-face and a ridge is ordinary inclusion of
their vertex sets. -/
def dFaceIncident {d : ℕ} {K : Set (Finset α)} (s : DFace d K) (q : DRidge d α) :
    Prop := q.val ⊆ s.val

/-- A d-face is a high face in the face-set model. -/
def DFace.toHighFace {d : ℕ} {K : Set (Finset α)} (s : DFace d K) : HighFace d K :=
  ⟨s.val,s.property.1,by rw [s.property.2]; omega⟩

/-- A d-face adjacency graph has an edge between distinct d-faces sharing
a ridge. This definition applies to nonflag residues of a clique complex. -/
def dFaceDual (d : ℕ) (K : Set (Finset α)) : SimpleGraph (DFace d K) where
  Adj s t := s ≠ t ∧ ∃ q : DRidge d α, dFaceIncident s q ∧ dFaceIncident t q
  symm := ⟨fun _ _ h => ⟨h.1.symm, by obtain ⟨q,hs,ht⟩ := h.2; exact ⟨q,ht,hs⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Two distinct d-faces share a ridge precisely when their intersection
has size d. -/
theorem dFaceDual_adj_iff_card_inter [DecidableEq α] {d : ℕ} {K : Set (Finset α)}
    {s t : DFace d K} : (dFaceDual d K).Adj s t ↔ (s.val ∩ t.val).card = d := by
  constructor
  · rintro ⟨hne,q,hqs,hqt⟩
    have hl : d ≤ (s.val ∩ t.val).card := by
      have hh := Finset.card_le_card (Finset.subset_inter hqs hqt)
      omega
    have hu := Finset.card_le_card (Finset.inter_subset_left : s.val ∩ t.val ⊆ s.val)
    have hne' : (s.val ∩ t.val).card ≠ d+1 := by
      intro h
      have hs : s.val ∩ t.val = s.val := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
        (by rw [h,s.property.2])
      have ht : s.val ∩ t.val = t.val := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        (by rw [h,t.property.2])
      exact hne (Subtype.ext (hs.symm.trans ht))
    omega
  · intro h
    refine ⟨fun he => ?_,⟨s.val ∩ t.val,h⟩,Finset.inter_subset_left,Finset.inter_subset_right⟩
    subst t
    rw [Finset.inter_self,s.property.2] at h
    omega

/-- If a ridge of a d-face has only one d-face coface, it is a free pair:
a larger face containing that ridge would furnish a second d-face. -/
theorem freePair_of_unique_dFace [DecidableEq α]
    {d : ℕ} {K : Set (Finset α)} (hK : ∀ a ∈ K, ∀ b ⊆ a, b ∈ K)
    (s : DFace d K) (q : DRidge d α) (hq : dFaceIncident s q)
    (hu : ∀ t : DFace d K, dFaceIncident t q → t = s) :
    FreePair K q.val s.val := by
  have hproper : q.val ⊂ s.val := Finset.ssubset_iff_subset_ne.mpr
    ⟨hq,fun h => by have hq' := q.property; rw [h,s.property.2] at hq'; omega⟩
  refine ⟨hK s.val s.property.1 q.val hq,s.property.1,hproper,by rw [s.property.2,q.property],?_⟩
  intro u huK hqu
  have hus : u ⊆ s.val := by
    intro x hx
    by_cases hxq : x ∈ q.val
    · exact hq hxq
    · have hsub : insert x q.val ⊆ u := Finset.insert_subset hx hqu.subset
      have hcard : (insert x q.val).card = d+1 := by
        rw [card_insert_of_notMem hxq,q.property]
      let t : DFace d K := ⟨insert x q.val,hK u huK _ hsub,hcard⟩
      have he := congrArg Subtype.val (hu t (subset_insert _ _))
      exact he ▸ (Finset.mem_insert_self x q.val)
  exact Finset.eq_of_subset_of_card_le hus (by
    have := Finset.card_lt_card hqu
    rw [s.property.2]
    omega)

/-- The terminal residue is a d-core in precisely the sense used by the
abstract localization lemma. -/
theorem RidgePeelTerminal.hasCoreCofaces [DecidableEq α] {d : ℕ}
    {K : Set (Finset α)} (hT : RidgePeelTerminal d K)
    (hK : ∀ a ∈ K, ∀ b ⊆ a, b ∈ K) :
    HasCoreCofaces (fun _ : DFace d K => True) dFaceIncident := by
  intro s _ q hq
  by_contra! h
  have hu (t : DFace d K) (ht : dFaceIncident t q) : t = s := by
    by_contra hne
    exact h t True.intro hne ht
  exact hT q.val s.val q.property (freePair_of_unique_dFace hK s q hq hu)

/-- The peeled d-core, as a predicate on original d-faces rather than
on a separate subtype, satisfies the localization incidence hypothesis. -/
theorem RidgePeelTerminal.hasCoreCofaces_ambient [DecidableEq α]
    {d : ℕ} {K T : Set (Finset α)} (hT : RidgePeelTerminal d T) (hTK : T ⊆ K)
    (hdown : ∀ a ∈ T, ∀ b ⊆ a, b ∈ T) :
    HasCoreCofaces (fun s : DFace d K => s.val ∈ T) dFaceIncident := by
  intro s hs q hq
  let s' : DFace d T := ⟨s.val,hs,s.property.2⟩
  obtain ⟨t,_,hne,ht⟩ := hT.hasCoreCofaces hdown s' True.intro q hq
  let t' : DFace d K := ⟨t.val,hTK t.property.1,t.property.2⟩
  exact ⟨t',t.property.1,fun he => hne (Subtype.ext (congrArg (fun z : DFace d K => z.val) he)),ht⟩

/-- d-faces meeting in a ridge are reachable, even when they coincide. -/
theorem dFaceDual_reachable_of_ridge {d : ℕ} {K : Set (Finset α)}
    {s t : DFace d K} (q : DRidge d α) (hs : dFaceIncident s q)
    (ht : dFaceIncident t q) : (dFaceDual d K).Reachable s t := by
  by_cases he : s = t
  · subst t
    exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable ⟨he,q,hs,ht⟩

/-- All d-faces of a single high face lie in the same dual component.
The proof exchanges one vertex at a time, decreasing the number of
target vertices not yet chosen. -/
theorem dFaceDual_reachable_inside_face [DecidableEq α] {d : ℕ} {K : Set (Finset α)}
    (hK : ∀ a ∈ K, ∀ b ⊆ a, b ∈ K) {u : Finset α} (hu : u ∈ K)
    (s t : DFace d K) (hs : s.val ⊆ u) (ht : t.val ⊆ u) :
    (dFaceDual d K).Reachable s t := by
  classical
  have haux (n : ℕ) : ∀ s : DFace d K, s.val ⊆ u → (t.val \ s.val).card = n →
      (dFaceDual d K).Reachable s t := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro s hs hn
      by_cases he : s = t
      · subst t
        exact SimpleGraph.Reachable.refl _
      have hts : ¬ t.val ⊆ s.val := by
        intro h
        exact he (Subtype.ext (Finset.eq_of_subset_of_card_le h
          (by rw [s.property.2,t.property.2])).symm)
      have hst : ¬ s.val ⊆ t.val := by
        intro h
        exact he (Subtype.ext (Finset.eq_of_subset_of_card_le h
          (by rw [s.property.2,t.property.2])))
      obtain ⟨a,ha,hat⟩ := Finset.not_subset.mp hst
      obtain ⟨b,hb,hbs⟩ := Finset.not_subset.mp hts
      let v := insert b (s.val.erase a)
      have hvu : v ⊆ u := Finset.insert_subset (ht hb) ((Finset.erase_subset _ _).trans hs)
      have hq : (s.val.erase a).card = d := by
        rw [Finset.card_erase_of_mem ha,s.property.2]
        omega
      have hvcard : v.card = d+1 := by
        rw [show v = insert b (s.val.erase a) from rfl,Finset.card_insert_of_notMem
          (fun hb' => hbs (Finset.mem_of_mem_erase hb')),hq]
      let s' : DFace d K := ⟨v,hK u hu v hvu,hvcard⟩
      have hr := dFaceDual_reachable_of_ridge (s := s) (t := s')
        ⟨s.val.erase a,hq⟩ (Finset.erase_subset _ _) (Finset.subset_insert _ _)
      have hlt : (t.val \ s'.val).card < n := by
        rw [← hn]
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
        · intro y hy
          obtain ⟨hyt,hyv⟩ := Finset.mem_sdiff.mp hy
          refine Finset.mem_sdiff.mpr ⟨hyt,?_⟩
          intro hys
          have hya : y ≠ a := fun h => hat (h ▸ hyt)
          exact hyv (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hya,hys⟩))
        · intro h
          have hb' : b ∈ t.val \ s.val := Finset.mem_sdiff.mpr ⟨hb,hbs⟩
          rw [← h] at hb'
          exact (Finset.mem_sdiff.mp hb').2 (Finset.mem_insert_self _ _)
      exact hr.trans (ih _ hlt s' hvu rfl)
  exact haux _ s hs rfl

/-- A high face contains a d-face in a downward closed complex. -/
theorem exists_dFace_inside_high {d : ℕ} {K : Set (Finset α)}
    (hK : ∀ a ∈ K, ∀ b ⊆ a, b ∈ K) (s : HighFace d K) :
    ∃ t : DFace d K, t.val ⊆ s.val := by
  obtain ⟨t,ht,hcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt s.property.2)
  exact ⟨⟨t,hK _ s.property.1 _ ht,hcard⟩,ht⟩

/-- Choose a d-face inside each high face. -/
def highFaceDFace {d : ℕ} {K : Set (Finset α)}
    (hK : ∀ a ∈ K, ∀ b ⊆ a, b ∈ K) (s : HighFace d K) : DFace d K :=
  (exists_dFace_inside_high hK s).choose

theorem highFaceDFace_subset {d : ℕ} {K : Set (Finset α)}
    (hK : ∀ a ∈ K, ∀ b ⊆ a, b ∈ K) (s : HighFace d K) :
    (highFaceDFace hK s).val ⊆ s.val :=
  (exists_dFace_inside_high hK s).choose_spec

/-- Whenever two high faces share at least a ridge, the chosen d-faces
inside them are in the same actual dual component. -/
theorem highFaceDFace_reachable_of_ridge [DecidableEq α] {d : ℕ} {K : Set (Finset α)}
    (hK : ∀ a ∈ K, ∀ b ⊆ a, b ∈ K) (s t : HighFace d K)
    (r : Finset α) (hrs : r ⊆ s.val) (hrt : r ⊆ t.val) (hr : d ≤ r.card) :
    (dFaceDual d K).Reachable (highFaceDFace hK s) (highFaceDFace hK t) := by
  obtain ⟨q,hqr,hqc⟩ := Finset.exists_subset_card_eq hr
  obtain ⟨u,hqu,hus,huc⟩ := Finset.exists_subsuperset_card_eq (hqr.trans hrs)
    (show q.card ≤ d+1 by omega) (Nat.succ_le_of_lt s.property.2)
  obtain ⟨v,hqv,hvt,hvc⟩ := Finset.exists_subsuperset_card_eq (hqr.trans hrt)
    (show q.card ≤ d+1 by omega) (Nat.succ_le_of_lt t.property.2)
  let u' : DFace d K := ⟨u,hK _ s.property.1 _ hus,huc⟩
  let v' : DFace d K := ⟨v,hK _ t.property.1 _ hvt,hvc⟩
  have hsu := dFaceDual_reachable_inside_face hK s.property.1 (highFaceDFace hK s) u'
    (highFaceDFace_subset hK s) hus
  have huv := dFaceDual_reachable_of_ridge (s := u') (t := v') ⟨q,hqc⟩ hqu hqv
  have hvt' := dFaceDual_reachable_inside_face hK t.property.1 v' (highFaceDFace hK t)
    hvt (highFaceDFace_subset hK t)
  exact hsu.trans (huv.trans hvt')

/-- The actual d-face dual components coincide with the strong-component
quotient of all high faces. Higher-dimensional simplices add no new
component relation among the d-faces. -/
theorem dFaceDual_reachable_iff_same_strongBlock [DecidableEq α]
    {d : ℕ} {K : Set (Finset α)} (hK : ∀ a ∈ K, ∀ b ⊆ a, b ∈ K)
    (s t : DFace d K) :
    (dFaceDual d K).Reachable s t ↔
      Quotient.mk (strongBlockSetoid d K) s.toHighFace =
        Quotient.mk (strongBlockSetoid d K) t.toHighFace := by
  constructor
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => rfl
    | @tail u v hsu huv ih =>
      obtain ⟨_,q,hqu,hqv⟩ := huv
      exact ih.trans (Quotient.sound (Relation.EqvGen.rel _ _ ⟨q.val,hqu,hqv,q.property.ge⟩))
  · intro h
    have h' := Quotient.exact h
    change EqvGen (fun a b : HighFace d K => ∃ r : Finset α,
      r ⊆ a.val ∧ r ⊆ b.val ∧ d ≤ r.card) s.toHighFace t.toHighFace at h'
    have haux (a b : HighFace d K) (he : EqvGen (fun a b : HighFace d K =>
        ∃ r : Finset α, r ⊆ a.val ∧ r ⊆ b.val ∧ d ≤ r.card) a b) :
        (dFaceDual d K).Reachable (highFaceDFace hK a) (highFaceDFace hK b) := by
      induction he with
      | rel u v hr =>
        obtain ⟨r,hru,hrv,hr⟩ := hr
        exact highFaceDFace_reachable_of_ridge hK u v r hru hrv hr
      | refl u => exact SimpleGraph.Reachable.refl _
      | symm u v _ ih => exact ih.symm
      | trans u v w _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have hr := haux _ _ h'
    exact (dFaceDual_reachable_inside_face hK s.property.1 s
      (highFaceDFace hK s.toHighFace) (Finset.Subset.refl _) (highFaceDFace_subset hK _)).trans
        (hr.trans (dFaceDual_reachable_inside_face hK t.property.1 (highFaceDFace hK t.toHighFace)
          t (highFaceDFace_subset hK _) (Finset.Subset.refl _)))

/-- A strong block containing an exact d-face has precisely the d-faces
reachable from that face in the dual graph. -/
theorem mem_strongBlock_iff_dFaceDual_reachable [DecidableEq α]
    {d : ℕ} {K : Set (Finset α)} (hK : ∀ a ∈ K, ∀ b ⊆ a, b ∈ K)
    (s t : DFace d K) :
    t.val ∈ strongBlock d K (Quotient.mk (strongBlockSetoid d K) s.toHighFace) ↔
      (dFaceDual d K).Reachable s t := by
  rw [dFaceDual_reachable_iff_same_strongBlock hK]
  constructor
  · rintro ⟨ht,he⟩
    exact he.symm
  · intro he
    exact ⟨t.toHighFace.property,he.symm⟩

/-- A component's vertex support is exactly the union of the d-faces
in the corresponding dual graph component. -/
theorem blockSupport_eq_dualSupport [DecidableEq α] {d : ℕ} {K : Set (Finset α)}
    (hK : ∀ a ∈ K, ∀ b ⊆ a, b ∈ K) (s : DFace d K) :
    blockSupport (strongBlock d K (Quotient.mk (strongBlockSetoid d K) s.toHighFace)) =
      {x | ∃ t : DFace d K, (dFaceDual d K).Reachable s t ∧ x ∈ t.val} := by
  let i := Quotient.mk (strongBlockSetoid d K) s.toHighFace
  change blockSupport (strongBlock d K i) = _
  rw [(strongBlock_componentBlock d K i).support_eq_dFaces hK]
  ext x
  constructor
  · rintro ⟨t,ht,hcard,hx⟩
    let t' : DFace d K := ⟨t,(strongBlock_componentBlock d K i).high t ht |>.1,hcard⟩
    exact ⟨t',(mem_strongBlock_iff_dFaceDual_reachable hK s t').mp ht,hx⟩
  · rintro ⟨t,ht,hx⟩
    exact ⟨t.val,(mem_strongBlock_iff_dFaceDual_reachable hK s t).mpr ht,t.property.2,hx⟩

/-- Induced local supports in the raw model recover actual supported
clique precomplexes. -/
theorem toNonemptyComplex_induced_allCliqueFaces (G : SimpleGraph α) (W : Set α) :
    toNonemptyComplex (inducedFaces (allCliqueFaces G) W)
      (inducedFaces_downwardClosed _ _ (allCliqueFaces_downward G)) =
      G.supportedCliqueComplex W := by
  ext s
  change ((s ∈ allCliqueFaces G ∧ (s : Set α) ⊆ W) ∧ s.Nonempty) ↔
    s.Nonempty ∧ (s : Set α) ⊆ W ∧ G.IsClique (s : Set α)
  rw [mem_allCliqueFaces]
  tauto

/-- The local collapse transfer uses the actual d-face dual supports of
the peeled complex, rather than an auxiliary partition of all high faces. -/
theorem RidgePeels.almostHighCollapsible_of_local_dual_support [Finite α] [DecidableEq α]
    {d : ℕ} {K T : Set (Finset α)} (h : RidgePeels d K T)
    (hK : ∀ a ∈ K, ∀ b ⊆ a, b ∈ K)
    (hlocal : ∀ s : DFace d T, AlmostHighCollapsible d
      (inducedFaces K {x | ∃ t : DFace d T, (dFaceDual d T).Reachable s t ∧ x ∈ t.val})) :
    AlmostHighCollapsible d K := by
  apply h.almostHighCollapsible_of_local_strong_components hK
  intro i
  obtain ⟨S,rfl⟩ := Quotient.exists_rep i
  have hT := h.toHighCollapses.downwardClosed hK
  let s := highFaceDFace hT S
  have he : Quotient.mk (strongBlockSetoid d T) s.toHighFace =
      Quotient.mk (strongBlockSetoid d T) S :=
    Quotient.sound (EqvGen.rel _ _ ⟨s.val,Finset.Subset.refl _,
      highFaceDFace_subset hT S,s.toHighFace.property.2.le⟩)
  rw [← he,blockSupport_eq_dualSupport hT s]
  exact hlocal s

/-- Local almost collapse in the original graph's induced subcomplexes
produces an ordinary simplicial collapse of the graph's clique complex,
with only crosspolytope boundary facets in dimensions at least d. -/
theorem graph_collapses_of_local_dual_support [Finite α] [DecidableEq α]
    {d : ℕ} (hd : 0 < d) (G : SimpleGraph α) {T : Set (Finset α)}
    (h : RidgePeels d (allCliqueFaces G) T)
    (hlocal : ∀ s : DFace d T, AlmostHighCollapsible d
      (inducedFaces (allCliqueFaces G)
        {x | ∃ t : DFace d T, (dFaceDual d T).Reachable s t ∧ x ∈ t.val})) :
    ∃ L : PreAbstractSimplicialComplex α,
      PreAbstractSimplicialComplex.CollapsesTo G.cliqueComplex.toPreAbstractSimplicialComplex L ∧
      CrosspolytopeTopFamily d L.faces := by
  obtain ⟨U,hU,hcross⟩ := h.almostHighCollapsible_of_local_dual_support
    (allCliqueFaces_downward G) hlocal
  let L := toNonemptyComplex U (hU.downwardClosed (allCliqueFaces_downward G))
  refine ⟨L,?_,?_⟩
  · rw [← toNonemptyComplex_allCliqueFaces]
    exact hU.toNonemptyComplex hd (allCliqueFaces_downward G)
  · refine hcross.of_agreeAbove (fun s hs => ?_)
    have hne : s.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt hs)
    change s ∈ U ↔ s ∈ U ∧ s.Nonempty
    exact ⟨fun hs => ⟨hs,hne⟩,fun hs => hs.1⟩

/-- A d-face in a subcomplex is a d-face in the ambient complex. -/
def DFace.mono {d : ℕ} {K T : Set (Finset α)} (hTK : T ⊆ K) (s : DFace d T) : DFace d K :=
  ⟨s.val,hTK s.property.1,s.property.2⟩

/-- A path in the residue's dual graph is an actual core path in the
ambient dual graph, expressed in the localization relation. -/
theorem DFace.corePath_of_reachable {d : ℕ} {K T : Set (Finset α)}
    (hTK : T ⊆ K) {s t : DFace d T} (h : (dFaceDual d T).Reachable s t) :
    ReflTransGen (CoreFacetStep (fun u : DFace d K => u.val ∈ T) dFaceIncident)
      (s.mono hTK) (t.mono hTK) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact .refl
  | @tail u v _ huv ih =>
    obtain ⟨_,q,hqu,hqv⟩ := huv
    exact .tail ih ⟨u.property.1,v.property.1,q,hqu,hqv⟩

section Breadth

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- A walk in the original dual graph witnesses the recursive breadth
predicate at exactly its length. -/
theorem cliqueReachWithin_of_dualWalk (G : SimpleGraph V) (d : ℕ)
    {s t : DFace d (allCliqueFaces G)} (w : (dFaceDual d (allCliqueFaces G)).Walk s t) :
    cliqueReachWithin G d s.val w.length t.val := by
  induction w using SimpleGraph.Walk.concatRec with
  | Hnil => rfl
  | @Hconcat u v w p h ih =>
    rw [SimpleGraph.Walk.length_concat]
    exact Or.inr ⟨v.val,ih,v.property.2,v.property.1,w.property.2,w.property.1,
      dFaceDual_adj_iff_card_inter.mp h⟩

omit [Fintype V] in
/-- The recursive breadth-first predicate is precisely existence of an
actual dual walk of length at most L. -/
theorem cliqueReachWithin_iff_dualWalk (G : SimpleGraph V) (d L : ℕ)
    (s t : DFace d (allCliqueFaces G)) :
    cliqueReachWithin G d s.val L t.val ↔
      ∃ w : (dFaceDual d (allCliqueFaces G)).Walk s t, w.length ≤ L := by
  induction L generalizing t with
  | zero =>
    constructor
    · intro h
      have he : t = s := Subtype.ext h
      subst t
      exact ⟨.nil,by simp⟩
    · rintro ⟨w,hw⟩
      exact congrArg Subtype.val (SimpleGraph.Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hw)).symm
  | succ L ih =>
    constructor
    · intro h
      rcases h with h | ⟨v,hv,hvc,hvG,_,_,hinter⟩
      · obtain ⟨p,hp⟩ := (ih t).mp h
        exact ⟨p,hp.trans (Nat.le_succ _)⟩
      · let v' : DFace d (allCliqueFaces G) := ⟨v,hvG,hvc⟩
        obtain ⟨p,hp⟩ := (ih v').mp hv
        have h := (dFaceDual_adj_iff_card_inter (s := v') (t := t)).mpr hinter
        exact ⟨p.concat h,by rw [SimpleGraph.Walk.length_concat]; omega⟩
    · rintro ⟨p,hp⟩
      by_cases hle : p.length ≤ L
      · exact Or.inl ((ih t).mpr ⟨p,hle⟩)
      · have he : p.length = L+1 := by omega
        rw [← he]
        exact cliqueReachWithin_of_dualWalk G d p

/-- Extend the ordinary dual distance by a sentinel beyond the explored
ball on components that do not contain the root. -/
def dualLevel (G : SimpleGraph V) (d L : ℕ) (root s : DFace d (allCliqueFaces G)) : ℕ :=
  if (dFaceDual d (allCliqueFaces G)).Reachable root s then
    (dFaceDual d (allCliqueFaces G)).dist root s else L+1

omit [Fintype V] [DecidableEq V] in
@[simp] theorem dualLevel_root (G : SimpleGraph V) (d L : ℕ)
    (root : DFace d (allCliqueFaces G)) : dualLevel G d L root root = 0 := by
  simp [dualLevel]

omit [Fintype V] in
/-- Inside the explored levels, the genuine dual distance agrees with
the graph-defined breadth predicate. -/
theorem dualLevel_le_iff_cliqueReachWithin (G : SimpleGraph V) (d L : ℕ)
    (root s : DFace d (allCliqueFaces G)) :
    dualLevel G d L root s ≤ L ↔ cliqueReachWithin G d root.val L s.val := by
  rw [cliqueReachWithin_iff_dualWalk]
  unfold dualLevel
  split_ifs with h
  · constructor
    · intro hd
      obtain ⟨p,hp⟩ := h.exists_walk_length_eq_dist
      exact ⟨p,hp ▸ hd⟩
    · rintro ⟨p,hp⟩
      exact (SimpleGraph.dist_le p).trans hp
  · exact ⟨fun he => by omega,fun ⟨p,_⟩ => (h ⟨p⟩).elim⟩

omit [Fintype V] [DecidableEq V] in
/-- Ambient dual levels satisfy precisely the compatibility hypothesis in
the combinatorial core localization theorem. -/
theorem dualLevel_compatible (G : SimpleGraph V) (d L : ℕ)
    (root : DFace d (allCliqueFaces G)) :
    CompatibleLevels dFaceIncident (dualLevel G d L root) := by
  intro f g q hf hg
  by_cases he : f = g
  · subst g
    omega
  have hadj : (dFaceDual d (allCliqueFaces G)).Adj f g := ⟨he,q,hf,hg⟩
  have hreach : (dFaceDual d (allCliqueFaces G)).Reachable root f ↔
      (dFaceDual d (allCliqueFaces G)).Reachable root g :=
    ⟨fun h => h.trans hadj.reachable,fun h => h.trans hadj.symm.reachable⟩
  by_cases hr : (dFaceDual d (allCliqueFaces G)).Reachable root f
  · have hr' := hreach.mp hr
    simp only [dualLevel,ite_eq_left hr,ite_eq_left hr']
    have hh := hadj.diff_dist_adj (u := root)
    omega
  · have hn : ¬ (dFaceDual d (allCliqueFaces G)).Reachable root g :=
      fun h => hr (hreach.mpr h)
    simp [dualLevel,hr,hn]

/-- Any d-face in the explored ambient levels is entirely supported
on the vertices arrived by the actual breadth process. -/
theorem dualLevel_subset_arrived (G : SimpleGraph V) (d L : ℕ)
    (root s : DFace d (allCliqueFaces G)) (hs : dualLevel G d L root s ≤ L) :
    s.val ⊆ (runCliqueBreadth G d root.val L).arrived :=
  cliqueReachWithin_subset_runCliqueBreadth G d root.val L
    ((dualLevel_le_iff_cliqueReachWithin G d L root s).mp hs)

/-- **Actual core localization.** For a terminal peeled residue in a
flag complex, the entire vertex support of the dual component of a core
d-face is among the arrived vertices of the original breadth-first graph
exploration, provided its ordinary families and exceptional marks obey
the bush and mark-capacity bounds.

The incidence and genuine graph-distance hypotheses are proved here;
the remaining hypotheses concern the exploration history. -/
theorem RidgePeels.dualSupport_subset_arrived_of_localization
    (G : SimpleGraph V) {d L R : ℕ} (hd : 0 < d) (hRL : R ≤ L)
    {T : Set (Finset V)} (h : RidgePeels d (allCliqueFaces G) T)
    (hterminal : RidgePeelTerminal d T) (root : DFace d T)
    (ordinary : DFace d (allCliqueFaces G) → Prop)
    (parent : DFace d (allCliqueFaces G) → DRidge d V)
    (created : DFace d (allCliqueFaces G) → Fin d → DRidge d V)
    (marks : Finset (DFace d (allCliqueFaces G)))
    (hchild : HasOrdinaryChildren ordinary dFaceIncident parent created)
    (hnormal : OrdinaryOffMarks ordinary
      (dualLevel G d L (root.mono h.toHighCollapses.subset)) marks L)
    (hno : ∀ q, ¬ DownwardBush ordinary parent created R q)
    (hcapacity : marks.card*(2*R+1) < L-R+1) :
    {x | ∃ t : DFace d T, (dFaceDual d T).Reachable root t ∧ x ∈ t.val} ⊆
      ((runCliqueBreadth G d root.val L).arrived : Set V) := by
  let incl := h.toHighCollapses.subset
  let a := root.mono incl
  let level := dualLevel G d L a
  have hcore := hterminal.hasCoreCofaces_ambient incl
    (h.toHighCollapses.downwardClosed (allCliqueFaces_downward G))
  rintro x ⟨t,ht,hx⟩
  let b := t.mono incl
  have hpath := DFace.corePath_of_reachable incl ht
  have hbound := core_component_localized (fun u : DFace d (allCliqueFaces G) => u.val ∈ T)
    ordinary dFaceIncident parent created level marks hd hRL hcore hchild
    (dualLevel_compatible G d L a) hnormal hno hcapacity
    (root := a) (f := b) root.property.1 (dualLevel_root G d L a) hpath
  exact dualLevel_subset_arrived G d L a b (by dsimp [level] at hbound; omega) hx

end Breadth

end TopComb.RandomGraph
