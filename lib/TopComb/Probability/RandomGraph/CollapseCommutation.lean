module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Image

/-! # Safe commutation of a free ridge with a high-collapse sequence

Faces are finite sets of vertices, and an elementary pair consists of a face
and its unique proper coface, one dimension higher. A high collapse deletes
such a pair with lower face cardinality at least d. If a free ridge of
cardinality d has a coface that is eventually removed by a high-collapse
sequence, that ridge can be collapsed first. The modified sequence has the
same final faces of cardinality > d; the only difference can occur on isolated
ridges. Consequently, terminal conditions depending only on those large
faces are preserved, and crosspolytope top-face families give a concrete
terminal condition with no free ridges.
-/

@[expose] public section
noncomputable section

open Set

namespace TopComb.RandomGraph

variable {α : Type*}

/-- A codimension-one free pair of faces. -/
structure FreePair (K : Set (Finset α)) (ρ τ : Finset α) : Prop where
  lower_mem : ρ ∈ K
  upper_mem : τ ∈ K
  proper : ρ ⊂ τ
  card_succ : τ.card = ρ.card + 1
  unique : ∀ υ ∈ K, ρ ⊂ υ → υ = τ

/-- Delete the two faces of an elementary collapse. -/
def erasePair (K : Set (Finset α)) (ρ τ : Finset α) : Set (Finset α) :=
  {s | s ∈ K ∧ s ≠ ρ ∧ s ≠ τ}

@[simp] theorem mem_erasePair {K : Set (Finset α)} {ρ τ s : Finset α} :
    s ∈ erasePair K ρ τ ↔ s ∈ K ∧ s ≠ ρ ∧ s ≠ τ := Iff.rfl

theorem erasePair_subset (K : Set (Finset α)) (ρ τ : Finset α) :
    erasePair K ρ τ ⊆ K := fun _ h => h.1

theorem erasePair_comm (K : Set (Finset α)) (a b c e : Finset α) :
    erasePair (erasePair K a b) c e = erasePair (erasePair K c e) a b := by
  ext s
  simp only [mem_erasePair]
  tauto

/-- A collapse preserves downward closure of a simplicial complex. -/
theorem erasePair_downwardClosed {K : Set (Finset α)} {ρ τ : Finset α}
    (hK : ∀ a ∈ K, ∀ b ⊆ a, b ∈ K) (hp : FreePair K ρ τ) :
    ∀ a ∈ erasePair K ρ τ, ∀ b ⊆ a, b ∈ erasePair K ρ τ := by
  intro a ha b hb
  refine ⟨hK a ha.1 b hb,?_⟩
  constructor
  · intro he
    subst b
    have hs : ρ ⊂ a := Finset.ssubset_iff_subset_ne.2 ⟨hb,Ne.symm ha.2.1⟩
    exact ha.2.2 (hp.unique a ha.1 hs)
  · intro he
    subst b
    have hs : ρ ⊂ a := hp.proper.trans_le hb
    exact ha.2.2 (hp.unique a ha.1 hs)

/-- An elementary pair survives restriction to a smaller family whenever
both of its faces survive. -/
theorem FreePair.mono {K L : Set (Finset α)} {ρ τ : Finset α}
    (hp : FreePair K ρ τ) (hLK : L ⊆ K) (hρ : ρ ∈ L) (hτ : τ ∈ L) :
    FreePair L ρ τ :=
  ⟨hρ,hτ,hp.proper,hp.card_succ,fun υ hυ h => hp.unique υ (hLK hυ) h⟩

/-- One high elementary collapse. -/
def HighCollapse (d : ℕ) (K L : Set (Finset α)) : Prop :=
  ∃ ρ τ, FreePair K ρ τ ∧ d ≤ ρ.card ∧ L = erasePair K ρ τ

/-- A finite sequence of elementary collapses with lower face cardinality at least d. -/
inductive HighCollapses (d : ℕ) : Set (Finset α) → Set (Finset α) → Prop
  | refl (K) : HighCollapses d K K
  | cons {K L ρ τ} (hp : FreePair K ρ τ) (high : d ≤ ρ.card)
      (tail : HighCollapses d (erasePair K ρ τ) L) : HighCollapses d K L

theorem HighCollapses.subset {d : ℕ} {K L : Set (Finset α)}
    (h : HighCollapses d K L) : L ⊆ K := by
  induction h with
  | refl K => exact Subset.rfl
  | cons hp high tail ih => exact ih.trans (erasePair_subset _ _ _)

/-- A high collapse sequence preserves downward closure. -/
theorem HighCollapses.downwardClosed {d : ℕ} {K L : Set (Finset α)}
    (h : HighCollapses d K L) (hK : ∀ a ∈ K, ∀ b ⊆ a, b ∈ K) :
    ∀ a ∈ L, ∀ b ⊆ a, b ∈ L := by
  induction h with
  | refl K => exact hK
  | cons hp _ _ ih => exact ih (erasePair_downwardClosed hK hp)

/-- Faces strictly below the allowed lower-face cardinality never change. -/
theorem HighCollapses.mem_iff_of_card_lt {d : ℕ} {K L : Set (Finset α)}
    (h : HighCollapses d K L) {s : Finset α} (hs : s.card < d) :
    s ∈ K ↔ s ∈ L := by
  induction h with
  | refl K => exact Iff.rfl
  | @cons K L ρ τ hp high tail ih =>
    have hρ : s ≠ ρ := fun he => by rw [he] at hs; omega
    have hτ : s ≠ τ := fun he => by rw [he,hp.card_succ] at hs; omega
    exact (show s ∈ K ↔ s ∈ erasePair K ρ τ by simp [hρ,hτ]).trans ih

/-- Equality of all faces of dimension at least d. -/
def AgreeAbove (d : ℕ) (K L : Set (Finset α)) : Prop :=
  ∀ s : Finset α, d < s.card → (s ∈ K ↔ s ∈ L)

/-- The relation needed to transport a sequence: the high faces agree, and active
lower faces of the original complex are still available in the modified one.
An isolated ridge does not need to agree. -/
def ActiveAgree (d : ℕ) (K L : Set (Finset α)) : Prop :=
  AgreeAbove d K L ∧
    ∀ σ τ : Finset α, d ≤ σ.card → σ ∈ K → τ ∈ K → σ ⊂ τ → σ ∈ L

theorem activeAgree_freePair {d : ℕ} {K L : Set (Finset α)} {ρ τ : Finset α}
    (h : ActiveAgree d K L) (hp : FreePair K ρ τ) (hd : d ≤ ρ.card) :
    FreePair L ρ τ := by
  have ht : d < τ.card := by rw [hp.card_succ]; omega
  refine ⟨h.2 ρ τ hd hp.lower_mem hp.upper_mem hp.proper,
    (h.1 τ ht).1 hp.upper_mem,hp.proper,hp.card_succ,?_⟩
  intro υ hυ hproper
  have hc := Finset.card_lt_card hproper
  exact hp.unique υ ((h.1 υ (by omega)).2 hυ) hproper

theorem ActiveAgree.erase {d : ℕ} {K L : Set (Finset α)} (h : ActiveAgree d K L)
    (ρ τ : Finset α) : ActiveAgree d (erasePair K ρ τ) (erasePair L ρ τ) := by
  constructor
  · intro s hs
    simp only [mem_erasePair,h.1 s hs]
  · intro σ υ hσ hσK hυK hproper
    exact ⟨h.2 σ υ hσ hσK.1 hυK.1 hproper,hσK.2⟩

/-- Any high collapse sequence can be transported across active agreement. -/
theorem HighCollapses.transport {d : ℕ} {K T : Set (Finset α)}
    (h : HighCollapses d K T) {L : Set (Finset α)} (ha : ActiveAgree d K L) :
    ∃ U, HighCollapses d L U ∧ ActiveAgree d T U := by
  induction h generalizing L with
  | refl K => exact ⟨L,.refl _,ha⟩
  | cons hp high tail ih =>
    obtain ⟨U,hU,hagree⟩ := ih (ha.erase _ _)
    exact ⟨U,.cons (activeAgree_freePair ha hp high) high hU,hagree⟩

/-- Symmetric active agreement is preserved by transporting a high sequence. -/
theorem HighCollapses.transport_both {d : ℕ} {K T : Set (Finset α)}
    (h : HighCollapses d K T) {L : Set (Finset α)}
    (ha : ActiveAgree d K L) (hb : ActiveAgree d L K) :
    ∃ U, HighCollapses d L U ∧ ActiveAgree d T U ∧ ActiveAgree d U T := by
  induction h generalizing L with
  | refl K => exact ⟨L,.refl _,ha,hb⟩
  | cons hp high tail ih =>
    obtain ⟨U,hU,hagree,hagree'⟩ := ih (ha.erase _ _) (hb.erase _ _)
    exact ⟨U,.cons (activeAgree_freePair ha hp high) high hU,hagree,hagree'⟩

/-- If a free ridge has the same coface as a normalized high pair, deleting
either pair gives active agreement: the two lower faces have cardinality d,
and any surviving form of the other ridge is now isolated. -/
theorem activeAgree_same_upper {d : ℕ} {K : Set (Finset α)} {ρ σ τ : Finset α}
    (hρ : FreePair K ρ τ) (hσ : FreePair K σ τ) (hd : ρ.card = d) :
    ActiveAgree d (erasePair K σ τ) (erasePair K ρ τ) := by
  have hs : σ.card = d := by
    have h₁ := hρ.card_succ
    have h₂ := hσ.card_succ
    omega
  constructor
  · intro s hc
    have hneρ : s ≠ ρ := fun h => by rw [h,hd] at hc; omega
    have hneσ : s ≠ σ := fun h => by rw [h,hs] at hc; omega
    simp [hneρ,hneσ]
  · intro a b ha haK hbK hab
    refine ⟨haK.1, ?_, haK.2.2⟩
    intro he
    subst a
    exact hbK.2.2 (hρ.unique b hbK.1 hab)

/-- If a high collapse removes a coface different from the ridge's unique
coface, its deleted pair is disjoint from the free ridge pair. -/
theorem free_ridge_disjoint_step {d : ℕ} {K : Set (Finset α)} {ρ τ σ υ : Finset α}
    (hr : FreePair K ρ τ) (hc : FreePair K σ υ) (hd : ρ.card = d)
    (hs : d ≤ σ.card) (hne : υ ≠ τ) :
    σ ≠ ρ ∧ σ ≠ τ ∧ υ ≠ ρ := by
  refine ⟨?_,?_,?_⟩
  · intro h
    subst σ
    exact hne (hr.unique υ hc.upper_mem hc.proper)
  · intro h
    subst σ
    exact hne (hr.unique υ hc.upper_mem (hr.proper.trans hc.proper))
  · intro h
    subst υ
    have hh := hc.card_succ
    omega

/-- Symmetric active agreement after commuting a free ridge. -/
theorem commute_free_ridge_active {d : ℕ} {K T : Set (Finset α)}
    (h : HighCollapses d K T) {ρ τ : Finset α} (hp : FreePair K ρ τ)
    (hd : ρ.card = d) (hτ : τ ∉ T) :
    ∃ U, HighCollapses d (erasePair K ρ τ) U ∧
      ActiveAgree d T U ∧ ActiveAgree d U T := by
  induction h generalizing ρ τ with
  | refl K => exact (hτ hp.upper_mem).elim
  | @cons K T σ υ hc hs tail ih =>
    by_cases he : υ = τ
    · subst υ
      have hσ : σ.card = d := by
        have h₁ := hp.card_succ
        have h₂ := hc.card_succ
        omega
      obtain ⟨U,hU,hagree,hagree'⟩ := tail.transport_both
        (activeAgree_same_upper hp hc hd) (activeAgree_same_upper hc hp hσ)
      exact ⟨U,hU,hagree,hagree'⟩
    · obtain ⟨hσρ,hστ,hυρ⟩ := free_ridge_disjoint_step hp hc hd hs he
      have hp' := hp.mono (erasePair_subset K σ υ)
        (show ρ ∈ erasePair K σ υ from ⟨hp.lower_mem,Ne.symm hσρ,Ne.symm hυρ⟩)
        (show τ ∈ erasePair K σ υ from ⟨hp.upper_mem,Ne.symm hστ,Ne.symm he⟩)
      have hc' := hc.mono (erasePair_subset K ρ τ)
        (show σ ∈ erasePair K ρ τ from ⟨hc.lower_mem,hσρ,hστ⟩)
        (show υ ∈ erasePair K ρ τ from ⟨hc.upper_mem,hυρ,he⟩)
      obtain ⟨U,hU,hagree,hagree'⟩ := ih hp' hd hτ
      refine ⟨U,.cons hc' hs ?_,hagree,hagree'⟩
      rw [erasePair_comm K ρ τ σ υ]
      exact hU

/-- **Safe commutation.** A free ridge with cardinality d whose unique coface
is removed by a normalized high-collapse sequence can be collapsed first.
The remaining sequence has exactly the same high faces at its endpoint. -/
theorem commute_free_ridge {d : ℕ} {K T : Set (Finset α)}
    (h : HighCollapses d K T) {ρ τ : Finset α} (hp : FreePair K ρ τ)
    (hd : ρ.card = d) (hτ : τ ∉ T) :
    ∃ U, HighCollapses d (erasePair K ρ τ) U ∧ AgreeAbove d T U := by
  obtain ⟨U,hU,hagree,_⟩ := commute_free_ridge_active h hp hd hτ
  exact ⟨U,hU,hagree.1⟩

/-- The two endpoints differ, if at all, only by isolated ridges: every face
of cardinality not equal to d is present in both or absent from both; a ridge
in just one family has no proper coface there. -/
theorem commute_free_ridge_exact {d : ℕ} {K T : Set (Finset α)}
    (h : HighCollapses d K T) {ρ τ : Finset α} (hp : FreePair K ρ τ)
    (hd : ρ.card = d) (hτ : τ ∉ T) :
    ∃ U, HighCollapses d (erasePair K ρ τ) U ∧
      (∀ s : Finset α, s.card ≠ d → (s ∈ T ↔ s ∈ U)) ∧
      (∀ s ∈ T, s ∉ U → s.card = d ∧ ∀ t ∈ T, ¬s ⊂ t) ∧
      (∀ s ∈ U, s ∉ T → s.card = d ∧ ∀ t ∈ U, ¬s ⊂ t) := by
  obtain ⟨U,hU,ha,hb⟩ := commute_free_ridge_active h hp hd hτ
  have hsame (s : Finset α) (hs : s.card ≠ d) : s ∈ T ↔ s ∈ U := by
    rcases lt_or_gt_of_ne hs with hs' | hs'
    · have hρ : s ≠ ρ := fun he => by rw [he,hd] at hs'; omega
      have hτ' : s ≠ τ := fun he => by rw [he,hp.card_succ,hd] at hs'; omega
      exact (h.mem_iff_of_card_lt hs').symm.trans
        ((show s ∈ K ↔ s ∈ erasePair K ρ τ by simp [hρ,hτ']).trans
          (hU.mem_iff_of_card_lt hs'))
    · exact ha.1 s hs'
  refine ⟨U,hU,hsame,?_,?_⟩
  · intro s hs ht
    have hc : s.card = d := by
      by_contra hn
      exact ht ((hsame s hn).1 hs)
    exact ⟨hc,fun t ht' hst => ht (ha.2 s t hc.ge hs ht' hst)⟩
  · intro s hs ht
    have hc : s.card = d := by
      by_contra hn
      exact ht ((hsame s hn).2 hs)
    exact ⟨hc,fun t ht' hst => ht (hb.2 s t hc.ge hs ht' hst)⟩

/-- If the unique coface of a free ridge survives a sequence of high collapses,
so does the free pair itself. -/
theorem free_ridge_survives {d : ℕ} {K T : Set (Finset α)}
    (h : HighCollapses d K T) {ρ τ : Finset α} (hp : FreePair K ρ τ)
    (hd : ρ.card = d) (hτ : τ ∈ T) : FreePair T ρ τ := by
  induction h generalizing ρ τ with
  | refl K => exact hp
  | @cons K T σ υ hc hs tail ih =>
    have hτ' := tail.subset hτ
    obtain ⟨hσρ,hστ,hυρ⟩ := free_ridge_disjoint_step hp hc hd hs (Ne.symm hτ'.2.2)
    exact ih (hp.mono (erasePair_subset K σ υ)
      ⟨hp.lower_mem,Ne.symm hσρ,Ne.symm hυρ⟩ hτ') hd hτ

/-- A terminal family with no free face of cardinality d. -/
def NoFreeRidge (d : ℕ) (K : Set (Finset α)) : Prop :=
  ∀ ρ τ : Finset α, ρ.card = d → ¬FreePair K ρ τ

/-- A collapse sequence ending without free ridges can be commuted past the
collapse of any initially free ridge, retaining all top-dimensional faces. -/
theorem commute_free_ridge_of_noFreeRidge {d : ℕ} {K T : Set (Finset α)}
    (h : HighCollapses d K T) (hT : NoFreeRidge d T) {ρ τ : Finset α}
    (hp : FreePair K ρ τ) (hd : ρ.card = d) :
    ∃ U, HighCollapses d (erasePair K ρ τ) U ∧ AgreeAbove d T U :=
  commute_free_ridge h hp hd (fun ht => hT ρ τ hd (free_ridge_survives h hp hd ht))

variable [DecidableEq α]

/-- A facet of a crosspolytope boundary, specified by choosing one vertex
from each of its d+1 distinguished opposite pairs. -/
def crosspolytopeFacet {d : ℕ} (e : Fin (d+1) × Bool ↪ α) (c : Fin (d+1) → Bool) :
    Finset α :=
  Finset.univ.image (fun i => e (i,c i))

theorem crosspolytopeFacet_card {d : ℕ} (e : Fin (d+1) × Bool ↪ α)
    (c : Fin (d+1) → Bool) : (crosspolytopeFacet e c).card = d+1 := by
  unfold crosspolytopeFacet
  rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst (e.injective h))]
  simp

/-- Every high face is a facet of a crosspolytope boundary included in the
family. In particular, there are no faces of dimension larger than d.
This permits overlapping crosspolytope boundaries; any additional restrictions
on their incidence that depend only on the top faces are also preserved by
the commutation theorem. -/
def CrosspolytopeTopFamily (d : ℕ) (K : Set (Finset α)) : Prop :=
  ∀ τ ∈ K, d < τ.card →
    ∃ (e : Fin (d+1) × Bool ↪ α) (c : Fin (d+1) → Bool),
      τ = crosspolytopeFacet e c ∧ ∀ b, crosspolytopeFacet e b ∈ K

/-- A crosspolytope top-face family has no free ridges, since every ridge in
a facet is shared by a second facet obtained by flipping the omitted pair. -/
theorem CrosspolytopeTopFamily.noFreeRidge {d : ℕ} {K : Set (Finset α)}
    (hK : CrosspolytopeTopFamily d K) : NoFreeRidge d K := by
  intro ρ τ hd hp
  obtain ⟨e,c,rfl,hc⟩ := hK τ hp.upper_mem (by rw [hp.card_succ,hd]; omega)
  obtain ⟨x,hxT,hxρ⟩ := Finset.exists_of_ssubset hp.proper
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 hxT
  let b := Function.update c i (!c i)
  let τ' := crosspolytopeFacet e b
  have hmem : e (i,!c i) ∈ τ' := by
    apply Finset.mem_image.2
    exact ⟨i,Finset.mem_univ _,by simp [b]⟩
  have hnot : e (i,!c i) ∉ crosspolytopeFacet e c := by
    intro h
    obtain ⟨j,_,hj⟩ := Finset.mem_image.1 h
    have he := e.injective hj
    have hij : j = i := congrArg Prod.fst he
    subst j
    have hz : c i = !c i := congrArg Prod.snd he
    cases hci : c i <;> rw [hci] at hz <;> cases hz
  have hneq : τ' ≠ crosspolytopeFacet e c := fun h => hnot (h ▸ hmem)
  have hsub : ρ ⊆ τ' := by
    intro y hy
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.1 (hp.proper.subset hy)
    have hji : j ≠ i := fun h => hxρ (h ▸ hy)
    apply Finset.mem_image.2
    exact ⟨j,Finset.mem_univ _,by simp [b,Function.update_of_ne hji]⟩
  have hproper : ρ ⊂ τ' := Finset.ssubset_iff_subset_ne.2 ⟨hsub,fun h => by
    have hz := congrArg Finset.card h
    change ρ.card = (crosspolytopeFacet e b).card at hz
    rw [crosspolytopeFacet_card,hd] at hz
    omega⟩
  exact hneq (hp.unique τ' (hc b) hproper)

/-- The crosspolytope top-family property depends only on the high faces. -/
theorem CrosspolytopeTopFamily.of_agreeAbove {d : ℕ} {K L : Set (Finset α)}
    (hK : CrosspolytopeTopFamily d K) (h : AgreeAbove d K L) :
    CrosspolytopeTopFamily d L := by
  intro τ hτ hd
  obtain ⟨e,c,hc,he⟩ := hK τ ((h τ hd).2 hτ) hd
  exact ⟨e,c,hc,fun b => (h _ (by rw [crosspolytopeFacet_card]; omega)).1 (he b)⟩

/-- A high-collapse sequence terminating with a crosspolytope top-face family. -/
def AlmostHighCollapsible (d : ℕ) (K : Set (Finset α)) : Prop :=
  ∃ T, HighCollapses d K T ∧ CrosspolytopeTopFamily d T

/-- Every initial free ridge of an almost-high-collapsible complex may be
collapsed without losing almost-high-collapsibility. -/
theorem AlmostHighCollapsible.erase_free_ridge {d : ℕ} {K : Set (Finset α)}
    (h : AlmostHighCollapsible d K) {ρ τ : Finset α} (hp : FreePair K ρ τ)
    (hd : ρ.card = d) : AlmostHighCollapsible d (erasePair K ρ τ) := by
  obtain ⟨T,hT,hcross⟩ := h
  obtain ⟨U,hU,hagree⟩ := commute_free_ridge_of_noFreeRidge hT hcross.noFreeRidge hp hd
  exact ⟨U,hU,hcross.of_agreeAbove hagree⟩


/-- The stronger terminal condition with actual vertex-disjoint crosspolytope
boundaries. All high faces, and only those, are transversals of one of the
specified opposite-pair embeddings. -/
def VertexDisjointCrosspolytopeTopFamily (d : ℕ) (K : Set (Finset α)) : Prop :=
  ∃ B : Set (Fin (d+1) × Bool ↪ α),
    B.Pairwise (fun e e' => Disjoint (Set.range e) (Set.range e')) ∧
      ∀ s : Finset α, d < s.card →
        (s ∈ K ↔ ∃ e ∈ B, ∃ c, s = crosspolytopeFacet e c)

theorem VertexDisjointCrosspolytopeTopFamily.toCrosspolytopeTopFamily
    {d : ℕ} {K : Set (Finset α)} (hK : VertexDisjointCrosspolytopeTopFamily d K) :
    CrosspolytopeTopFamily d K := by
  obtain ⟨B,_,hB⟩ := hK
  intro s hs hc
  obtain ⟨e,he,c,hc'⟩ := (hB s hc).1 hs
  exact ⟨e,c,hc',fun b => (hB _ (by rw [crosspolytopeFacet_card]; omega)).2 ⟨e,he,b,rfl⟩⟩

theorem VertexDisjointCrosspolytopeTopFamily.of_agreeAbove
    {d : ℕ} {K L : Set (Finset α)} (hK : VertexDisjointCrosspolytopeTopFamily d K)
    (h : AgreeAbove d K L) : VertexDisjointCrosspolytopeTopFamily d L := by
  obtain ⟨B,hB,hfaces⟩ := hK
  exact ⟨B,hB,fun s hs => (h s hs).symm.trans (hfaces s hs)⟩

/-- Almost high collapsibility with a vertex-disjoint crosspolytope top family
as the terminal complex. -/
def AlmostVertexDisjointHighCollapsible (d : ℕ) (K : Set (Finset α)) : Prop :=
  ∃ T, HighCollapses d K T ∧ VertexDisjointCrosspolytopeTopFamily d T

/-- Safe commutation preserves the stronger vertex-disjoint terminal condition
without changing the family of crosspolytope boundaries. -/
theorem AlmostVertexDisjointHighCollapsible.erase_free_ridge {d : ℕ} {K : Set (Finset α)}
    (h : AlmostVertexDisjointHighCollapsible d K) {ρ τ : Finset α}
    (hp : FreePair K ρ τ) (hd : ρ.card = d) :
    AlmostVertexDisjointHighCollapsible d (erasePair K ρ τ) := by
  obtain ⟨T,hT,hcross⟩ := h
  obtain ⟨U,hU,hagree⟩ := commute_free_ridge_of_noFreeRidge hT
    hcross.toCrosspolytopeTopFamily.noFreeRidge hp hd
  exact ⟨U,hU,hcross.of_agreeAbove hagree⟩

end TopComb.RandomGraph
