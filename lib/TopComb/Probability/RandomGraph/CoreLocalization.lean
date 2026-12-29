module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Union
public import Mathlib.Logic.Relation

@[expose] public section

/-!
# Deterministic core localization by ordinary downward bushes

This is the combinatorial part of the small-core argument for the first phase of
the random flag-complex phase diagram. Facets and ridges are abstract types.
An ordinary newly discovered facet has a parent ridge and d newly created ridges.
Any other ordinary facet incident to one of these created ridges is a child at
that ridge. Exceptional facets are finite marks. A core has another core coface
at every ridge of each of its facets.

If no ordinary downward bush of depth R exists in an explored dual ball, every
core facet in its inner ball is within R *levels* of some mark. A path in the
core from the root to an outer level crosses every intervening ambient level.
Each mark covers at most 2R+1 levels, giving a contradiction for a sufficiently
large explored ball. This result does not include the probabilistic exploration,
the Poisson coupling, or the density and collapse consequences.
-/

noncomputable section

open Finset Relation
open scoped Classical

namespace TopComb.RandomGraph

variable {F Q : Type*} {d : ℕ}

/-- An ordinary downward bush of depth t at a ridge. A ridge of depth zero
requires nothing; a positive-depth ridge requires an ordinary child facet,
and recursively bushes on all of its created ridges. -/
def DownwardBush (ordinary : F → Prop) (parent : F → Q)
    (created : F → Fin d → Q) : ℕ → Q → Prop
  | 0, _ => True
  | t+1, q => ∃ f, ordinary f ∧ parent f = q ∧
      ∀ i, DownwardBush ordinary parent created t (created f i)

/-- A strong-component step within a core: two core facets with a common ridge. -/
def CoreFacetStep (core : F → Prop) (incident : F → Q → Prop) (f g : F) : Prop :=
  core f ∧ core g ∧ ∃ q, incident f q ∧ incident g q

/-- Every reachable facet remains in the core. -/
theorem core_of_reachable {core : F → Prop} {incident : F → Q → Prop} {root f : F}
    (hr : core root) (hf : ReflTransGen (CoreFacetStep core incident) root f) :
    core f := by
  cases hf with
  | refl => exact hr
  | tail _ h => exact h.2.1

/-- A path from level zero to a later level, with upward increments at most one,
has a reachable vertex at every intervening integer level. -/
theorem reflTransGen_crosses_level (step : F → F → Prop) (level : F → ℕ)
    (hstep : ∀ f g, step f g → level g ≤ level f+1) {root f : F}
    (hr : level root = 0) (hf : ReflTransGen step root f) {t : ℕ} (ht : t ≤ level f) :
    ∃ g, ReflTransGen step root g ∧ level g = t := by
  induction hf with
  | refl => exact ⟨root, .refl, by omega⟩
  | @tail b c hb hbc ih =>
    by_cases htb : t ≤ level b
    · exact ih htb
    · exact ⟨c, .tail hb hbc, by have := hstep b c hbc; omega⟩

section Bush

variable (core ordinary : F → Prop) (incident : F → Q → Prop)
  (parent : F → Q) (created : F → Fin d → Q) (level : F → ℕ)
  (marks : Finset F) (L : ℕ)

/-- Every core facet has another coface at every incident ridge. -/
def HasCoreCofaces : Prop :=
  ∀ f, core f → ∀ q, incident f q →
    ∃ g, core g ∧ g ≠ f ∧ incident g q

/-- A created ridge belongs to its creating facet, and any other ordinary
coface of that ridge is its ordinary child. -/
def HasOrdinaryChildren : Prop :=
  (∀ f, ordinary f → ∀ i, incident f (created f i)) ∧
  (∀ f g, ordinary f → ordinary g → g ≠ f → ∀ i,
    incident g (created f i) → parent g = created f i)

/-- Any two facets incident to a common ridge have ambient root-distance
levels differing by at most one. -/
def CompatibleLevels : Prop :=
  ∀ f g q, incident f q → incident g q →
    level f ≤ level g+1 ∧ level g ≤ level f+1

/-- Every unmarked facet within the explored levels is ordinary. -/
def OrdinaryOffMarks : Prop :=
  ∀ f, level f ≤ L → f ∉ marks → ordinary f

/-- Distance in levels, rather than distance within the residual core, suffices:
a core facet whose entire level interval of radius t is unmarked and explored
forces a downward bush of depth t at each of its created ridges. -/
theorem clear_levels_force_bush
    (hcore : HasCoreCofaces core incident)
    (hchild : HasOrdinaryChildren ordinary incident parent created)
    (hstep : CompatibleLevels incident level)
    (hnormal : OrdinaryOffMarks ordinary level marks L)
    (t : ℕ) {f : F} (hf : core f) (hL : level f+t ≤ L)
    (hclear : ∀ m ∈ marks, level m+t < level f ∨ level f+t < level m) :
    ∀ i, DownwardBush ordinary parent created t (created f i) := by
  induction t generalizing f with
  | zero => exact fun _ => True.intro
  | succ t ih =>
    intro i
    have hfo : ordinary f := hnormal f (by omega) fun hm => by
      rcases hclear f hm with h | h <;> omega
    obtain ⟨g,hgc,hgf,hgi⟩ := hcore f hf (created f i) (hchild.1 f hfo i)
    have hlev := hstep f g (created f i) (hchild.1 f hfo i) hgi
    have hgL : level g+t ≤ L := by omega
    have hgclear (m : F) (hm : m ∈ marks) :
        level m+t < level g ∨ level g+t < level m := by
      rcases hclear m hm with h | h
      · left; omega
      · right; omega
    have hgo : ordinary g := hnormal g (by omega) fun hm => by
      rcases hgclear g hm with h | h <;> omega
    exact ⟨g,hgo,hchild.2 f g hfo hgo hgf i hgi,ih hgc hgL hgclear⟩

/-- In the absence of deep ordinary bushes, every core facet in the inner
explored ball has a mark at an ambient level within R. -/
theorem core_level_near_mark (hd : 0 < d)
    (hcore : HasCoreCofaces core incident)
    (hchild : HasOrdinaryChildren ordinary incident parent created)
    (hstep : CompatibleLevels incident level)
    (hnormal : OrdinaryOffMarks ordinary level marks L)
    {R : ℕ} (hno : ∀ q, ¬ DownwardBush ordinary parent created R q)
    {f : F} (hf : core f) (hL : level f+R ≤ L) :
    ∃ m ∈ marks, level m ≤ level f+R ∧ level f ≤ level m+R := by
  by_contra! h
  have hclear : ∀ m ∈ marks, level m+R < level f ∨ level f+R < level m := by
    intro m hm
    have hh := h m hm
    omega
  exact hno (created f ⟨0,hd⟩)
    (clear_levels_force_bush core ordinary incident parent created level marks L
      hcore hchild hstep hnormal R hf hL hclear ⟨0,hd⟩)

end Bush

section Counting

variable (level : F → ℕ) (marks : Finset F)

/-- The ambient integer levels covered by the radius-R intervals of the marks. -/
def markedLevels (R : ℕ) : Finset ℕ :=
  marks.biUnion fun m => Icc (level m-R) (level m+R)

/-- Each mark contributes at most 2R+1 ambient levels, even near level zero. -/
theorem card_markedLevels_le (R : ℕ) :
    (markedLevels level marks R).card ≤ marks.card*(2*R+1) := by
  classical
  induction marks using Finset.induction_on with
  | empty => simp [markedLevels]
  | insert m M hm ih =>
    have hI : (Icc (level m-R) (level m+R)).card ≤ 2*R+1 := by
      rw [Nat.card_Icc]
      omega
    rw [markedLevels,biUnion_insert,card_insert_of_notMem hm]
    calc
      _ ≤ (Icc (level m-R) (level m+R)).card + (markedLevels level M R).card :=
        card_union_le _ _
      _ ≤ (2*R+1)+M.card*(2*R+1) := Nat.add_le_add hI ih
      _ = _ := by rw [Nat.add_mul,one_mul,Nat.add_comm]

/-- If every integer level up to t is covered by a mark interval, t+1 is at
most the total interval capacity. No disjointness assumption is required. -/
theorem covered_levels_bound (R t : ℕ)
    (hcov : ∀ j ≤ t, ∃ m ∈ marks, level m ≤ j+R ∧ j ≤ level m+R) :
    t+1 ≤ marks.card*(2*R+1) := by
  have hs : range (t+1) ⊆ markedLevels level marks R := by
    intro j hj
    obtain ⟨m,hm,h1,h2⟩ := hcov j (Nat.le_of_lt_succ (mem_range.1 hj))
    exact mem_biUnion.2 ⟨m,hm,mem_Icc.2 ⟨by omega,h2⟩⟩
  calc
    _ = (range (t+1)).card := (card_range _).symm
    _ ≤ (markedLevels level marks R).card := card_le_card hs
    _ ≤ _ := card_markedLevels_le level marks R

end Counting

/-- Deterministic localization of the entire strong component of a core facet.
If the explored dual ball has depth L, the inner depth L−R exceeds the level
capacity of exceptional marks, and no ordinary depth-R downward bush is
present, then no core path from the root reaches level L−R. -/
theorem core_component_localized
    (core ordinary : F → Prop) (incident : F → Q → Prop)
    (parent : F → Q) (created : F → Fin d → Q) (level : F → ℕ)
    (marks : Finset F) {L R : ℕ} (hd : 0 < d) (hRL : R ≤ L)
    (hcore : HasCoreCofaces core incident)
    (hchild : HasOrdinaryChildren ordinary incident parent created)
    (hstep : CompatibleLevels incident level)
    (hnormal : OrdinaryOffMarks ordinary level marks L)
    (hno : ∀ q, ¬ DownwardBush ordinary parent created R q)
    (hcapacity : marks.card*(2*R+1) < L-R+1)
    {root f : F} (hroot : core root) (hzero : level root = 0)
    (hpath : ReflTransGen (CoreFacetStep core incident) root f) :
    level f < L-R := by
  by_contra! hf
  have hstep' (u v : F) (h : CoreFacetStep core incident u v) :
      level v ≤ level u+1 := by
    obtain ⟨q,hu,hv⟩ := h.2.2
    exact (hstep u v q hu hv).2
  have hcov (j : ℕ) (hj : j ≤ L-R) :
      ∃ m ∈ marks, level m ≤ j+R ∧ j ≤ level m+R := by
    obtain ⟨g,hg,hlev⟩ := reflTransGen_crosses_level _ _ hstep' hzero hpath (hj.trans hf)
    have hgc := core_of_reachable hroot hg
    have hgL : level g+R ≤ L := by omega
    simpa only [hlev] using core_level_near_mark core ordinary incident parent created level marks L
      hd hcore hchild hstep hnormal hno hgc hgL
  exact (not_le_of_gt hcapacity) (covered_levels_bound level marks R (L-R) hcov)

end TopComb.RandomGraph
