module

public import TopComb.ZigzagDistance.Route

/-!
# Splitting a finite zigzag

An arbitrary orientation of the edges is allowed. Transport a nested pair of
subspaces from the first nontrivial space to obtain a line on a prefix of the
remaining path. Skipping zero spaces gives a summand whose support consists of
all vertices between two of its timestamps.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.BoundaryZigzag
open scoped Classical

universe u

namespace TopComb.ZigzagDistance

variable {P : Type} [PartialOrder P] {τ : P → ℝ}
  {a b c : P} {S : Set P} {k : Type u} [Field k] {M : P ⥤ ModuleCat.{u} k}

/-- A compatible line on a prefix with the prescribed endpoint conditions. -/
theorem Route.line (r : Route τ S a) (K L : Submodule k (M.obj a)) (h : K < L) :
    ∃ D : Choice M, Compatible S D ∧ Prefix τ (support D) S ∧ Line.Fits K L (D a) := by
  induction r with
  | single a =>
    obtain ⟨x, hx⟩ := Line.exists_fits h
    let D : Choice M := Function.update 0 a x
    have hs : support D = {a} := by
      unfold D
      rw [support_update hx.1, show support (0 : Choice M) = ∅ from rfl]
      simp
    refine ⟨D, ⟨hs.le, ?_⟩, fun _ _ _ hp _ => hs.ge hp, by simpa [D] using hx⟩
    rintro p q (rfl : p = a) (rfl : q = p) hpq
    exact along_self _ _
  | @cons a b S tail first edge ht ih =>
    have fresh : a ∉ S := fun h => (first _ h).false
    let R (y : Line k (M.obj b)) := ∃ D : Choice M, Compatible S D ∧
      Prefix τ (support D) S ∧ D b = y
    have hz : R 0 := ⟨0, compatible_zero S, fun _ h => False.elim h, rfl⟩
    have hr (U V : Submodule k (M.obj b)) (hlt : U < V) : ∃ y, R y ∧ Line.Fits U V y := by
      obtain ⟨D, hd, hp, hx⟩ := ih U V hlt
      exact ⟨D b, ⟨D, hd, hp, rfl⟩, hx⟩
    have ne : a ≠ b := (ne_of_mem_of_not_mem tail.mem fresh).symm
    have step : ∃ x y, Line.Fits K L x ∧ R y ∧
        (∀ h : a ≤ b, Line.Along (structureMap M h) x y) ∧
        (∀ h : b ≤ a, Line.Along (structureMap M h) y x) := by
      rcases edge with hab | hba
      · obtain ⟨x, y, hx, hy, he⟩ := Line.forward (structureMap M hab) R hz hr h
        exact ⟨x, y, hx, hy, fun _ => he, fun h' => (ne (le_antisymm hab h')).elim⟩
      obtain ⟨x, y, hx, hy, he⟩ := Line.backward (structureMap M hba) R hz hr h
      exact ⟨x, y, hx, hy, fun h' => (ne (le_antisymm h' hba)).elim, fun _ => he⟩
    obtain ⟨x, _, hx, ⟨D, hd, hp, rfl⟩, hf, hg⟩ := step
    refine ⟨_, prepend hd tail fresh ht hp x hx.1 hf hg, ?_, by simpa using hx⟩
    rw [support_update hx.1]
    intro p h₁ q h₂ hle
    rcases h₂ with rfl | hq
    · exact Set.mem_insert _ _
    rcases h₁ with rfl | h₁
    · exact ((first q hq).not_ge hle).elim
    exact Set.mem_insert_of_mem _ (hp p h₁ q hq hle)

/-- A nonempty consecutive set of vertices in a zigzag. -/
def Consecutive (τ : P → ℝ) (U S : Set P) :=
  ∃ p ∈ U, ∃ q ∈ U, U = {t ∈ S | τ p ≤ τ t ∧ τ t ≤ τ q}

omit [PartialOrder P] in
theorem Prefix.consecutive [Finite P] {U : Set P} (hp : Prefix τ U S)
    (hs : U ⊆ S) (hne : U.Nonempty) : Consecutive τ U S := by
  have hf := U.toFinite
  obtain ⟨p, hpU, hp'⟩ := hf.exists_minimalFor τ U hne
  obtain ⟨q, hqU, hq'⟩ := hf.exists_maximalFor τ U hne
  refine ⟨p, hpU, q, hqU, Set.ext fun t => ?_⟩
  constructor
  · intro ht
    exact ⟨hs ht, le_of_not_gt fun h => h.not_ge (hp' ht h.le),
      le_of_not_gt fun h => h.not_ge (hq' ht h.le)⟩
  exact fun h => hp q hqU _ h.1 h.2.2

theorem Route.summand [Finite P] (r : Route τ S a)
    (hne : ∃ p ∈ S, Nontrivial (M.obj p)) :
    ∃ D : Choice M, Compatible S D ∧ Consecutive τ (support D) S := by
  have start {T : Set P} {b : P} (hp : Route τ T b) (hb : Nontrivial (M.obj b)) :
      ∃ D : Choice M, Compatible T D ∧ Consecutive τ (support D) T := by
    obtain ⟨D, hd, hD, hx⟩ := hp.line (M := M) ⊥ ⊤ bot_lt_top
    exact ⟨D, hd, hD.consecutive hd.subset ⟨b, hx.1⟩⟩
  induction r with
  | single a =>
    obtain ⟨p, hp, hn⟩ := hne
    obtain rfl := Set.mem_singleton_iff.mp hp
    exact start (.single p) hn
  | @cons a b S tail first edge ht ih =>
    by_cases hz : Nontrivial (M.obj a)
    · exact start (.cons tail first edge ht) hz
    obtain ⟨p, hp, hn⟩ := hne
    rcases hp with rfl | hp
    · exact (hz hn).elim
    obtain ⟨D, hd, x, hx, y, hy, hh⟩ := ih ⟨p, hp, hn⟩
    refine ⟨D, hd.insert_zero (fun ha => (first _ ha).false) hz, x, hx, y, hy, ?_⟩
    refine hh.trans (Set.ext fun q => ⟨fun h => ⟨.inr h.1, h.2⟩, ?_⟩)
    rintro ⟨rfl | hq, hl, hr⟩
    · exact ((first _ (hd.subset hx)).not_ge hl).elim
    exact ⟨hq, hl, hr⟩

end TopComb.ZigzagDistance
