module

public import TopComb.BoundaryZigzag.Line
public import TopComb.PersistenceModules.Basic
public import Mathlib.CategoryTheory.IsConnected

/-!
# Splitting an interval off a zigzag

On a finite alternating path, a nonzero representation has a line summand supported
on a subpath. Start at the first nonzero space and transport a strict inclusion
of subspaces along the arrows. The generator and coordinate are recovered in reverse
order. This gives the splitting used to construct the barcode in Theorem 3.12
of arXiv:2111.15058.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open TopComb.PersistenceModules
open scoped Classical

universe u

namespace TopComb.BoundaryZigzag

variable {P : Type} [PartialOrder P]

/-- A path starting at `a` with vertex set `S`, with comparabilities precisely between
neighbors. The initial point can be a source or a sink. -/
inductive Path : Set P → P → Prop
  | single (a) : Path {a} a
  | cons {a b : P} {S : Set P} (tail : Path S b) (fresh : a ∉ S) (edge : a ≤ b ∨ b ≤ a)
      (only : ∀ p ∈ S, a ≤ p ∨ p ≤ a → p = b) : Path (insert a S) a

theorem Path.mem {S : Set P} {a : P} (h : Path S a) : a ∈ S := by
  cases h <;> simp

theorem Path.constant {S : Set P} {a : P} (h : Path S a) {α : Type*} (f : S → α)
    (hf : ∀ x y : S, x ≤ y → f x = f y) (p : S) : f p = f ⟨a, h.mem⟩ := by
  induction h with
  | single a =>
    apply congrArg
    exact Subtype.ext p.property
  | @cons a b S tail fresh edge only ih =>
    have e : f ⟨b, Set.mem_insert_of_mem _ tail.mem⟩ = f ⟨a, Set.mem_insert _ _⟩ :=
      edge.elim (fun h ↦ (hf _ _ h).symm) (fun h ↦ hf _ _ h)
    rcases p with ⟨p, hp⟩
    rcases hp with rfl | hp
    · rfl
    · exact (ih (fun q ↦ f ⟨q.val, Set.mem_insert_of_mem _ q.property⟩)
        (fun _ _ h ↦ hf _ _ h) ⟨p, hp⟩).trans e

/-- Each nonempty subpath is connected by comparabilities. -/
theorem Path.connected {S : Set P} {a : P} (h : Path S a) :
    CategoryTheory.IsConnected S := by
  have : Nonempty S := ⟨⟨a, h.mem⟩⟩
  apply CategoryTheory.IsConnected.of_constant_of_preserves_morphisms
  intro α f hf p q
  have hc := h.constant f (fun _ _ g ↦ hf (homOfLE g))
  exact (hc p).trans (hc q).symm

variable {k : Type u} [Field k] (M : P ⥤ ModuleCat.{u} k)

/-- A choice of a line or the zero summand at every index. -/
abbrev Choice := ∀ p, Line k (M.obj p)

variable {M}

/-- The support of a family of summands. -/
def support (D : Choice M) : Set P := {p | (D p).live}

/-- On the specified part of the path, the choices define a split submodule. -/
structure Compatible (S : Set P) (D : Choice M) : Prop where
  subset : support D ⊆ S
  along : ∀ {p q}, p ∈ S → q ∈ S → ∀ h : p ≤ q,
    Line.Along (structureMap M h) (D p) (D q)

theorem compatible_zero (S : Set P) : Compatible S (0 : Choice M) :=
  ⟨fun _ h ↦ False.elim h, fun _ _ _ ↦ ⟨False.elim, False.elim⟩⟩

theorem along_self {a : P} (x : Line k (M.obj a)) (h : a ≤ a) :
    Line.Along (structureMap M h) x x :=
  ⟨fun _ ↦ structureMap_refl M _ _, fun _ v ↦ congrArg x.coord (structureMap_refl M _ v)⟩

theorem support_update {a : P} {x : Line k (M.obj a)} (hx : x.live) (D : Choice M) :
    support (Function.update D a x) = insert a (support D) := by
  ext p
  by_cases h : p = a
  · subst p
    simpa [support] using hx
  · simp [support, h]

theorem compatible_update {S : Set P} {D : Choice M} (hd : Compatible S D)
    {a b : P} (ha : a ∉ S) (only : ∀ p ∈ S, a ≤ p ∨ p ≤ a → p = b)
    (x : Line k (M.obj a)) (hx : x.live)
    (hf : ∀ h : a ≤ b, Line.Along (structureMap M h) x (D b))
    (hg : ∀ h : b ≤ a, Line.Along (structureMap M h) (D b) x) :
    Compatible (insert a S) (Function.update D a x) := by
  constructor
  · rw [support_update hx]
    exact Set.insert_subset_insert hd.subset
  · intro p q hp hq h
    rcases hp with rfl | hp <;> rcases hq with rfl | hq
    · exact along_self _ _
    · have e := only _ hq (.inl h)
      subst b
      rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hq ha)]
      exact hf h
    · have e := only _ hp (.inr h)
      subst b
      rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hp ha)]
      exact hg h
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem hp ha),
        Function.update_of_ne (ne_of_mem_of_not_mem hq ha)]
      exact hd.along hp hq h

/-- A prescribed strict inclusion can be realized by a line summand starting at
the endpoint. Both directions of a zigzag arrow are allowed. -/
theorem Path.exists_line {S : Set P} {a : P} (path : Path S a)
    (K L : Submodule k (M.obj a)) (h : K < L) :
    ∃ D : Choice M, Compatible S D ∧ Path (support D) a ∧ Line.Fits K L (D a) := by
  induction path with
  | single a =>
    obtain ⟨x, hx⟩ := Line.exists_fits h
    let D : Choice M := Function.update 0 a x
    have hs : support D = {a} := by
      unfold D
      rw [support_update hx.1,
        show support (0 : Choice M) = ∅ from rfl]
      simp
    refine ⟨D, ⟨hs.le, ?_⟩, hs.symm ▸ Path.single a, by simpa [D] using hx⟩
    rintro p q (rfl : p = a) (rfl : q = p) hpq
    exact along_self _ _
  | @cons a b S tail fresh edge only ih =>
    let R (y : Line k (M.obj b)) := ∃ D : Choice M, Compatible S D ∧
      (support D = ∅ ∨ Path (support D) b) ∧ D b = y
    have hz : R 0 := ⟨0, compatible_zero S, .inl rfl, rfl⟩
    have hr (K L : Submodule k (M.obj b)) (h : K < L) : ∃ y, R y ∧ Line.Fits K L y := by
      obtain ⟨D, hd, hp, hx⟩ := ih K L h
      exact ⟨D b, ⟨D, hd, .inr hp, rfl⟩, hx⟩
    have ne : a ≠ b := ne_of_mem_of_not_mem tail.mem fresh |>.symm
    have step : ∃ x y, Line.Fits K L x ∧ R y ∧
        (∀ h : a ≤ b, Line.Along (structureMap M h) x y) ∧
        (∀ h : b ≤ a, Line.Along (structureMap M h) y x) := by
      rcases edge with hab | hba
      · obtain ⟨x, y, hx, hy, he⟩ := Line.forward (structureMap M hab) R hz hr h
        exact ⟨x, y, hx, hy, fun _ ↦ he, fun h' ↦ (ne (le_antisymm hab h')).elim⟩
      · obtain ⟨x, y, hx, hy, he⟩ := Line.backward (structureMap M hba) R hz hr h
        exact ⟨x, y, hx, hy, fun h' ↦ (ne (le_antisymm h' hba)).elim, fun _ ↦ he⟩
    obtain ⟨x, _, hx, ⟨D, hd, hp, rfl⟩, hf, hg⟩ := step
    refine ⟨_, compatible_update hd fresh only x hx.1 hf hg, ?_, by simpa using hx⟩
    rw [support_update hx.1]
    rcases hp with he | hp
    · simpa [he] using Path.single a
    · exact .cons hp (fun ha ↦ fresh (hd.subset ha)) edge
        (fun p h ↦ only p (hd.subset h))

/-- A zero endpoint can be ignored when looking for a summand. -/
theorem Compatible.insert_zero {D : Choice M} {S : Set P} (hd : Compatible S D)
    {a : P} (ha : a ∉ S) (hz : ¬Nontrivial (M.obj a)) : Compatible (insert a S) D := by
  have := not_nontrivial_iff_subsingleton.mp hz
  have hn : ¬(D a).live := fun h ↦ ha (hd.subset h)
  refine ⟨hd.subset.trans (Set.subset_insert _ _), ?_⟩
  intro p q hp hq h
  rcases hp with rfl | hp
  · refine ⟨fun h ↦ (hn h).elim, fun _ v ↦ ?_⟩
    rw [Subsingleton.elim v 0, map_zero, map_zero, map_zero]
  rcases hq with rfl | hq
  · exact ⟨fun _ ↦ Subsingleton.elim _ _, fun h ↦ (hn h).elim⟩
  exact hd.along hp hq h

/-- A nonzero representation on an alternating path admits a nonempty split bar. -/
theorem Path.exists_summand {S : Set P} {a : P} (path : Path S a)
    (hne : ∃ p ∈ S, Nontrivial (M.obj p)) :
    ∃ D : Choice M, Compatible S D ∧ ∃ b, Path (support D) b := by
  have start {T : Set P} {b : P} (hp : Path T b) (hb : Nontrivial (M.obj b)) :
      ∃ D : Choice M, Compatible T D ∧ ∃ c, Path (support D) c := by
    obtain ⟨D, hd, hD, _⟩ := hp.exists_line (M := M) ⊥ ⊤ bot_lt_top
    exact ⟨D, hd, b, hD⟩
  induction path with
  | single a =>
    obtain ⟨p, hp, hn⟩ := hne
    obtain rfl := Set.mem_singleton_iff.mp hp
    exact start (.single p) hn
  | @cons a b S tail fresh edge only ih =>
    by_cases hz : Nontrivial (M.obj a)
    · exact start (.cons tail fresh edge only) hz
    obtain ⟨p, hp, hn⟩ := hne
    rcases hp with rfl | hp
    · exact (hz hn).elim
    obtain ⟨D, hd, hh⟩ := ih ⟨p, hp, hn⟩
    exact ⟨D, hd.insert_zero fresh hz, hh⟩

end TopComb.BoundaryZigzag
