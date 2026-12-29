module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Finite-chain enlargement for homological-shatter fractional Helly

In a finite diagram of subcomplexes, a finite-dimensional subchain approximation
can be enlarged so that each class that is already a boundary in the prescribed
ambient intersection becomes a boundary at the next finite stage. All additions
are propagated to the smaller index sets. This is the boundary-lifting part of
the finite singular-chain rank transfer.
-/

@[expose] public section

namespace TopComb.AlgebraicHelly

open Submodule

variable {K : Type*} [Field K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- A finite-dimensional submodule of the image has a finite-dimensional
lift inside the given domain submodule. -/
theorem exists_finite_submodule_lift (f : V →ₗ[K] W) (A : Submodule K V)
    (B : Submodule K W) [Module.Finite K B] (hB : B ≤ Submodule.map f A) :
    ∃ L : Submodule K V, L ≤ A ∧ L.FG ∧ Submodule.map f L = B := by
  classical
  obtain ⟨s, hs, hspan⟩ := Submodule.fg_def.mp (Submodule.FG.of_finite (N := B))
  have h : ∀ x : s, ∃ y ∈ A, f y = x.val := by
    intro x
    have hx : x.val ∈ B := by
      rw [← hspan]
      exact Submodule.subset_span x.property
    exact Submodule.mem_map.mp (hB hx)
  choose g hgA hgf using h
  let _ : Fintype s := hs.fintype
  let L := Submodule.span K (Set.range g)
  refine ⟨L, Submodule.span_le.mpr ?_, Submodule.fg_span (Set.finite_range g), ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact hgA x
  · rw [Submodule.map_span]
    have heq : f '' Set.range g = s := by
      ext x
      constructor
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
        rw [hgf]
        exact a.property
      · intro hx
        exact ⟨g ⟨x,hx⟩, ⟨⟨x,hx⟩,rfl⟩, hgf ⟨x,hx⟩⟩
    rw [heq, hspan]

variable {ι : Type*} [Preorder ι] [Finite ι]
variable {C : ℕ → Type*} [∀ q, AddCommGroup (C q)] [∀ q, Module K (C q)]

/-- Compatible subchain spaces indexed contravariantly by a finite poset. -/
structure SubchainDiagram (bd : ∀ q, C (q+1) →ₗ[K] C q) where
  /-- The subspace of chains of degree `q` at the index `i`. -/
  V : ι → ∀ q, Submodule K (C q)
  antitone : ∀ {i j}, i ≤ j → ∀ q, V j q ≤ V i q
  boundary : ∀ i q, Submodule.map (bd q) (V i (q+1)) ≤ V i q

namespace SubchainDiagram

variable (bd : ∀ q, C (q+1) →ₗ[K] C q)
variable (A D : SubchainDiagram (ι := ι) bd)

/-- One finite enlargement simultaneously kills all ambient boundaries in the
old approximation, in every degree below the specified cutoff. -/
theorem exists_boundary_enlargement
    (hDA : ∀ i q, D.V i q ≤ A.V i q)
    (hD : ∀ i q, (D.V i q).FG) (d : ℕ) :
    ∃ E : SubchainDiagram (ι := ι) bd,
      (∀ i q, D.V i q ≤ E.V i q) ∧
      (∀ i q, E.V i q ≤ A.V i q) ∧
      (∀ i q, (E.V i q).FG) ∧
      (∀ i q, d < q → E.V i q = D.V i q) ∧
      (∀ i q, q < d → D.V i q ⊓ Submodule.map (bd q) (A.V i (q+1)) ≤
        Submodule.map (bd q) (E.V i (q+1))) := by
  classical
  have hLift : ∀ i q, ∃ L : Submodule K (C (q+1)),
      L ≤ A.V i (q+1) ∧ L.FG ∧
      Submodule.map (bd q) L = D.V i q ⊓ Submodule.map (bd q) (A.V i (q+1)) := by
    intro i q
    let _ : Module.Finite K (D.V i q) := Module.Finite.iff_fg.mpr (hD i q)
    let _ : Module.Finite K ↥(D.V i q ⊓ Submodule.map (bd q) (A.V i (q+1))) :=
      Module.Finite.of_injective (Submodule.inclusion inf_le_left)
        (Submodule.inclusion_injective inf_le_left)
    exact exists_finite_submodule_lift (bd q) _ _ inf_le_right
  choose L hLA hLF hLm using hLift
  let P : ι → ∀ q, Submodule K (C (q+1)) := fun i q =>
    ⨆ j : ι, if i ≤ j then L j q else ⊥
  have hPA : ∀ i q, P i q ≤ A.V i (q+1) := by
    intro i q
    refine iSup_le fun j => ?_
    by_cases hij : i ≤ j
    · simpa only [ite_eq_left hij] using (hLA j q).trans (A.antitone hij (q+1))
    · simp [hij]
  have hPF : ∀ i q, (P i q).FG := by
    intro i q
    refine Submodule.fg_iSup _ fun j => ?_
    by_cases hij : i ≤ j
    · simpa only [ite_eq_left hij] using hLF j q
    · rw [ite_eq_right hij]
      exact Submodule.fg_bot
  have hPD : ∀ i q, Submodule.map (bd q) (P i q) ≤ D.V i q := by
    intro i q
    change Submodule.map (bd q) (⨆ j : ι, if i ≤ j then L j q else ⊥) ≤ D.V i q
    rw [Submodule.map_iSup]
    refine iSup_le fun j => ?_
    by_cases hij : i ≤ j
    · rw [ite_eq_left hij, hLm]
      exact inf_le_left.trans (D.antitone hij q)
    · simp [hij]
  have hPant : ∀ {i j}, i ≤ j → ∀ q, P j q ≤ P i q := by
    intro i j hij q
    refine iSup_le fun k => ?_
    by_cases hjk : j ≤ k
    · have hik := hij.trans hjk
      exact (ite_eq_left hjk).le.trans
        ((ite_eq_left hik).ge.trans (le_iSup (fun l : ι => if i ≤ l then L l q else ⊥) k))
    · simp [hjk]
  have hPL : ∀ i q, L i q ≤ P i q := by
    intro i q
    simpa only [ite_eq_left le_rfl] using
      (le_iSup (fun j : ι => if i ≤ j then L j q else ⊥) i)
  let Espace : ι → ∀ q, Submodule K (C q) := fun i q =>
    match q with
    | 0 => D.V i 0
    | q+1 => if q < d then D.V i (q+1) ⊔ P i q else D.V i (q+1)
  have hDE : ∀ i q, D.V i q ≤ Espace i q := by
    intro i q
    cases q with
    | zero => exact le_rfl
    | succ q => simp only [Espace]; split <;> simp
  let E : SubchainDiagram (ι := ι) bd := {
    V := Espace
    antitone := by
      intro i j hij q
      cases q with
      | zero => exact D.antitone hij 0
      | succ q =>
        simp only [Espace]
        split
        · exact sup_le_sup (D.antitone hij (q+1)) (hPant hij q)
        · exact D.antitone hij (q+1)
    boundary := by
      intro i q
      change Submodule.map (bd q) (if q < d then D.V i (q+1) ⊔ P i q
        else D.V i (q+1)) ≤ Espace i q
      split
      · rw [Submodule.map_sup]
        exact sup_le ((D.boundary i q).trans (hDE i q)) ((hPD i q).trans (hDE i q))
      · exact (D.boundary i q).trans (hDE i q) }
  refine ⟨E, hDE, ?_, ?_, ?_, ?_⟩
  · intro i q
    cases q with
    | zero => exact hDA i 0
    | succ q =>
      change (if q < d then D.V i (q+1) ⊔ P i q else D.V i (q+1)) ≤ A.V i (q+1)
      split
      · exact sup_le (hDA i (q+1)) (hPA i q)
      · exact hDA i (q+1)
  · intro i q
    cases q with
    | zero => exact hD i 0
    | succ q =>
      change (if q < d then D.V i (q+1) ⊔ P i q else D.V i (q+1)).FG
      split
      · exact (hD i (q+1)).sup (hPF i q)
      · exact hD i (q+1)
  · intro i q hq
    cases q with
    | zero => omega
    | succ q =>
      change (if q < d then D.V i (q+1) ⊔ P i q else D.V i (q+1)) = D.V i (q+1)
      rw [ite_eq_right (by omega)]
  · intro i q hq
    change D.V i q ⊓ Submodule.map (bd q) (A.V i (q+1)) ≤
      Submodule.map (bd q) (if q < d then D.V i (q+1) ⊔ P i q else D.V i (q+1))
    rw [ite_eq_left hq, ← hLm]
    exact Submodule.map_mono ((hPL i q).trans le_sup_right)

/-- Iterating the finite enlargement gives arbitrarily many compatible stages;
each degree greater than the cutoff is unchanged, and every old ambient
boundary is filled at the next stage. -/
theorem exists_boundary_stages
    (hDA : ∀ i q, D.V i q ≤ A.V i q)
    (hD : ∀ i q, (D.V i q).FG) (d : ℕ) :
    ∃ T : ℕ → SubchainDiagram (ι := ι) bd, T 0 = D ∧
      (∀ j i q, (T j).V i q ≤ A.V i q) ∧
      (∀ j i q, ((T j).V i q).FG) ∧
      (∀ j i q, (T j).V i q ≤ (T (j+1)).V i q) ∧
      (∀ j i q, d < q → (T j).V i q = D.V i q) ∧
      (∀ j i q, q < d → (T j).V i q ⊓ Submodule.map (bd q) (A.V i (q+1)) ≤
        Submodule.map (bd q) ((T (j+1)).V i (q+1))) := by
  classical
  let Good := {X : SubchainDiagram (ι := ι) bd //
      (∀ i q, X.V i q ≤ A.V i q) ∧ (∀ i q, (X.V i q).FG)}
  have he : ∀ X : Good, ∃ Y : Good,
      (∀ i q, X.val.V i q ≤ Y.val.V i q) ∧
      (∀ i q, d < q → Y.val.V i q = X.val.V i q) ∧
      (∀ i q, q < d → X.val.V i q ⊓ Submodule.map (bd q) (A.V i (q+1)) ≤
        Submodule.map (bd q) (Y.val.V i (q+1))) := by
    intro X
    obtain ⟨Y, hXY,hYA,hY,hhigh,hfill⟩ :=
      exists_boundary_enlargement bd A X.val X.property.1 X.property.2 d
    exact ⟨⟨Y,hYA,hY⟩,hXY,hhigh,hfill⟩
  choose step hstep using he
  let seq : ℕ → Good := Nat.rec ⟨D,hDA,hD⟩ (fun _ x => step x)
  refine ⟨fun j => (seq j).val, rfl,
    fun j => (seq j).property.1, fun j => (seq j).property.2,
    fun j => (hstep (seq j)).1, ?_, fun j => (hstep (seq j)).2.2⟩
  intro j i q hq
  induction j with
  | zero => rfl
  | succ j ih => exact ((hstep (seq j)).2.1 i q hq).trans ih

end SubchainDiagram

end TopComb.AlgebraicHelly
