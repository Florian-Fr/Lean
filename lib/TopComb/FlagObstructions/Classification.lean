module

public import TopComb.FlagObstructions.Proper
public import TopComb.FlagObstructions.FaceCount
public import TopComb.FlagObstructions.Applications

/-!
# Cycles and obstructions to shellability in flag complexes

R. Woodroofe, *Vertex decomposable graphs and obstructions to shellability*,
arXiv:0810.0311, Theorems 10 and 18. The forbidden cycles are detected on the pure skeleton
of maximum-size independent sets. In even length this skeleton is disconnected, and in odd
length its third h-number is negative.
-/

@[expose] public section

open Fin.NatCast
open Finset SimpleGraph PreAbstractSimplicialComplex TopComb.IndCx

namespace TopComb.FlagObstructions

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {n r : ℕ}
  (e : cycleGraph n ↪g G) {R : Type*} [CommRing R] [Nontrivial R]

private theorem not_cm_even [NeZero n] (hn : 4 ≤ n) (hr : n = 2*r) :
    ¬ IsCohenMacaulay R (layer (onCycle e) r) := by
  intro h
  have hm (a : Fin n) : alternating e a r ∈ layer (onCycle e) r := by
    have hh := alternating_mem e a (by omega) (by omega : 2*r ≤ n) (by omega)
    exact ⟨hh.1,_,hh,card_alternating _ _ (by omega),Subset.rfl⟩
  have hv (a : Fin n) : {e a} ∈ layer (onCycle e) r :=
    singleton_mem_of_mem (hm a) (mem_alternating _ _ (by omega))
  have h2 := (h.isAcyclicBelow (hm 0)).mono
    (show 2 ≤ #(alternating e 0 r) by rw [card_alternating _ _ (by omega)]; omega)
  have hdis : Disjoint (alternating e 0 r) (alternating e 1 r) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,hj'⟩ := mem_image.mp hy
    have he := congrArg Fin.val (e.injective hj')
    have hi' := mem_range.mp hi
    have hj'' := mem_range.mp hj
    rw [zero_add,add_comm (1:Fin n),← Nat.cast_succ,Fin.val_natCast,Fin.val_natCast,
      Nat.mod_eq_of_lt (by omega : 2*j+1 < n),Nat.mod_eq_of_lt (by omega : 2*i < n)] at he
    omega
  have hc (x : V) (p : Relation.ReflTransGen
      (fun x y => ({x,y} : Finset V) ∈ layer (onCycle e) r) (e 0) x) :
      x ∈ alternating e 0 r := by
    induction p with
    | refl => exact mem_alternating _ _ (by omega)
    | @tail a b _ hab ih =>
      obtain ⟨-,t,ht,htc,hsub⟩ := hab
      rcases alternating_even e (by omega) hr ht htc with rfl|rfl
      · exact hsub (by simp)
      exact (Finset.disjoint_left.mp hdis ih (hsub (by simp))).elim
  exact Finset.disjoint_left.mp hdis (hc _ (h2.reflTransGen (hv 0) (hv 1)))
    (mem_alternating _ _ (by omega))

/-- The maximum layer of a cycle is not Cohen–Macaulay for `n = 4` or `n ≥ 6`. -/
theorem not_cm_cycle (hn : n = 4 ∨ 6 ≤ n) :
    ¬ IsCohenMacaulay R (layer (onCycle e) (n/2)) := by
  have : NeZero n := ⟨by omega⟩
  rcases show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega with he|he
  · exact not_cm_even e (by omega) he
  exact not_cm_odd e (by omega) he

theorem not_shellable_cycle (hn : n = 4 ∨ 6 ≤ n) : ¬ IsNonpureShellable (onCycle e) := by
  intro h
  have : NeZero n := ⟨by omega⟩
  refine not_cm_cycle (R := ℤ) e hn (cm_layer_of_shellable (shellable_layer_of_top h ?_))
  intro s hs
  have := max_size e (by omega) hs
  omega

/-- Theorem 10 of arXiv:0810.0311. On every induced cycle the three properties
hold precisely at lengths three and five. -/
theorem cycle_iff (R : Type*) [CommRing R] [Nontrivial R] (hn : 3 ≤ n) :
    (Decomposable G (points e) ↔ n = 3 ∨ n = 5) ∧
    (IsNonpureShellable (onCycle e) ↔ n = 3 ∨ n = 5) ∧
    (Sequential R (onCycle e) ↔ n = 3 ∨ n = 5) := by
  have h (ht : IsNonpureShellable (onCycle e)) : n = 3 ∨ n = 5 := by
    by_contra he
    exact not_shellable_cycle e (by omega) ht
  refine ⟨⟨fun h' => h h'.shellable,fun he => (allowed_cycle e he).decomposable⟩,
    ⟨h,fun he => (allowed_cycle e he).decomposable.shellable⟩,
    ⟨?_,fun he => (allowed_cycle e he).decomposable.sequential R⟩⟩
  intro ht
  by_contra he
  exact not_cm_cycle (R := R) e (by omega) (ht _)

/-- The graph formulation of an obstruction to shellability, minimal under induced
subcomplexes as in the proof of Theorem 18 of arXiv:0810.0311. -/
def Obstruction (G : SimpleGraph V) (A : Finset V) : Prop :=
  ¬ IsNonpureShellable (indPre G A) ∧ ∀ B ⊂ A, IsNonpureShellable (indPre G B)

/-- Theorem 18 of R. Woodroofe, arXiv:0810.0311. The obstructions to shellability
among independence complexes are precisely the cycles on four or at least six vertices. -/
theorem obstruction_iff {A : Finset V} :
    Obstruction G A ↔ ∃ n, (n = 4 ∨ 6 ≤ n) ∧ ∃ f : cycleGraph n ↪g G, points f = A := by
  constructor
  · rintro ⟨hn,hs⟩
    have h : ¬ Allowed G A := fun h => hn h.decomposable.shellable
    unfold Allowed at h
    push Not at h
    obtain ⟨m,hm,f,hf,hne⟩ := h
    have hc : m = 4 ∨ 6 ≤ m := by omega
    have hsub : points f ⊆ A := image_subset_iff.mpr fun i _ => hf i
    refine ⟨m,hc,f,?_⟩
    exact hsub.eq_or_ssubset.resolve_right fun h' => not_shellable_cycle f hc (hs _ h')
  · rintro ⟨m,hm,f,rfl⟩
    exact ⟨not_shellable_cycle f hm,fun _ hs =>
      (proper_allowed f (by omega) hs).decomposable.shellable⟩

end TopComb.FlagObstructions
