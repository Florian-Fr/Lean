module

public import TopComb.BorelDiagonal.Periodic.Columns
public import Mathlib.Data.Finset.Sort

/-!
# Symmetric descent on deleted pairs

On the disjoint pairs of faces of a face family `U`, the exchange of the two faces is free on
nonempty pairs, so a cochain with vanishing symmetrization is the symmetrization of its half
`half f` (the part where the smallest vertex lies in the first face)
(`TopComb.BorelDiagonal.Gram.norm_half`). Consequently a periodic coboundary sequence whose only
nonzero component is its bottom one reduces to a single symmetric primitive on the deleted pairs
(`TopComb.BorelDiagonal.Gram.periodic_descent`).
-/

@[expose] public section

noncomputable section
open Finset
open scoped BigOperators Classical
namespace TopComb.BorelDiagonal.Gram
variable {V : Type*} [LinearOrder V]

/-- Two cochains agree on all disjoint pairs of faces of `U`. -/
def EqDeleted (U : Set (Finset V)) (f g : Cochain V) : Prop :=
 ∀ s∈U, ∀ t∈U, Disjoint s t → f s t=g s t

/-- A cochain vanishing whenever one of the faces is empty. -/
def EmptyZero (f : Cochain V) : Prop :=
 (∀ s, f s ∅=0) ∧ ∀ t, f ∅ t=0

theorem deleted_delta {U : Set (Finset V)} (hU : ClosedFaces U)
 {f g : Cochain V} (h : EqDeleted U f g) : EqDeleted U (delta f) (delta g) := by
 intro s hs t ht hst
 unfold delta
 congr 1
 · apply sum_congr rfl
   intro x hx
   exact h _ (hU _ hs _ (erase_subset _ _)) _ ht (hst.mono_left (erase_subset _ _))
 · apply sum_congr rfl
   intro x hx
   exact h _ hs _ (hU _ ht _ (erase_subset _ _)) (hst.mono_right (erase_subset _ _))

/-- The part of a cochain on the pairs whose smallest vertex lies in the first face. -/
def half (f : Cochain V) : Cochain V := fun s t =>
 if h : (s∪t).Nonempty then if (s∪t).min' h∈s then f s t else 0 else 0

theorem half_empty {f : Cochain V} (h : EmptyZero f) : EmptyZero (half f) := by
 constructor
 · intro s; simp [half,h.1]
 · intro t; simp [half]

theorem delta_empty {f : Cochain V} (h : EmptyZero f) : EmptyZero (delta f) := by
 constructor
 · intro s; simp [delta,h.1]
 · intro t; simp [delta,h.2]

omit [LinearOrder V] in
theorem add_empty {f g : Cochain V} (hf : EmptyZero f) (hg : EmptyZero g) :
 EmptyZero (f+g) := by constructor <;> intro s <;> simp [hf.1,hf.2,hg.1,hg.2]

theorem norm_half {U : Set (Finset V)} {f : Cochain V}
 (hf : EmptyZero f) (hsym : EqDeleted U (norm f) 0) :
 EqDeleted U (norm (half f)) f := by
 intro s hs t ht hdis
 have hsymm : f t s=f s t := by
   have hh := hsym s hs t ht hdis
   change f s t+f t s=0 at hh
   have h := congrArg (fun z : F=>z+f s t) hh
   rw [show f s t+f t s+f s t=(f s t+f s t)+f t s by abel,sum_self_zmod2,zero_add,zero_add] at h
   exact h
 by_cases hne : (s∪t).Nonempty
 · have hne' : (t∪s).Nonempty := by simpa [union_comm] using hne
   have hmin : (t∪s).min' hne'=(s∪t).min' hne := by congr 1; exact union_comm _ _
   rcases mem_union.mp (min'_mem (s∪t) hne) with h | h
   · have ht' : (s∪t).min' hne∉t := fun ht'=>disjoint_left.mp hdis h ht'
     simp [norm,half,hne,hne',hmin,h,ht']
   · have hs' : (s∪t).min' hne∉s := fun hs'=>disjoint_left.mp hdis hs' h
     simp [norm,half,hne,hne',hmin,h,hs',hsymm]
 · have hs0 : s=∅ := by
     apply eq_empty_iff_forall_notMem.mpr
     intro a ha
     exact hne ⟨a,mem_union_left _ ha⟩
   have ht0 : t=∅ := by
     apply eq_empty_iff_forall_notMem.mpr
     intro a ha
     exact hne ⟨a,mem_union_right _ ha⟩
   subst s; subst t
   simp [norm,half,hf.1]

omit [LinearOrder V] in
theorem norm_add (f g : Cochain V) : norm (f+g)=norm f+norm g := by
 funext s t
 simp only [norm,Pi.add_apply]
 abel

/-- A periodic coboundary whose only nonzero component is its bottom is
an ordinary symmetric coboundary on the deleted pairs. This elementary
descent uses the free exchange action on nonempty disjoint pairs. -/
theorem periodic_descent (U : Set (Finset V)) (hU : ClosedFaces U)
 (n : ℕ) (w : ℕ→Cochain V) (b : Cochain V)
 (he : ∀ i≤n, EmptyZero (w i))
 (h0 : EqDeleted U (delta (w 0)) b)
 (hs : ∀ i<n, EqDeleted U (delta (w (i+1))+norm (w i)) 0)
 (hn : EqDeleted U (norm (w n)) 0) :
 ∃ p, EmptyZero p ∧ EqDeleted U (norm p) 0 ∧ EqDeleted U (delta p) b := by
 induction n generalizing w with
 | zero =>
   exact ⟨w 0,he 0 (by omega),hn,h0⟩
 | succ n ih =>
   let h := half (w (n+1))
   have hh := norm_half (he (n+1) (by omega)) hn
   have hδ := deleted_delta hU hh
   let w' : ℕ→Cochain V := fun i=>if i=n then w i+delta h else w i
   have hend : EqDeleted U (norm (w' n)) 0 := by
     intro s hs' t ht' hd
     have hprev := hs n (by omega) s hs' t ht' hd
     have hh' := hδ s hs' t ht' hd
     change delta (norm h) s t=delta (w (n+1)) s t at hh'
     simp only [w',ite_eq_left rfl,norm_add,←delta_norm,Pi.add_apply,hh']
     rw [add_comm]
     exact hprev
   apply ih w'
   · intro i hi
     by_cases hie : i=n
     · subst i
       simpa [w'] using add_empty (he n (by omega)) (delta_empty (half_empty (he (n+1) (by omega))))
     · simpa [w',hie] using he i (by omega)
   · by_cases hz : n=0
     · subst n
       have hδδ : delta (w' 0)=delta (w 0) := by simp [w',delta_add,delta_delta]
       rw [hδδ]; exact h0
     · simpa [w',Ne.symm hz] using h0
   · intro i hi
     have hin : i≠n := by omega
     by_cases hin' : i+1=n
     · simpa [w',hin,hin',delta_add,delta_delta] using hs i (by omega)
     · simpa [w',hin,hin'] using hs i (by omega)
   · exact hend

end TopComb.BorelDiagonal.Gram
