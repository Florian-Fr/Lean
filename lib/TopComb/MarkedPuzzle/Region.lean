module

public import TopComb.MarkedPuzzle.Attach

/-!
# Grids with frozen positions in one column

A vacancy can move between any two permitted sites if the
forbidden sites all lie in the rightmost column.
-/

@[expose] public section

noncomputable section

open Finset TopComb.PuzzleStability Equiv

namespace TopComb.MarkedPuzzle

variable {n m w h : ℕ}

variable {S : Set (Site w h)}

/-- All sites strictly to the left of column zero are available. -/
def Core (S : Set (Site w h)) := ∀ z, 1 ≤ z.1.val → z ∈ S

theorem Core.horiz (hc : Core S) (hw : 2 ≤ w) (z : Site w h) (hz : z ∈ S) :
    Transfer (Within Adj S) n z (⟨1,hw⟩,z.2) := by
  obtain ⟨i,j⟩ := z
  by_cases hi : 1 ≤ i.val
  · refine line transfer_equiv (fun x => (x,j)) 1 (fun a b ha he => ?_) i ⟨1,hw⟩ hi le_rfl
    exact Transfer.adjacent ⟨.inl ⟨.inl he,rfl⟩,hc _ ha,hc _ (show 1 ≤ b.val by omega)⟩
  exact Transfer.adjacent ⟨.inl ⟨.inl (show i.val+1 = 1 by omega),rfl⟩,hz,hc _ le_rfl⟩

theorem Core.linked (hc : Core S) (hw : 2 ≤ w) : Linked Adj n S := by
  intro x hx y hy
  refine (hc.horiz hw x hx).trans (Transfer.trans ?_ (hc.horiz hw y hy).symm)
  refine line transfer_equiv (fun i => ((⟨1,hw⟩ : Fin w),i)) 0
    (fun a b _ he => ?_) x.2 y.2 (Nat.zero_le _) (Nat.zero_le _)
  exact Transfer.adjacent ⟨.inr ⟨rfl,.inl he⟩,hc _ le_rfl,hc _ le_rfl⟩

/-- The region outside the first m sites of column zero. -/
def region (w h m : ℕ) : Set (Site w h) :=
  {z | 1 ≤ z.1.val ∨ m ≤ z.2.val}

theorem region_core : Core (region w h m) := fun _ h => .inl h

theorem region_step (hw : 3 ≤ w) (r : Fin h) :
    region w h r.val = insert (⟨0,by omega⟩,r) (region w h (r.val+1)) := by
  ext ⟨i,j⟩
  simp only [region,Set.mem_ofPred_eq,Set.mem_insert_iff,Prod.mk.injEq,Fin.ext_iff]
  omega

theorem grow (hw : 3 ≤ w) (hh : 2 ≤ h) (hn : n+2 ≤ w*h) (r : Fin h)
    (hf : Flexible Adj n (region w h (r.val+1))) : Flexible Adj n (region w h r.val) := by
  obtain ⟨s,hs⟩ := neighbor hh r
  let z : Fin w := ⟨0,by omega⟩
  let u : Fin w := ⟨1,by omega⟩
  let v : Fin w := ⟨2,by omega⟩
  have H : Junction Adj (region w h (r.val+1)) (z,r) (u,r) (v,r) (u,s) := by
    refine ⟨?_,.inl le_rfl,.inl (by decide : 1 ≤ 2),.inl le_rfl,
      .inl ⟨.inr rfl,rfl⟩,.inl ⟨.inl rfl,rfl⟩,.inr ⟨rfl,hs⟩,?_,?_,?_⟩
    · simp [region,z]
    · simp [v,u,Fin.ext_iff]
    · simp [hs.ne.symm]
    simp [hs.ne.symm]
  rw [region_step hw r]
  exact attach (by simpa [Site] using hn) hf
    (by rw [← region_step hw r]; exact region_core.linked (by omega)) H

end TopComb.MarkedPuzzle
