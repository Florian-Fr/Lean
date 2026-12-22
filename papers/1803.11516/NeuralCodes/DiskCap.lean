module

public import NeuralCodes.OnePair

/-!
# Expanding a triangulated disk to its cone

Attach the apex by one edge at the start of the path. Each boundary step
then contributes an edge and a triangle. Each internal split contributes
a triangle and a tetrahedron after both smaller disks have been coned.
Distinct path vertices ensure that the face paired with each simplex is new.
-/

@[expose] public section

namespace NeuralCodes.Cells

open Finset TopComb.SetChain

namespace DiskCap

variable {K M Y : Cx} {a b c s : ℕ} {p q : List ℕ} {z : Chains}

private theorem vertices (d : Disk K a b p z) :
    ∀ x ∈ a :: p ++ [b], ({x} : Finset ℕ) ∈ K := by
  induction d with
  | edge he =>
    intro x hx
    exact (K.isRelLowerSet_faces he).2
      (singleton_subset_iff.mpr (by simpa using hx)) (singleton_nonempty _)
  | split _ _ _ il ir =>
    intro x hx
    simp only [List.mem_cons, List.mem_append] at hx il ir
    grind

private theorem cut_infix {x y : ℕ} (p q : List ℕ) (b : ℕ)
    (h : List.IsInfix [x,y] (p ++ b :: q)) :
    List.IsInfix [x,y] (p ++ [b]) ∨ List.IsInfix [x,y] (b :: q) := by
  induction p with
  | nil => exact .inr h
  | cons a p ih =>
    rw [List.cons_append, List.infix_cons_iff] at h
    rw [List.cons_append, List.infix_cons_iff]
    rcases h with h | h
    · exact .inl (.inl (by cases p <;> simpa using h))
    exact (ih h).imp_left Or.inr

private theorem lift_supp (hle : M ≤ Y) (hz : supp ℤ (aug M) 4 z) :
    supp ℤ (aug Y) 4 z := by
  apply (supp_iff ℤ).mpr
  intro m hm
  obtain ⟨h, hc⟩ := (supp_iff ℤ).mp hz m hm
  exact ⟨Or.imp_right (fun h => hle h) h, hc⟩

private theorem tetra_supp (ht : ({s,a,b,c} : Finset ℕ) ∈ Y) :
    supp ℤ (aug Y) 4 (cone ℤ s (oriented ℤ [a,b,c])) := by
  rw [← oriented_cons]
  apply (supp_iff ℤ).mpr
  intro t ht'
  have he : t = [s,a,b,c].toFinset := by
    by_contra hn
    exact ht' (oriented_apply_of_ne ℤ hn)
  have hd : [s,a,b,c].Nodup := by
    by_contra hn
    exact ht' (by rw [oriented_of_not_nodup ℤ hn]; rfl)
  rw [he, List.toFinset_card_of_nodup hd]
  exact ⟨Or.inr (by simpa using ht), rfl⟩

private structure Cap (M Y : Cx) (s a b : ℕ) (p : List ℕ) (z : Chains) : Prop where
  small : Small Y
  collapse : Y.CollapsesTo M
  close : ({s,a,b} : Finset ℕ) ∈ Y
  wall : ∀ x y, List.IsInfix [x,y] (a :: p ++ [b]) → ({s,x,y} : Finset ℕ) ∈ Y
  support : supp ℤ (aug Y) 4 (cone ℤ s z)
  fresh : ∀ m ∈ Y, m ∈ M ∨ (s ∈ m ∧ ∀ v ∈ m, v = s ∨ v ∈ a :: p ++ [b])

private theorem Cap.old (h : Cap M Y s a b p z) {m : Finset ℕ} (hm : m ∈ Y)
    {v : ℕ} (hv : v ∈ m) (hne : v ≠ s) (hn : v ∉ a :: p ++ [b]) : m ∈ M := by
  exact (h.fresh m hm).resolve_right fun hx => hn ((hx.2 v hv).resolve_left hne)

private theorem cap_edge (h : Small M) (he : ({a,b} : Finset ℕ) ∈ M)
    (ha : ({s,a} : Finset ℕ) ∈ M) (hb : ({s,b} : Finset ℕ) ∉ M) :
    ∃ Y, Cap M Y s a b [] 0 := by
  obtain ⟨Y, hy, hc, hm⟩ := expand_edge h hb (by rwa [pair_comm]) he
  have htri : ({s,a,b} : Finset ℕ) ∈ Y :=
    (hm _).mpr (.inr (.inr (insert_comm s a _)))
  refine ⟨Y, hy, hc, htri, ?_, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨rfl, rfl⟩ : x = a ∧ y = b := by simpa [List.infix_cons_iff] using hxy
    exact htri
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro m hmem
    rcases (hm m).mp hmem with ho | rfl | rfl
    · exact .inl ho
    · right
      simp
    · right
      simp

private theorem cap_split {A B : Cx} {u v : Chains}
    (l : Cap M A s a b p u) (r : Cap A B s b c q v)
    (ht : ({a,b,c} : Finset ℕ) ∈ B) (hn : ({s,a,c} : Finset ℕ) ∉ B) :
    ∃ Y, Cap M Y s a c (p ++ b :: q) (u + v + oriented ℤ [a,b,c]) := by
  have hba : ({b,s,a} : Finset ℕ) ∈ B := by
    rw [insert_comm b s, pair_comm b a]
    exact r.collapse.le l.close
  have hbc : ({b,s,c} : Finset ℕ) ∈ B := by
    rw [insert_comm b s]
    exact r.close
  have hbt : ({b,a,c} : Finset ℕ) ∈ B := by rwa [insert_comm b a]
  obtain ⟨Y, hy, hc, hm⟩ := expand_triangle r.small hn hba hbc hbt
  have htet : ({s,a,b,c} : Finset ℕ) ∈ Y := by
    rw [insert_comm a b, insert_comm s b]
    exact (hm _).mpr (.inr (.inr rfl))
  refine ⟨Y, hy, hc.trans (r.collapse.trans l.collapse),
    (hm _).mpr (.inr (.inl rfl)), ?_, ?_, ?_⟩
  · intro x y hxy
    have hpath : List.IsInfix [x,y] ((a :: p) ++ b :: (q ++ [c])) := by
      simpa using hxy
    rcases cut_infix _ _ _ hpath with hl | hr
    · exact hc.le (r.collapse.le (l.wall x y hl))
    · exact hc.le (r.wall x y hr)
  · rw [map_add, map_add]
    have h1 := lift_supp (r.collapse.le.trans hc.le) l.support
    have h2 := lift_supp hc.le r.support
    exact Submodule.add_mem _ (Submodule.add_mem _ h1 h2) (tetra_supp htet)
  · intro m hmem
    rcases (hm m).mp hmem with ho | rfl | rfl
    · rcases r.fresh m ho with ha | ⟨hs, hrest⟩
      · rcases l.fresh m ha with hi | ⟨hs, hrest⟩
        · exact .inl hi
        · refine .inr ⟨hs, fun x hx => ?_⟩
          have := hrest x hx
          simp at this ⊢
          tauto
      · refine .inr ⟨hs, fun x hx => ?_⟩
        have := hrest x hx
        simp at this ⊢
        tauto
    · right
      simp
    · right
      simp

private theorem grow (hs : ({s} : Finset ℕ) ∉ K)
    (d : Disk K a b p z) (hn : (a :: p ++ [b]).Nodup)
    (h : Small M) (hk : K ≤ M) (ha : ({s,a} : Finset ℕ) ∈ M)
    (hf : ∀ x ∈ p ++ [b], ({s,x} : Finset ℕ) ∉ M) :
    ∃ Y, Cap M Y s a b p z := by
  induction d generalizing M with
  | edge he => exact cap_edge h (hk he) ha (hf _ (by simp))
  | @split a b c p q u v dl dr ht il ir =>
    have hl : ((a :: p ++ [b]) ++ (q ++ [c])).Nodup := by simpa using hn
    have hr : ((a :: p) ++ (b :: q ++ [c])).Nodup := by simpa using hn
    obtain ⟨nl, _, hd⟩ := List.nodup_append.mp hl
    obtain ⟨_, nr, he⟩ := List.nodup_append.mp hr
    obtain ⟨A, l⟩ := il nl h hk ha (fun x hx => hf x (by simp at hx ⊢; tauto))
    have hb : ({s,b} : Finset ℕ) ∈ A :=
      (A.isRelLowerSet_faces l.close).2
        (insert_subset_iff.mpr ⟨by simp, singleton_subset_iff.mpr (by simp)⟩)
        (insert_nonempty _ _)
    have freshA : ∀ x ∈ q ++ [c], ({s,x} : Finset ℕ) ∉ A := by
      intro x hx hmem
      have hxs : x ≠ s := by
        rintro rfl
        exact hs (vertices dr x (by simpa using Or.inr hx))
      exact hf x (by simp at hx ⊢; tauto) (l.old hmem (by simp : x ∈ ({s,x} : Finset ℕ))
        hxs (fun hxl => hd x hxl x hx rfl))
    obtain ⟨B, r⟩ := ir nr l.small (hk.trans l.collapse.le) hb freshA
    apply cap_split l r (r.collapse.le (l.collapse.le (hk ht)))
    intro hmem
    have has : a ≠ s := by
      rintro rfl
      exact hs (vertices dl a (by simp))
    have hm := r.old hmem (by simp : a ∈ ({s,a,c} : Finset ℕ)) has
      (fun hm => he a (by simp) a hm rfl)
    exact freshA c (by simp) ((A.isRelLowerSet_faces hm).2
      (insert_subset_iff.mpr ⟨by simp, singleton_subset_iff.mpr (by simp)⟩)
      (insert_nonempty _ _))

end DiskCap

open DiskCap

/-- Coning a triangulated polygon is a sequence of elementary expansions.
The new faces all contain the apex and use only vertices of the polygon. -/
theorem disk_cap {K : Cx} (h : Small K) {a b : ℕ} {p : List ℕ} {z : Chains}
    (d : Disk K a b p z) (hn : (a :: p ++ [b]).Nodup) (s : ℕ)
    (hs : ({s} : Finset ℕ) ∉ K) :
    ∃ Y : Cx, Small Y ∧ Y.CollapsesTo K ∧ ({s,a,b} : Finset ℕ) ∈ Y ∧
      (∀ x y, List.IsInfix [x,y] (a :: p ++ [b]) → ({s,x,y} : Finset ℕ) ∈ Y) ∧
      supp ℤ (aug Y) 4 (cone ℤ s z) ∧
      (∀ m ∈ Y, m ∈ K ∨ (s ∈ m ∧ ∀ v ∈ m, v = s ∨ v ∈ a :: p ++ [b])) := by
  obtain ⟨M, hM, hc, hm⟩ := expand_vertex h hs (vertices d a (by simp))
  have ha : ({s,a} : Finset ℕ) ∈ M := (hm _).mpr (.inr (.inr (pair_comm s a)))
  have hf : ∀ x ∈ p ++ [b], ({s,x} : Finset ℕ) ∉ M := by
    intro x hx hmem
    have hxs : x ≠ s := by
      rintro rfl
      exact hs (vertices d x (by simpa using Or.inr hx))
    have hxa : x ≠ a := by
      rintro rfl
      exact (List.nodup_cons.mp (by simpa using hn)).1 hx
    have hxmem : x ∈ ({s,x} : Finset ℕ) := by simp
    rcases (hm _).mp hmem with hk | he | he
    · exact hs ((K.isRelLowerSet_faces hk).2
        (singleton_subset_iff.mpr (by simp)) (singleton_nonempty _))
    · rw [he] at hxmem
      exact hxs (mem_singleton.mp hxmem)
    · rw [he] at hxmem
      simp [hxs, hxa] at hxmem
  obtain ⟨Y, cap⟩ := grow hs d hn hM hc.le ha hf
  refine ⟨Y, cap.small, cap.collapse.trans hc, cap.close, cap.wall, cap.support, ?_⟩
  intro m hmem
  rcases cap.fresh m hmem with ho | hnew
  · rcases (hm m).mp ho with hk | rfl | rfl
    · exact .inl hk
    · right
      simp
    · right
      simp
  exact .inr hnew

end NeuralCodes.Cells
