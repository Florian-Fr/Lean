module

public import NeuralCodes.OnePair

/-!
# Expanding by the join of an edge with a path

Two cones over the same path are already present. Start with the edge between
their apices and the triangle at the first vertex. At every step the next
triangle and the tetrahedron over the intervening edge form an expansion pair.
The resulting chain is the double cone on the oriented path.
-/

@[expose] public section

namespace NeuralCodes.Cells

open TopComb.SetChain

variable {K : Cx} {s t a b : ℕ}

private theorem joined_supp (h : ({s,t,a,b} : Finset ℕ) ∈ K) :
    supp ℤ (aug K) 4 (cone ℤ s (cone ℤ t (oriented ℤ [a,b]))) := by
  change supp ℤ (aug K) 4 (oriented ℤ [s,t,a,b])
  rw [supp_iff]
  intro u hu
  have he : u = [s,t,a,b].toFinset := by
    by_contra hne
    exact hu (oriented_apply_of_ne ℤ hne)
  subst u
  have hn : [s,t,a,b].Nodup := by
    by_contra hn
    exact hu (by rw [oriented_of_not_nodup ℤ hn]; rfl)
  exact ⟨Or.inr (by simpa using h), List.toFinset_card_of_nodup hn⟩

private theorem no_shortcut {p : List ℕ} (hn : (a :: p ++ [b]).Nodup) (hp : p ≠ [])
    (ha : s ∉ a :: p ++ [b]) (hb : t ∉ a :: p ++ [b])
    {x y : ℕ} (he : List.IsInfix [x,y] (a :: p ++ [b])) :
    ¬({s,t,a,b} : Finset ℕ) ⊆ {s,t,x,y} := by
  intro h
  have ha' := h (show a ∈ ({s,t,a,b} : Finset ℕ) by simp)
  have hb' := h (show b ∈ ({s,t,a,b} : Finset ℕ) by simp)
  cases p with
  | nil => contradiction
  | cons c p =>
    change [x,y] <:+: a :: c :: (p ++ [b]) at he
    rcases List.infix_cons_iff.mp he with hi | hi
    · obtain ⟨rfl, rfl, _⟩ := (List.cons_prefix_cons.mp hi).imp_right List.cons_prefix_cons.mp
      simp at hn ha hb hb'
      grind
    · have hx := hi.subset (show x ∈ [x,y] by simp)
      have hy := hi.subset (show y ∈ [x,y] by simp)
      simp at hn ha hb ha' hx hy
      grind

private theorem step (h : Small K) (hne : s ≠ t)
    (hsa : s ≠ a) (hsb : s ≠ b) (hta : t ≠ a) (htb : t ≠ b) (hab : a ≠ b)
    (hx : ({s,t,a} : Finset ℕ) ∈ K) (hy : ({s,t,b} : Finset ℕ) ∉ K)
    (hs : ({s,a,b} : Finset ℕ) ∈ K) (ht : ({t,a,b} : Finset ℕ) ∈ K) :
    ∃ Y : Cx, Small Y ∧ Y.CollapsesTo K ∧
      ∀ m, m ∈ Y ↔ m ∈ K ∨ m = {s,t,b} ∨ m = {s,t,a,b} := by
  apply expansion K h _ _ a
  · ext v
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · simp [hsa.symm, hta.symm, hab]
  · simp
  · exact hy
  · simp [hne, hsa, hsb, hta, htb, hab]
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · rwa [Finset.erase_insert (by simp [hne, hsa, hsb])]
  · rwa [Finset.erase_insert_of_ne hne, Finset.erase_insert (by simp [hta, htb])]
  · rwa [Finset.erase_insert_of_ne hsb, Finset.erase_insert_of_ne htb,
      Finset.erase_insert_of_ne hab, Finset.erase_singleton]

private theorem sweep {p : List ℕ} (h : Small K)
    (hn : (a :: p).Nodup) (hne : s ≠ t) (ha : s ∉ a :: p) (hb : t ∉ a :: p)
    (hs : ∀ x y, List.IsInfix [x,y] (a :: p) → ({s,x,y} : Finset ℕ) ∈ K)
    (ht : ∀ x y, List.IsInfix [x,y] (a :: p) → ({t,x,y} : Finset ℕ) ∈ K)
    (hx : ({s,t,a} : Finset ℕ) ∈ K) (hf : ∀ y ∈ p, ({s,t,y} : Finset ℕ) ∉ K) :
    ∃ Y : Cx, Small Y ∧ Y.CollapsesTo K ∧
      (∀ z ∈ a :: p, ({s,t,z} : Finset ℕ) ∈ Y) ∧
      (∀ u ∈ Y, u ∈ K ∨ ∃ x y, List.IsInfix [x,y] (a :: p) ∧ u ⊆ {s,t,x,y}) ∧
      supp ℤ (aug Y) 4 (cone ℤ s (cone ℤ t (line a p))) := by
  induction p generalizing K a with
  | nil =>
    refine ⟨K, h, .refl _, ?_, fun u hu => Or.inl hu, ?_⟩
    · simpa using hx
    · simp only [line, map_zero]
      exact (Finsupp.supported _ _ _).zero_mem
  | cons b p ih =>
    have hp : List.IsInfix [a,b] (a :: b :: p) := ⟨[], p, rfl⟩
    have he {x y : ℕ} (hxy : List.IsInfix [x,y] (b :: p)) :
        List.IsInfix [x,y] (a :: b :: p) := List.infix_cons_iff.mpr (Or.inr hxy)
    rw [List.nodup_cons] at hn
    simp only [List.mem_cons, not_or] at ha hb
    obtain ⟨M, hm, hmk, hm'⟩ := step h hne ha.1 ha.2.1 hb.1 hb.2.1
      (fun e => hn.1 (by simp [e])) hx (hf b List.mem_cons_self) (hs _ _ hp) (ht _ _ hp)
    have hy : ({s,t,b} : Finset ℕ) ∈ M := (hm' _).mpr (.inr (.inl rfl))
    have hfuture (z : ℕ) (hz : z ∈ p) : ({s,t,z} : Finset ℕ) ∉ M := by
      intro hZ
      have h₁ := hf z (List.mem_cons_of_mem b hz)
      have h₂ : a ∉ p := fun e => hn.1 (List.mem_cons_of_mem b e)
      have h₃ := (List.nodup_cons.mp hn.2).1
      rcases (hm' _).mp hZ with hk | hl | hl
      · exact h₁ hk
      all_goals
        have hmz := show z ∈ ({s,t,z} : Finset ℕ) by simp
        rw [hl] at hmz
        simp at hmz
        grind
    obtain ⟨Y, hY, hYM, htri, hnew, hchain⟩ := ih hm hn.2
      (by simp [ha]) (by simp [hb])
      (fun _ _ hxy => hmk.le (hs _ _ (he hxy))) (fun _ _ hxy => hmk.le (ht _ _ (he hxy)))
      hy hfuture
    refine ⟨Y, hY, hYM.trans hmk, ?_, ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hYM.le (hmk.le hx)
      exact htri z hz
    · intro u hu
      rcases hnew u hu with hu' | ⟨x, y, hxy, hsub⟩
      · rcases (hm' u).mp hu' with hk | rfl | rfl
        · exact .inl hk
        · exact .inr ⟨a, b, hp, by simp [Finset.insert_subset_iff]⟩
        · exact .inr ⟨a, b, hp, fun _ h => h⟩
      exact .inr ⟨x, y, he hxy, hsub⟩
    · rw [line, map_add, map_add]
      have htop : ({s,t,a,b} : Finset ℕ) ∈ M := (hm' _).mpr (.inr (.inr rfl))
      exact Submodule.add_mem _ (joined_supp (hYM.le htop)) hchain

/-- Expand two cones over a path into the join of the path with their apex edge.
The tetrahedron over the closing edge is absent when the path has an internal vertex. -/
theorem join_cap {K : Cx} (h : Small K) {a b s t : ℕ} {p : List ℕ}
    (hn : (a :: p ++ [b]).Nodup) (hp : p ≠ []) (hst : ({s,t} : Finset ℕ) ∉ K)
    (hne : s ≠ t) (ha : s ∉ a :: p ++ [b]) (hb : t ∉ a :: p ++ [b])
    (hs : ∀ x y, List.IsInfix [x,y] (a :: p ++ [b]) → ({s,x,y} : Finset ℕ) ∈ K)
    (ht : ∀ x y, List.IsInfix [x,y] (a :: p ++ [b]) → ({t,x,y} : Finset ℕ) ∈ K) :
    ∃ Y : Cx, Small Y ∧ Y.CollapsesTo K ∧
      ({s,t,a,b} : Finset ℕ) ∉ Y ∧ ({s,t,a} : Finset ℕ) ∈ Y ∧ ({s,t,b} : Finset ℕ) ∈ Y ∧
      supp ℤ (aug Y) 4 (cone ℤ s (cone ℤ t (line a (p ++ [b])))) := by
  obtain ⟨c, q, hq⟩ := List.exists_cons_of_ne_nil hp
  have he : List.IsInfix [a,c] (a :: p ++ [b]) := by
    rw [hq]
    exact ⟨[], q ++ [b], rfl⟩
  have hsa : ({a,s} : Finset ℕ) ∈ K :=
    (K.isRelLowerSet_faces (hs _ _ he)).2 (by simp [Finset.insert_subset_iff]) (by simp)
  have hta : ({a,t} : Finset ℕ) ∈ K :=
    (K.isRelLowerSet_faces (ht _ _ he)).2 (by simp [Finset.insert_subset_iff]) (by simp)
  obtain ⟨M, hm, hmk, hm'⟩ := expand_edge h hst hsa hta
  have hx : ({s,t,a} : Finset ℕ) ∈ M := by
    apply (hm' _).mpr
    right; right
    ext i
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hfree (z : ℕ) (hz : z ∈ p ++ [b]) : ({s,t,z} : Finset ℕ) ∉ M := by
    intro hu
    rcases (hm' _).mp hu with hK | hl | hl
    · exact hst ((K.isRelLowerSet_faces hK).2 (by simp [Finset.insert_subset_iff]) (by simp))
    all_goals
      have hmz := show z ∈ ({s,t,z} : Finset ℕ) by simp
      rw [hl] at hmz
      have hna := (List.nodup_cons.mp hn).1
      simp at hmz
      grind
  obtain ⟨Y, hY, hYM, htri, hnew, hchain⟩ :=
    sweep (p := p ++ [b]) hm hn hne ha hb (fun x y hi => hmk.le (hs x y hi))
      (fun x y hi => hmk.le (ht x y hi)) hx hfree
  refine ⟨Y, hY, hYM.trans hmk, ?_, hYM.le hx, htri b (by simp), hchain⟩
  intro hu
  rcases hnew _ hu with hM | ⟨x, y, hi, hsub⟩
  · exact hfree b (by simp)
      ((M.isRelLowerSet_faces hM).2 (by simp [Finset.insert_subset_iff]) (by simp))
  exact no_shortcut hn hp ha hb hi hsub

end NeuralCodes.Cells
