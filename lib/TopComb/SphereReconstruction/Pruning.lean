module

public import TopComb.SphereReconstruction.Restrictions

/-!
# A finite reconstruction test on an ordered graph

Given a proposed table of restriction stars, strip each tail using only entries
with strictly larger indices. A row passes the test if it contains the survivors,
has at most the required degree everywhere and admits descent to its root. A table
that passes the test determines all stars in any system shelled by the order.

For a system satisfying the pruning condition in §5 of arXiv:2401.04220 the row
of each restriction star is recovered after at most as many rounds as there are
facets. In particular the test has a solution in this case.
-/

@[expose] public section

open Set

namespace TopComb.SphereReconstruction

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (r : V → ℕ) (F : V → Finset V) (t : V)

/-- Simultaneously remove vertices covered together with their remaining neighbors
by a later row. The initial set consists of the whole tail. -/
def strip : ℕ → Finset V
  | 0 => Finset.univ.filter fun v => r t ≤ r v
  | n + 1 =>
    let W := strip n
    W.filter fun v => ∀ j, r t < r j → v ∈ F j → ∃ w ∈ W, G.Adj v w ∧ w ∉ F j

/-- Intrinsic checks on the ordered graph and a table of finite sets. -/
def Verified : Prop :=
  ∀ t, strip G r F t (Fintype.card V) ⊆ F t ∧
    ∀ v ∈ F t, ((F t).filter (G.Adj v)).card ≤
      (Finset.univ.filter fun w => G.Adj t w ∧ r t < r w).card ∧
        (v ≠ t → ∃ w ∈ F t, G.Adj v w ∧ r w < r v)

instance : Decidable (Verified G r F) := by unfold Verified; infer_instance

variable {G r F t} {𝒮 𝒯 : Set (Set V)} {H : Set V}

theorem strip_succ {n : ℕ} : strip G r F t (n + 1) ⊆ strip G r F t n := by
  rw [strip]
  exact Finset.filter_subset _ _

theorem strip_tail {n : ℕ} {v : V} (h : v ∈ strip G r F t n) : r t ≤ r v := by
  induction n with
  | zero => rw [strip] at h; exact (Finset.mem_filter.mp h).2
  | succ n ih => exact ih (strip_succ h)

/-- A correct row survives each stripping round if the later rows are correct. -/
theorem Restriction.subset_strip (h : Restriction G r t H)
    (a : IsStarSystem G 𝒮) (hs : Shells G 𝒮 r) (hH : H ∈ 𝒮)
    (hF : ∀ j, r t < r j → (F j : Set V) ∈ 𝒮 ∧ Restriction G r j (F j)) (n : ℕ) :
    H ⊆ ↑(strip G r F t n) := by
  induction n with
  | zero =>
    intro x hx
    simp [strip, h.le hs hH x hx]
  | succ n ih =>
    intro v hv
    rw [strip]
    refine Finset.mem_filter.mpr ⟨ih hv, fun j hj hvj => ?_⟩
    obtain ⟨hJ, hres⟩ := hF j hj
    by_contra! hn
    apply hj.not_ge
    exact hres.le hs hJ t (a.mono _ hH _ hJ v ⟨hv, hvj⟩
      (fun w hw => hn w (ih hw.2) hw.1) h.1)


theorem Verified.correct (hc : Verified G r F) (a : IsStarSystem G 𝒮)
    (hs : Shells G 𝒮 r) (t : V) :
    (F t : Set V) ∈ 𝒮 ∧ Restriction G r t (F t) := by
  induction t using WellFounded.induction (measure fun v => Finset.univ.sup r - r v).wf with
  | h t ih =>
    have hF : ∀ j, r t < r j → (F j : Set V) ∈ 𝒮 ∧ Restriction G r j (F j) := by
      intro j hj
      apply ih
      change Finset.univ.sup r - r j < Finset.univ.sup r - r t
      have hle : r j ≤ Finset.univ.sup r := Finset.le_sup (Finset.mem_univ j)
      omega
    obtain ⟨H, hH, h⟩ := a.exists_restriction r t
    have hsub : H ⊆ ↑(F t) := fun _ hx =>
      (hc t).1 (h.subset_strip a hs hH hF (Fintype.card V) hx)
    have hclose (v) (hv : v ∈ H) : G.neighborSet v ∩ (F t : Set V) ⊆ H := by
      have he : G.neighborSet v ∩ H = G.neighborSet v ∩ (F t : Set V) := by
        apply eq_of_subset_of_ncard_le (inter_subset_inter_right _ hsub)
        rw [a.regular _ hH v hv t h.1, h.2]
        have hleft : ↑((F t).filter (G.Adj v)) = G.neighborSet v ∩ (F t : Set V) := by
          ext w
          simp [SimpleGraph.mem_neighborSet, and_comm]
        have hright : ↑(Finset.univ.filter fun w => G.Adj t w ∧ r t < r w) =
            {w | G.Adj t w ∧ r t < r w} := by ext w; simp
        rw [← hleft, ← hright, Set.ncard_coe_finset, Set.ncard_coe_finset]
        exact ((hc t).2 v (hsub hv)).1
      exact he.symm.trans_subset inter_subset_right
    have hrev : (F t : Set V) ⊆ H := by
      intro v
      induction v using WellFounded.induction (measure r).wf with
      | h v ih' =>
        intro hv
        by_cases he : v = t
        · exact he.symm ▸ h.1
        obtain ⟨w, hw, hadj, hlt⟩ := ((hc t).2 v hv).2 he
        exact hclose w (ih' w hlt hw) ⟨hadj.symm, hv⟩
    rw [hrev.antisymm hsub]
    exact ⟨hH, h⟩

/-- No assumptions about deleting facets of a ball are needed when the table verifies. -/
theorem Verified.unique (hc : Verified G r F) (a : IsStarSystem G 𝒮)
    (b : IsStarSystem G 𝒯) (hs : Shells G 𝒮 r) {q : V → ℕ} (ht : Shells G 𝒯 q) : 𝒮 = 𝒯 := by
  have ht' := hs.transfer a b ht
  apply a.eq_of_restrictions b hs ht'
  intro t _ H hH h K hK k
  obtain ⟨ha, hfa⟩ := hc.correct a hs t
  obtain ⟨hb, hfb⟩ := hc.correct b ht' t
  exact (a.eq_of_frame hH ha ⟨h.1, hfa.1⟩ (h.2.trans hfa.2.symm)).trans
    (b.eq_of_frame hb hK ⟨hfb.1, k.1⟩ (hfb.2.trans k.2.symm))


/-- Under the deletion hypothesis any nonterminal round discards a vertex. -/
theorem Prunable.strip_eq (hp : Prunable G 𝒮 r) (a : IsStarSystem G 𝒮)
    (hs : Shells G 𝒮 r) (hF : ∀ j, (F j : Set V) ∈ 𝒮 ∧ Restriction G r j (F j)) (t : V) :
    strip G r F t (Fintype.card V) = F t := by
  have hrow := hF t
  have hincl (n : ℕ) := hrow.2.subset_strip a hs hrow.1 (fun j _ => hF j) n
  have hdrop (n : ℕ) (hne : strip G r F t n ≠ F t) :
      (strip G r F t (n + 1)).card < (strip G r F t n).card := by
    have hss : (F t : Set V) ⊂ ↑(strip G r F t n) := by
      exact ⟨hincl n, fun he => hne (Finset.coe_injective (he.antisymm (hincl n)))⟩
    obtain ⟨v, hv, U, hU, hafter, hu, hN⟩ :=
      hp t _ hrow.1 hrow.2 _ hss (fun _ hx => strip_tail hx)
    obtain ⟨j, hj, hjm⟩ := U.toFinite.exists_minimalFor r _ ⟨_, hu⟩
    have hsub := (hF j).2.subset hs a (hF j).1 hU hj
      (fun x hx => (le_total (r j) (r x)).elim id (hjm hx))
    refine Finset.card_lt_card ⟨strip_succ, fun hback => ?_⟩
    have hv' := hback hv
    rw [strip] at hv'
    obtain ⟨w, hw, hvw, hw'⟩ := (Finset.mem_filter.mp hv').2 j (hafter j hj) (hsub hu)
    exact hw' (hsub (hN ⟨hvw, hw⟩))
  have hsize (n : ℕ) (hn : strip G r F t n ≠ F t) :
      (strip G r F t n).card + n ≤ Fintype.card V := by
    induction n with
    | zero => exact Finset.card_le_univ _
    | succ n ih =>
      have hprev : strip G r F t n ≠ F t := fun he =>
        hn (Finset.Subset.antisymm (he ▸ strip_succ) (hincl _))
      have := hdrop n hprev
      have := ih hprev
      omega
  by_contra hn
  have := hsize _ hn
  have := hdrop _ hn
  omega

theorem Prunable.exists_verified (hp : Prunable G 𝒮 r) (a : IsStarSystem G 𝒮)
    (hs : Shells G 𝒮 r) : ∃ F, Verified G r F := by
  choose H hH h using a.exists_restriction r
  let T (t : V) := (H t).toFinite.toFinset
  have hT (t) : (T t : Set V) ∈ 𝒮 ∧ Restriction G r t (T t) := by
    simpa [T] using And.intro (hH t) (h t)
  refine ⟨T, fun t => ⟨(hp.strip_eq a hs hT t).subset, ?_⟩⟩
  intro v hv
  obtain ⟨hU, hu⟩ := hT t
  constructor
  · have he := a.regular _ hU v hv t hu.1
    rw [hu.2] at he
    have hleft : ↑((T t).filter (G.Adj v)) = G.neighborSet v ∩ (T t : Set V) := by
      ext w
      simp [SimpleGraph.mem_neighborSet, and_comm]
    have hright : ↑(Finset.univ.filter fun w => G.Adj t w ∧ r t < r w) =
        {w | G.Adj t w ∧ r t < r w} := by ext w; simp
    rw [← hleft, ← hright, Set.ncard_coe_finset, Set.ncard_coe_finset] at he
    exact he.le
  · intro hne
    exact hs.2 _ hU v hv t hu.1 ((hu.le hs hU _ hv).lt_of_ne (hs.1.ne hne.symm))

end TopComb.SphereReconstruction
