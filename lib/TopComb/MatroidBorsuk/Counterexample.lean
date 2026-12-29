module

public import TopComb.MatroidBorsuk.Star
public import TopComb.MatroidBorsuk.Intersecting
public import TopComb.MatroidBorsuk.Geometry

/-! # The missing coloop condition and the strong basis intersection property -/

@[expose] public section

namespace TopComb.MatroidBorsuk

open Set Matroid
open scoped Classical

variable {α : Type*} [Fintype α] {C : Set α}

theorem star_intersecting_dual (h : Cᶜ.Nonempty) (hn : 3 ≤ Cᶜ.ncard) :
    Intersecting (star C h)✶ := by
  intro A B
  obtain ⟨A,rfl⟩ := (complement _).surjective A
  obtain ⟨B,rfl⟩ := (complement _).surjective B
  obtain ⟨x,_,ha⟩ := star_basis.mp A.property
  obtain ⟨y,_,hb⟩ := star_basis.mp B.property
  have hn' : ¬ Cᶜ ⊆ ({x,y} : Set α) := by
    intro hs
    have hle := ncard_le_ncard hs
    rcases eq_or_ne x y with rfl | hxy
    · rw [Set.insert_eq_of_mem (mem_singleton x), ncard_singleton] at hle
      omega
    · rw [ncard_pair hxy] at hle
      omega
  obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp hn'
  have hzC : z ∉ C := hz
  change (univ \ A.val ∩ (univ \ B.val)).Nonempty
  refine ⟨z,?_,?_⟩
  · exact ⟨mem_univ _,by rw [ha]; exact fun hm => hz' (Or.inl (hm.resolve_right hzC))⟩
  · exact ⟨mem_univ _,by rw [hb]; exact fun hm => hz' (Or.inr (hm.resolve_right hzC))⟩

/-- At each fixed rank at least two, `U(r-1,r-1) ⊕ U(1,N)` has Borsuk
number `N`. Every base contains the same `r-1` coloops. -/
theorem star_family {r N : ℕ} (hr : 2 ≤ r) (hn : 2 ≤ N) :
    ∃ M : Matroid (Fin (r-1+N)), rank M = r ∧ Nontrivial (Bases M) ∧
      Intersecting M ∧ (∃ e, M.IsColoop e) ∧ number M = N ∧
      (3 ≤ N → Intersecting M✶) := by
  obtain ⟨C,_,hc⟩ := Set.exists_subset_card_eq
    (show r-1 ≤ (univ : Set (Fin (r-1+N))).ncard by simp)
  have hcc : Cᶜ.ncard = N := by
    have := ncard_add_ncard_compl C
    rw [hc,Nat.card_fin] at this
    omega
  have hne : Cᶜ.Nonempty := (ncard_pos (toFinite _)).mp (by omega)
  obtain ⟨e,he⟩ := (ncard_pos (toFinite C)).mp (by omega)
  have hm (B) (hb : (star C hne).IsBase B) : e ∈ B := by
    obtain ⟨x,_,rfl⟩ := star_basis.mp hb
    exact Or.inr he
  refine ⟨star C hne,?_,star_nontrivial hne (by omega),
    fun A B => ⟨e,hm _ A.property,hm _ B.property⟩,
    ⟨e,isColoop_iff_forall_mem_isBase.mpr fun _ hb => hm _ hb⟩,
    ?_,fun _ => star_intersecting_dual hne (by omega)⟩
  · rw [star_rank,hc]
    omega
  · rw [star_number hne (by omega),hcc]

/-- Without the no-coloop condition the bound of Theorem 1.3 does not hold: a matroid of rank two
with seventeen bases. -/
theorem counterexample :
    ∃ M : Matroid (Fin 18), rank M = 2 ∧ Nontrivial (Bases M) ∧ Intersecting M ∧
      (∃ e, M.IsColoop e) ∧ number M = 17 ∧
      ((2^(rank M-2) * (rank M+2)^2 : ℕ) : ℕ∞) < number M := by
  obtain ⟨M,hr,hb,hi,hc,hn,_⟩ := star_family (r := 2) (N := 17) (by decide) (by decide)
  refine ⟨M,hr,hb,hi,hc,?_,?_⟩
  · exact hn
  · rw [hr,hn,Nat.cast_lt]
    decide

/-- Disjoint bases and disjoint cobases are both unnecessary for the Borsuk
property. The family has unbounded Borsuk number. -/
theorem strong_family {N : ℕ} (hn : 3 ≤ N) :
    ∃ M : Matroid (Fin (1+N)), Nontrivial (Bases M) ∧ Intersecting M ∧ Intersecting M✶ ∧
      HasProperty M ∧ number M = N := by
  obtain ⟨M,hr,hb,hi,_,he,hd⟩ := star_family (r := 2) (N := N) (by decide) (by omega)
  exact ⟨M,hb,hi,hd hn,small_rank hb hr.le,he⟩

end TopComb.MatroidBorsuk
