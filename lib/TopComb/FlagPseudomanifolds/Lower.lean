module

public import TopComb.FlagPseudomanifolds.Monotone
public import TopComb.FlagPseudomanifolds.Spheres
public import TopComb.FlagPseudomanifolds.Connectivity
public import TopComb.FaceRingLocalCohomology.Schenzel

/-! # The binomial lower bound for h-vectors

C. A. Athanasiadis, arXiv:0807.4369.
-/

@[expose] public section
noncomputable section
namespace TopComb.FlagPseudomanifolds

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
open scoped Classical

open TauCeti FaceRingLocalCohomology FaceNumbers DoublyCohenMacaulay
open StellarMoves (mem_deletion_singleton)
variable {ι : Type*} [Fintype ι] [LinearOrder ι] {K L : PreAbstractSimplicialComplex ι}
  {n : ℕ} {k : Type*} [Field k]

private theorem nonedge (h : IsDoublyCohenMacaulay k K n) (hf : K.IsFlag) :
    ∃ v u, {v} ∈ K ∧ {u} ∈ K ∧ {v,u} ∉ K := by
  obtain ⟨s,hs,_⟩ := h.exists_facet
  obtain ⟨v,hv⟩ := (K.isRelLowerSet_faces hs).1
  have hvK := vertex_of_mem hs hv
  obtain ⟨T,hT,hvT,hc⟩ := h.exists_facet_notMem v hvK
  by_contra! hall
  have h' := insert_flag hf hT hvK (fun u hu => hall v u hvK (vertex_of_mem hT hu))
  have := h.card_le _ h'
  rw [card_insert_of_notMem hvT,hc] at this
  omega

private theorem h_star (h : IsDoublyCohenMacaulay k K n)
    {v u : ι} (hv : {v} ∈ K) (hu : {u} ∈ K) (he : {v,u} ∉ K) (i : ℕ) :
    (link K {u}).hNumber n i ≤ (deletion K {v}).hNumber (n+1) i := by
  let L := starComplex K {u}
  obtain ⟨hc,hp,hne⟩ := isCohenMacaulay_starComplex h.isCohenMacaulay.isBuchsbaum
    h.isPure h.ne_bot hu
  have hm : {u} ∈ L := mem_starComplex.mpr ⟨singleton_nonempty _,by simpa using hu⟩
  have hs (s) (hs : s ∈ L) : insert u s ∈ L := by
    apply mem_starComplex.mpr
    exact ⟨insert_nonempty _ _,by simpa [union_comm,← insert_eq] using
      (mem_starComplex.mp hs).2⟩
  have hl : L ≤ deletion K {v} := by
    intro s hs
    obtain ⟨hne,h'⟩ := mem_starComplex.mp hs
    exact mem_deletion_singleton.mpr ⟨down h' subset_union_left hne,fun hv =>
      he (pair_mem h' (mem_union_left _ hv) (by simp))⟩
  have heq : link L {u} = link K {u} := by
    apply SetLike.ext
    intro s
    rw [mem_link,mem_link]
    have h1 (s) (hs : s ∈ L) : s ∈ K :=
      (mem_deletion_singleton.mp (hl hs)).1
    exact ⟨fun h => ⟨h1 _ h.1,h.2.1,h1 _ h.2.2⟩,fun h =>
      ⟨mem_starComplex.mpr ⟨(K.isRelLowerSet_faces h.1).1,h.2.2⟩,h.2.1,
        mem_starComplex.mpr ⟨(K.isRelLowerSet_faces h.2.2).1,
          by rw [union_assoc,union_idempotent]; exact h.2.2⟩⟩⟩
  have hd : deletion K {v} ≠ ⊥ := by
    intro hd
    exact notMem_bot (hd ▸ hl hm)
  rw [← heq,← hNumber_star (Set.toFinite _) (fun _ hs => hp.card_le hs) hm hs]
  exact h_mono hl (h.isCohenMacaulay_deletion v hv) hc (h.isPure_deletion hv) hp hd hne i

/-- Theorem 1.3 for doubly Cohen–Macaulay complexes over a field. -/
theorem lower (h : IsDoublyCohenMacaulay k K n) (hf : K.IsFlag) (i : ℕ) :
    ((n+1).choose i : ℤ) ≤ K.hNumber (n+1) i := by
  induction n generalizing K i with
  | zero =>
    rcases i with _|i
    · simp [hNumber_zero]
    obtain ⟨v,u,hv,hu,he⟩ := nonedge h hf
    rw [h_delete hv]
    have hs := h_star h hv hu he (i+1)
    rw [hNumber_eq_zero_of_lt (by omega : 0 < i+1)] at hs
    cases i with
    | zero => simpa [hNumber_zero] using hs
    | succ i =>
      rw [hNumber_eq_zero_of_lt (by omega : 0 < i+1),Nat.choose_eq_zero_of_lt (by omega)]
      simpa
  | succ n ih =>
    rcases i with _|i
    · simp [hNumber_zero]
    obtain ⟨v,u,hv,hu,he⟩ := nonedge h hf
    rw [h_delete hv,Nat.choose_succ_succ,Nat.cast_add,add_comm]
    exact add_le_add ((ih (h.link_singleton hu) (flag_link hf hu) _).trans (h_star h hv hu he _))
      (ih (h.link_singleton hv) (flag_link hf hv) _)

/-- The homology sphere case in the abstract. -/
theorem sphere_lower (h : IsGorensteinStar k K n) (hf : K.IsFlag) (i : ℕ) :
    ((n+1).choose i : ℤ) ≤ K.hNumber (n+1) i := lower (doubly_sphere h) hf i

end TopComb.FlagPseudomanifolds
