module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Sequence
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Triangulated disks with identified boundary edges

A closed walk labels the boundary of a triangulated polygon. A ring of private vertices separates
the boundary from the center. If an edge of the walk occurs at least twice, it cannot be free
while all the triangles are present. This restricts the first elementary collapse that meets the
disk to designated edges of the walk.
-/

@[expose] public section

open PreAbstractSimplicialComplex Finset

namespace NeuralCodes.SAT

variable {V : Type*} {n : ℕ} [NeZero n] (w z : Fin n → V) (o : V)

/-- A ring disjoint from the boundary walk and a center outside both. -/
structure DiskData : Prop where
  size : 3 ≤ n
  adj : ∀ i, w i ≠ w (i + 1)
  inj : Function.Injective z
  sep : ∀ i j, z i ≠ w j
  oz : ∀ i, o ≠ z i
  ow : ∀ i, o ≠ w i

variable [DecidableEq V]

/-- One step of the boundary walk. -/
def dEdge (i : Fin n) : Finset V := {w i, w (i + 1)}

/-- The outer triangle over a step of the walk. -/
def dA (i : Fin n) : Finset V := {w i, w (i + 1), z i}

/-- The triangle between an outer triangle and the ring. -/
def dB (i : Fin n) : Finset V := {z i, w (i + 1), z (i + 1)}

/-- The triangle from the ring to the center. -/
def dC (i : Fin n) : Finset V := {z i, z (i + 1), o}

/-- A triangulated polygon with boundary vertices identified according to the walk. -/
def disk : PreAbstractSimplicialComplex V :=
  ⨆ i, simplex (dA w z i) ⊔ simplex (dB w z i) ⊔ simplex (dC z o i)

variable {w z o}

section
omit [DecidableEq V]

theorem DiskData.inc (h : DiskData w z o) (i : Fin n) : i ≠ i + 1 :=
  fun e => h.adj i (congrArg w e)

theorem DiskData.inc₂ (h : DiskData w z o) (i : Fin n) : i ≠ i + 1 + 1 := by
  have hn := h.size
  intro e
  have h0 : (0 : Fin n) = 1 + 1 := by
    apply add_left_cancel (a := i)
    rw [add_zero, ← add_assoc, ← e]
  have hv := congrArg Fin.val h0
  rw [Fin.val_zero, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega),
    Nat.mod_eq_of_lt (show 1 + 1 < n by omega)] at hv
  omega

theorem DiskData.zinc (h : DiskData w z o) (i : Fin n) : z i ≠ z (i + 1) :=
  fun e => h.inc i (h.inj e)

theorem mem_sup' {K L : PreAbstractSimplicialComplex V} {σ : Finset V} :
    σ ∈ K ⊔ L ↔ σ ∈ K ∨ σ ∈ L := Iff.rfl

theorem mem_iSup' {ι : Sort*} {f : ι → PreAbstractSimplicialComplex V} {σ : Finset V} :
    σ ∈ ⨆ i, f i ↔ ∃ i, σ ∈ f i := by
  change σ ∈ (⋃ K ∈ Set.range f, K.faces) ↔ _
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, ht⟩
    exact ⟨i, ht⟩
  · rintro ⟨i, ht⟩
    exact ⟨_, ⟨i, rfl⟩, ht⟩

end

theorem mem_disk {σ : Finset V} :
    σ ∈ disk w z o ↔ ∃ i, (σ ∈ simplex (dA w z i) ∨ σ ∈ simplex (dB w z i)) ∨
      σ ∈ simplex (dC z o i) := by
  simp only [disk, mem_iSup', mem_sup']

theorem dA_mem_disk (i : Fin n) : dA w z i ∈ disk w z o :=
  mem_disk.mpr ⟨i, Or.inl <| Or.inl <| mem_simplex.mpr ⟨insert_nonempty _ _, Subset.rfl⟩⟩

theorem dB_mem_disk (i : Fin n) : dB w z i ∈ disk w z o :=
  mem_disk.mpr ⟨i, Or.inl <| Or.inr <| mem_simplex.mpr ⟨insert_nonempty _ _, Subset.rfl⟩⟩

theorem dC_mem_disk (i : Fin n) : dC z o i ∈ disk w z o :=
  mem_disk.mpr ⟨i, Or.inr <| mem_simplex.mpr ⟨insert_nonempty _ _, Subset.rfl⟩⟩

theorem dEdge_mem_disk (i : Fin n) : dEdge w i ∈ disk w z o := by
  apply mem_disk.mpr
  exact ⟨i, Or.inl <| Or.inl <| mem_simplex.mpr
    ⟨insert_nonempty _ _, by simp [dEdge, dA, insert_subset_iff]⟩⟩

theorem DiskData.card_dA (h : DiskData w z o) (i : Fin n) : (dA w z i).card = 3 := by
  simp [dA, h.adj, (h.sep _ _).symm, card_insert_of_notMem]

theorem DiskData.card_dB (h : DiskData w z o) (i : Fin n) : (dB w z i).card = 3 := by
  simp [dB, h.sep, h.zinc, (h.sep _ _).symm, card_insert_of_notMem]

theorem DiskData.card_dC (h : DiskData w z o) (i : Fin n) : (dC z o i).card = 3 := by
  simp [dC, h.zinc, (h.oz _).symm, card_insert_of_notMem]

variable {K L D : PreAbstractSimplicialComplex V} {P : Set (Finset V)}

private def Covered (D : PreAbstractSimplicialComplex V) (P : Set (Finset V))
    (t e : Finset V) : Prop :=
  e ∈ P ∨ ∃ s ∈ D, e ⊆ s ∧ ¬s ⊆ t

omit [DecidableEq V] in
private theorem covered_of_mem {t e s : Finset V} (hs : s ∈ D) (he : e ⊆ s)
    (a : V) (ha : a ∈ s) (ht : a ∉ t) : Covered D P t e :=
  Or.inr ⟨s, hs, he, fun h => ht (h ha)⟩

private theorem triangle_step {a b c : V}
    (hc : ElementaryCollapsesTo K L) (hK : D ≤ K)
    (hmax : ∀ t ∈ D, t.card = 3 → ∀ s ∈ K, t ⊆ s → s = t)
    (ht : {a, b, c} ∈ D) (htc : ({a, b, c} : Finset V).card = 3)
    (hbc : Covered D P {a, b, c} {b, c})
    (hac : Covered D P {a, b, c} {a, c})
    (hab : Covered D P {a, b, c} {a, b})
    (hl : {a, b, c} ∉ L) :
    ∃ e ∈ P, e ∈ D ∧ e ∉ L := by
  obtain ⟨σ, τ, hp, -, hm⟩ := hc.exists_pair
  have htτ : τ = {a, b, c} := by
    by_contra h
    apply hl
    refine (hm _).mpr ⟨hK ht, ?_, Ne.symm h⟩
    intro e
    apply h
    exact hmax _ ht htc τ hp.upper_mem (e.symm ▸ hp.lower_ssubset_upper.subset)
  subst τ
  have hs := hp.lower_ssubset_upper
  have hstep (e : Finset V) (he : Covered D P {a, b, c} e) (hσ : σ ⊆ e)
      (he' : e ⊆ {a, b, c}) : ∃ e ∈ P, e ∈ D ∧ e ∉ L := by
    rcases he with he | ⟨s, hd, he, hn⟩
    · have hed := (D.isRelLowerSet_faces ht).2 he'
        ((K.isRelLowerSet_faces hp.lower_mem).1.mono hσ)
      refine ⟨e, he, hed, fun h => ?_⟩
      exact ((mem_deletion_of_isFreePair K hp).mpr ((hm _).mp h)).2 hσ
    · rcases hp.eq_lower_or_eq_upper (hK hd) (hσ.trans he) with rfl | rfl
      · exact (hn hs.subset).elim
      · exact (hn Subset.rfl).elim
  obtain ⟨v, hv, hvσ⟩ := exists_of_ssubset hs
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · refine hstep _ hbc ?_ (by simp)
    intro u hu
    exact (mem_insert.mp (hs.subset hu)).resolve_left (fun e => hvσ (e ▸ hu))
  · refine hstep _ hac ?_ (by simp [insert_subset_iff])
    intro u hu
    have h := hs.subset hu
    simp only [mem_insert, mem_singleton] at h ⊢
    exact h.imp_right fun h' => h'.resolve_left (fun e => hvσ (e ▸ hu))
  · refine hstep _ hab ?_ (by simp [insert_subset_iff])
    intro u hu
    have h := hs.subset hu
    simp only [mem_insert, mem_singleton] at h ⊢
    exact h.imp_right fun h' => h'.resolve_right (fun e => hvσ (e ▸ hu))

/-- For the collapse problem in Lemma 5.17 of arXiv:1803.11516, a step that first
removes a face of the disk removes a designated edge of the boundary walk. Every edge
outside the designated set must be traversed at least twice. -/
theorem DiskData.lost_port (h : DiskData w z o)
    (hP : ∀ i, dEdge w i ∈ P ∨ ∃ j, i ≠ j ∧ dEdge w i = dEdge w j)
    (hmax : ∀ t ∈ disk w z o, t.card = 3 → ∀ s ∈ K, t ⊆ s → s = t)
    (hK : disk w z o ≤ K) (hc : ElementaryCollapsesTo K L) (hL : ¬disk w z o ≤ L) :
    ∃ e ∈ P, e ∈ disk w z o ∧ e ∉ L := by
  by_contra hn
  apply hL
  apply iSup_le
  intro i
  have hp := h.zinc (i - 1)
  have hpp := h.inj.ne (h.inc₂ (i - 1))
  rw [sub_add_cancel] at hp hpp
  refine sup_le (sup_le (simplex_le_iff.mpr fun _ => ?_)
    (simplex_le_iff.mpr fun _ => ?_)) (simplex_le_iff.mpr fun _ => ?_)
  · by_contra hl
    apply hn
    refine triangle_step hc hK hmax (dA_mem_disk i) (h.card_dA i) ?_ ?_ ?_ hl
    · refine covered_of_mem (dB_mem_disk i) ?_ (z (i + 1)) ?_ ?_
      · simp [dB, insert_subset_iff]
      · simp [dB]
      · simp [h.sep, (h.zinc i).symm]
    · refine covered_of_mem (dB_mem_disk (i - 1)) ?_ (z (i - 1)) ?_ ?_
      · simp [dB]
      · simp [dB]
      · simp [h.sep, hp]
    · rcases hP i with he | ⟨j, hij, he⟩
      · exact Or.inl he
      refine covered_of_mem (dA_mem_disk j) ?_ (z j) ?_ ?_
      · change dEdge w i ⊆ _
        rw [he]
        simp [dEdge, dA, insert_subset_iff]
      · simp [dA]
      · simp [h.sep, h.inj.ne hij.symm]
  · by_contra hl
    apply hn
    refine triangle_step hc hK hmax (dB_mem_disk i) (h.card_dB i) ?_ ?_ ?_ hl
    · refine covered_of_mem (dA_mem_disk (i + 1)) ?_ (w (i + 1 + 1)) ?_ ?_
      · simp [dA, insert_subset_iff]
      · simp [dA]
      · simp [(h.sep _ _).symm, (h.adj (i + 1)).symm]
    · refine covered_of_mem (dC_mem_disk i) ?_ o ?_ ?_
      · simp [dC, insert_subset_iff]
      · simp [dC]
      · simp [h.oz, h.ow]
    · refine covered_of_mem (dA_mem_disk i) ?_ (w i) ?_ ?_
      · simp [dA, insert_subset_iff]
      · simp [dA]
      · simp [(h.sep _ _).symm, h.adj]
  · by_contra hl
    apply hn
    refine triangle_step hc hK hmax (dC_mem_disk i) (h.card_dC i) ?_ ?_ ?_ hl
    · refine covered_of_mem (dC_mem_disk (i + 1)) ?_ (z (i + 1 + 1)) ?_ ?_
      · simp [dC, insert_subset_iff]
      · simp [dC]
      · simp [(h.oz _).symm, (h.zinc (i + 1)).symm, h.inj.ne (h.inc₂ i).symm]
    · refine covered_of_mem (dC_mem_disk (i - 1)) ?_ (z (i - 1)) ?_ ?_
      · simp [dC]
      · simp [dC]
      · simp [(h.oz _).symm, hp, hpp]
    · refine covered_of_mem (dB_mem_disk i) ?_ (w (i + 1)) ?_ ?_
      · simp [dB, insert_subset_iff]
      · simp [dB]
      · simp [(h.sep _ _).symm, (h.ow _).symm]

/-- In a collapse sequence the first missing disk face forces a missing port. -/
theorem DiskData.lost_port_of_collapses (h : DiskData w z o)
    (hP : ∀ i, dEdge w i ∈ P ∨ ∃ j, i ≠ j ∧ dEdge w i = dEdge w j)
    (hmax : ∀ t ∈ disk w z o, t.card = 3 → ∀ s ∈ K, t ⊆ s → s = t)
    (hK : disk w z o ≤ K) (hc : CollapsesTo K L) (hL : ¬disk w z o ≤ L) :
    ∃ e ∈ P, e ∈ disk w z o ∧ e ∉ L := by
  induction hc using CollapsesTo.trans_induction_on with
  | refl => exact (hL hK).elim
  | single hc => exact h.lost_port hP hmax hK hc hL
  | @trans K M L h₁ h₂ ih₁ ih₂ =>
    by_cases hM : disk w z o ≤ M
    · exact ih₂ (fun t ht hc s hs => hmax t ht hc s (h₁.le hs)) hM hL
    · obtain ⟨e, he, hd, hm⟩ := ih₁ hmax hK hM
      exact ⟨e, he, hd, fun hl => hm (h₂.le hl)⟩

theorem DiskData.triangle_of_mem (h : DiskData w z o) {σ : Finset V}
    (hσ : σ ∈ disk w z o) : ∃ t ∈ disk w z o, t.card = 3 ∧ σ ⊆ t := by
  obtain ⟨i, (ha | hb) | hc⟩ := mem_disk.mp hσ
  · exact ⟨_, dA_mem_disk i, h.card_dA i, (mem_simplex.mp ha).2⟩
  · exact ⟨_, dB_mem_disk i, h.card_dB i, (mem_simplex.mp hb).2⟩
  · exact ⟨_, dC_mem_disk i, h.card_dC i, (mem_simplex.mp hc).2⟩

/-- Just before the first loss of a disk face, the chosen port has no cofaces outside
the disk. This can force other disks attached along that port to lose faces earlier. -/
theorem DiskData.first_loss (h : DiskData w z o)
    (hP : ∀ i, dEdge w i ∈ P ∨ ∃ j, i ≠ j ∧ dEdge w i = dEdge w j)
    (hmax : ∀ t ∈ disk w z o, t.card = 3 → ∀ s ∈ K, t ⊆ s → s = t)
    (hK : disk w z o ≤ K) (hc : CollapsesTo K L) (hL : ¬disk w z o ≤ L) :
    ∃ M, CollapsesTo K M ∧ disk w z o ≤ M ∧
      ∃ e ∈ P, e ∈ disk w z o ∧ ∀ s ∈ M, e ⊆ s → s ∈ disk w z o := by
  induction hc using CollapsesTo.trans_induction_on with
  | refl => exact (hL hK).elim
  | @single K L hc =>
    obtain ⟨e, he, hd, hn⟩ := h.lost_port hP hmax hK hc hL
    refine ⟨K, CollapsesTo.refl K, hK, e, he, hd, ?_⟩
    obtain ⟨σ, τ, hp, -, hm⟩ := hc.exists_pair
    have hσ : σ ⊆ e := by
      by_contra hs
      exact hn ((hm _).mpr ((mem_deletion_of_isFreePair K hp).mp ⟨hK hd, hs⟩))
    obtain ⟨t, ht, htc, het⟩ := h.triangle_of_mem hd
    have hτ : t = τ := by
      apply (hp.eq_lower_or_eq_upper (hK ht) (hσ.trans het)).resolve_left
      intro eq
      subst t
      exact hp.lower_ssubset_upper.ne
        (hmax σ ht htc τ hp.upper_mem hp.lower_ssubset_upper.subset).symm
    subst τ
    intro s hs hes
    rcases hp.eq_lower_or_eq_upper hs (hσ.trans hes) with rfl | rfl
    · exact (disk w z o |>.isRelLowerSet_faces hd).2 hσ (K.isRelLowerSet_faces hs).1
    · exact ht
  | @trans K M L h₁ _ ih₁ ih₂ =>
    by_cases hM : disk w z o ≤ M
    · obtain ⟨S, hs, ht⟩ := ih₂ (fun t ht hc s hs => hmax t ht hc s (h₁.le hs)) hM hL
      exact ⟨S, h₁.trans hs, ht⟩
    · exact ih₁ hmax hK hM

end NeuralCodes.SAT
