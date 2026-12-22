module

public import NeuralCodes.LinkCertificate

/-!
# Detecting faces and link faces in a sparse incidence table

Every subset of a codeword is selected by a mask with as many places as there are
ones in the word. The sparsity bound permits fixed-length masks. For a face of a
link, one word must contain both the linking face and the proposed link face.
-/

@[expose] public section

namespace NeuralCodes.LinkCert

open OrderCert PreAbstractSimplicialComplex

variable {m k : ℕ} {C : Code m} {w : Tape} {c : ProofTape}

theorem true_mem_vec (σ : Finset (Fin m)) : true ∈ vec σ ↔ σ.Nonempty := by
  rw [← List.count_pos_iff, count_vec, Finset.card_pos]

theorem present_iff (he : Encodes C w) (s : List Bool) (hs : true ∈ s) :
    present (pack w c) s ↔ ∃ σ ∈ C, vec σ = s :=
  inputRow_iff_nonempty he c s (List.ne_nil_of_mem hs)

private theorem subBits_length {s t : List Bool} (h : subBits s t) : s.length = t.length := by
  induction s generalizing t with
  | nil => cases t <;> simp_all [subBits]
  | cons _ s ih =>
    cases t with
    | nil => contradiction
    | cons _ t => exact congrArg Nat.succ (ih h.2)

private theorem subBits_true {s t : List Bool} (h : subBits s t) (hs : true ∈ s) :
    true ∈ t := by
  induction s generalizing t with
  | nil => contradiction
  | cons a s ih =>
    cases t with
    | nil => contradiction
    | cons b t =>
      rcases List.mem_cons.mp hs with ha | ht
      · exact List.mem_cons.mpr (.inl (h.1 ha.symm).symm)
      exact List.mem_cons_of_mem _ (ih h.2 ht)

private theorem exists_vec (s : List Bool) (hl : s.length = m) :
    ∃ σ : Finset (Fin m), vec σ = s := by
  subst m
  refine ⟨Finset.univ.filter fun i => s.get i = true, ?_⟩
  simp [vec]

private theorem select_sub (b s : List Bool) : subBits (select b s) s := by
  induction s generalizing b with
  | nil => trivial
  | cons a s ih =>
    cases a
    · exact ⟨by simp, ih b⟩
    · exact ⟨fun _ => rfl, ih b.tail⟩

private theorem sub_select {s t : List Bool} (hs : subBits s t) (hk : t.count true ≤ k) :
    ∃ b : Fin k → Bool, select (List.ofFn b) t = s := by
  induction t generalizing s k with
  | nil =>
    cases s with
    | nil => exact ⟨fun _ => false, rfl⟩
    | cons => contradiction
  | cons a t ih =>
    cases s with
    | nil => contradiction
    | cons d s =>
      cases a
      · have hd : d = false := by
          cases d
          · rfl
          · exact Bool.noConfusion (hs.1 rfl)
        obtain ⟨b, hb⟩ := ih hs.2 (k := k) (by simpa using hk)
        exact ⟨b, by rw [select, hb, hd]⟩
      · rw [List.count_cons_self] at hk
        cases k with
        | zero => omega
        | succ k =>
          obtain ⟨b, hb⟩ := ih hs.2 (k := k) (by omega)
          exact ⟨Fin.cons d b, by rw [List.ofFn_cons, select]; simp [hb]⟩

private theorem apart_ofFn (f g : Fin m → Bool) :
    apart (List.ofFn f) (List.ofFn g) ↔ ∀ i, f i = true → g i = false := by
  induction m with
  | zero => simp [apart]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, apart, ih, Fin.forall_fin_succ]

theorem apart_vec (σ ρ : Finset (Fin m)) :
    apart (vec σ) (vec ρ) ↔ Disjoint ρ σ := by
  simp [vec, apart_ofFn, Finset.disjoint_right]

/-- The masks recover precisely the nonempty faces, even for codes with the empty word. -/
theorem face_iff (he : Encodes C w) (hk : C.IsSparse k) (s : List Bool) :
    Face k (pack w c) s ↔ ∃ σ ∈ C.complex, vec σ = s := by
  constructor
  · rintro ⟨hs, t, ht, b, rfl⟩
    have hsub := select_sub (List.ofFn b) t
    obtain ⟨τ, hτ, rfl⟩ := (present_iff he t (subBits_true hsub hs)).mp ht
    obtain ⟨σ, hσ⟩ := exists_vec (m := m) _ ((subBits_length hsub).trans (by simp [vec]))
    rw [← hσ] at hs hsub
    exact ⟨σ, Code.mem_complex.mpr ⟨(true_mem_vec σ).mp hs, τ, hτ,
      (subBits_vec σ τ).mp hsub⟩, hσ⟩
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨hn, τ, hτ, hsub⟩ := Code.mem_complex.mp hσ
    have hs := (true_mem_vec σ).mpr hn
    have ht := (subBits_vec σ τ).mpr hsub
    exact ⟨hs, vec τ, (present_iff he _ (subBits_true ht hs)).mpr ⟨τ, hτ, rfl⟩,
      sub_select ht (by rw [count_vec]; exact hk τ hτ)⟩

/-- Two disjoint faces form a link incidence if their union is in a common input row. -/
theorem fits_iff (he : Encodes C w) {σ : Finset (Fin m)} (hσ : σ ∈ C.complex)
    (r : List Bool) :
    Fits (pack w c) (vec σ) r ↔ ∃ ρ ∈ link C.complex σ, vec ρ = r := by
  have hs := (true_mem_vec σ).mpr (Code.mem_complex.mp hσ).1
  constructor
  · rintro ⟨hr, ha, l, hl, h₁, h₂⟩
    obtain ⟨τ, hτ, rfl⟩ := (present_iff he l (subBits_true h₁ hs)).mp hl
    obtain ⟨ρ, rfl⟩ := exists_vec (m := m) r ((subBits_length h₂).trans (by simp [vec]))
    have hn := (true_mem_vec ρ).mp hr
    have hρ := (subBits_vec ρ τ).mp h₂
    exact ⟨ρ, mem_link.mpr ⟨Code.mem_complex.mpr ⟨hn, τ, hτ, hρ⟩, (apart_vec σ ρ).mp ha,
      Code.mem_complex.mpr ⟨hn.mono Finset.subset_union_left, τ, hτ,
        Finset.union_subset hρ ((subBits_vec σ τ).mp h₁)⟩⟩, rfl⟩
  · rintro ⟨ρ, hρ, rfl⟩
    obtain ⟨hr, ha, hu⟩ := mem_link.mp hρ
    obtain ⟨-, τ, hτ, hsub⟩ := Code.mem_complex.mp hu
    have ht := (subBits_vec σ τ).mpr (Finset.subset_union_right.trans hsub)
    exact ⟨(true_mem_vec ρ).mpr (Code.mem_complex.mp hr).1, (apart_vec σ ρ).mpr ha,
      vec τ, (present_iff he _ (subBits_true ht hs)).mpr ⟨τ, hτ, rfl⟩, ht,
      (subBits_vec ρ τ).mpr (Finset.subset_union_left.trans hsub)⟩

end NeuralCodes.LinkCert
