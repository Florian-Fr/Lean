module

public import TopComb.Corridor.Connected

/-! # End caps and intermediate levels in the doubling construction -/

@[expose] public section
noncomputable section
namespace TopComb.Corridor

open Finset

variable {V : Type} [DecidableEq V] {d L : ℕ} {F : ℕ → Finset V} {a b : ℕ → V}

private theorem middle {A : Finset V} {x y} (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) :
    ∃ D : Layer V, D.x ≠ D.y ∧ D.left = A.erase x ∧ D.right = A.erase y ∧
      D.support = A ∧ #D.core + 2 = #A := by
  let Q := (A.erase x).erase y
  let D : Layer V := ⟨Q,y,x,by simp [Q],by simp [Q]⟩
  have ht : D.left = A.erase x := insert_erase (mem_erase.mpr ⟨hne.symm,hy⟩)
  have hu : D.right = A.erase y := by
    change insert x ((A.erase x).erase y) = _
    rw [erase_right_comm]
    exact insert_erase (mem_erase.mpr ⟨hne,hx⟩)
  refine ⟨D,hne.symm,ht,hu,?_,?_⟩
  · change insert y D.right = A
    rw [hu,insert_erase hy]
  · have h₁ := card_erase_add_one hx
    have h₂ := card_erase_add_one (mem_erase.mpr ⟨hne.symm,hy⟩)
    change #((A.erase x).erase y) + 2 = _
    omega

private theorem cap {Q : Finset V} {x} (hx : x ∈ Q) :
    ∃ D : Layer V, D.x = D.y ∧ D.x = x ∧ D.left = Q ∧ D.right = Q ∧
      D.support = Q ∧ #D.core + 2 = #Q + 1 := by
  let D : Layer V := ⟨Q.erase x,x,x,by simp,by simp⟩
  refine ⟨D,rfl,rfl,insert_erase hx,insert_erase hx,?_,?_⟩
  · simp [D,Layer.support,insert_erase hx,hx]
  · exact congrArg (· + 1) (card_erase_add_one hx)

/-- The two terminal ridges are different, even for a one-facet corridor. -/
theorem Gates.ends (g : Gates F L a b) (h : Path F d L) :
    (F 0).erase (a 0) ≠ (F L).erase (b L) := by
  intro he
  have he' := g.left h le_rfl (by rw [he]; exact erase_subset ..)
  subst L
  exact g.ne 0 le_rfl ((F 0).erase_injOn (g.first 0 le_rfl) (g.last 0 le_rfl) he)

/-- The sequence of levels begins and ends with a doubled vertex and
has one intermediate level per facet. -/
theorem assembly (h : Path F d L) (hd : 2 ≤ d) (hv : ∀ v, ∃ i ≤ L, v ∈ F i) :
    ∃ B : ℕ → Layer V, Chain B d (L+2) ∧ ∀ v, ∃ i ≤ L+2, v ∈ (B i).support := by
  classical
  obtain ⟨a,b,g⟩ := h.gates hd
  let R := (F 0).erase (a 0)
  let S := (F L).erase (b L)
  have hR : #R + 1 = d :=
    (card_erase_add_one (g.first 0 (Nat.zero_le _))).trans (h.size 0 (Nat.zero_le _))
  have hS : #S + 1 = d := (card_erase_add_one (g.last L le_rfl)).trans (h.size _ le_rfl)
  have hne : ¬ R ⊆ S := fun hs => g.ends h (eq_of_subset_of_card_le hs (show #S ≤ #R by omega))
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hne
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #S by omega)
  obtain ⟨P,hP,hPx,hPl,hPr,hPs,hPc⟩ := cap hx
  obtain ⟨Q,hQ,hQy,hQl,hQr,hQs,hQc⟩ := cap hy
  have mid (i) (hi : i ≤ L) := middle (g.first _ hi) (g.last _ hi) (g.ne _ hi)
  have : Nonempty (Layer V) := ⟨P⟩
  choose! M hm hl hr hs hc using mid
  let B (j : ℕ) : Layer V :=
    Nat.casesOn (motive := fun _ => Layer V) j P (fun i => if i ≤ L then M i else Q)
  have b₀ : B 0 = P := rfl
  have bm (i) (hi : i ≤ L) : B (i+1) = M i := by simp [B,hi]
  have bL : B (L+2) = Q := by simp [B]
  refine ⟨B, ⟨by omega, ?_, b₀ ▸ hP, bL ▸ hQ, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro (_|i) hi
    · rw [b₀,hPc,hR]
    by_cases ht : i ≤ L
    · rw [bm i ht,hc i ht,h.size i ht]
    rw [show i = L+1 by omega, bL,hQc,hS]
  · rw [b₀,bL,hPx,hQy]
    exact fun e => hx' (e ▸ hy)
  · rintro (_|i) hi hi'
    · omega
    rw [bm i (by omega)]
    exact hm _ (by omega)
  · rintro (_|i) hi
    · rw [b₀,hPr,bm 0 (by omega),hl 0 (by omega)]
    rw [bm i (by omega),hr i (by omega)]
    rcases (show i ≤ L by omega).eq_or_lt with he|he
    · rw [he,bL,hQl]
    rw [bm (i+1) he,hl _ he,g.link i he]
  · rintro (_|i) (_|j) hij hj T hcT ht hu
    · omega
    · rw [b₀,hPs] at ht
      obtain rfl := eq_of_subset_of_card_le ht (show #R ≤ #T by omega)
      by_cases he : j ≤ L
      · rw [bm j he,hs j he] at hu
        have he' := g.left h he hu
        exact ⟨by omega,by rw [b₀,hPr]⟩
      rw [show j = L+1 by omega, bL,hQs] at hu
      exact (hne hu).elim
    · omega
    · have hi : i ≤ L := by omega
      rw [bm i hi,hs i hi] at ht
      rw [bm i hi,hr i hi]
      by_cases he : j ≤ L
      · rw [bm j he,hs j he] at hu
        obtain ⟨he,hT⟩ := g.shared h (by omega : i < j) he ht hu hcT
        exact ⟨by omega,hT⟩
      have he : j = L+1 := by omega
      rw [he,bL,hQs] at hu
      have hT := eq_of_subset_of_card_le hu (by omega)
      have he' := g.right h hi (hT ▸ ht : S ⊆ F i)
      exact ⟨by omega,by rw [he']; exact hT⟩
  · intro v
    obtain ⟨i,hi,hv⟩ := hv v
    exact ⟨i+1,by omega,by rwa [bm _ hi,hs i hi]⟩

end TopComb.Corridor
