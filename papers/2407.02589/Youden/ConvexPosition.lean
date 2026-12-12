module
public import Youden.Defs
@[expose] public section
noncomputable section
namespace Youden
open Set

theorem radon_compl_iff {n d : ℕ} (x : Fin n → Pt d) (A : Finset (Fin n)) :
    IsRadonPartition x Aᶜ ↔ IsRadonPartition x A := by
  simp only [IsRadonPartition, compl_compl, Set.inter_comm]

theorem singleton_radon_iff {n d : ℕ} (x : Fin n → Pt d) (i : Fin n) :
    IsRadonPartition x {i} ↔ x i ∈ convexHull ℝ (x '' {j | j ≠ i}) := by
  simp [IsRadonPartition]
  rfl

private theorem card_one_radon {n d : ℕ} {x : Fin n → Pt d} {A : Finset (Fin n)}
    (h : IsRadonPartition x A) (hc : A.card = 1) : ¬ ConvexPosition x := by
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hc
  exact fun hx => hx i ((singleton_radon_iff x i).mp h)

/-- A configuration fails convex position precisely when some Radon partition
has a singleton side. This event identity holds even on degenerate configurations. -/
theorem not_convexPosition_eq (d : ℕ) :
    {x : Fin (d+2) → Pt d | ¬ ConvexPosition x} = smallSideEq d 1 := by
  classical
  ext x
  change (¬ ∀ i, x i ∉ _) ↔ ∃ A, IsRadonPartition x A ∧ min A.card (d+2-A.card) = 1
  constructor
  · intro h
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact ⟨{i}, (singleton_radon_iff x i).2 hi, by simp⟩
  · rintro ⟨A, hA, hc⟩
    have hcomp : Aᶜ.card = d+2-A.card := by rw [Finset.card_compl, Fintype.card_fin]
    by_cases h : A.card = 1
    · exact card_one_radon hA h
    · exact card_one_radon ((radon_compl_iff x A).2 hA) (by omega)

theorem radon_nonempty_sides {n d : ℕ} {x : Fin n → Pt d} {A : Finset (Fin n)}
    (hA : IsRadonPartition x A) : A.Nonempty ∧ Aᶜ.Nonempty := by
  have left {B : Finset (Fin n)} (hb : IsRadonPartition x B) : B.Nonempty := by
    by_contra! h
    simp [IsRadonPartition, h] at hb
  exact ⟨left hA, left ((radon_compl_iff x A).2 hA)⟩

/-- For five points, uniqueness of the unordered Radon partition identifies
convex position with a two-versus-three partition. -/
theorem convex_five_iff {x : Fin 5 → Pt 3} (existence : ∃ A, IsRadonPartition x A)
    (unique : ∀ A B, IsRadonPartition x A → IsRadonPartition x B → B = A ∨ B = Aᶜ) :
    ConvexPosition x ↔ x ∈ smallSideEq 3 2 := by
  classical
  have one : ¬ ConvexPosition x ↔ x ∈ smallSideEq 3 1 :=
    Set.ext_iff.mp (not_convexPosition_eq 3) x
  constructor
  · intro h
    obtain ⟨A,hA⟩ := existence
    have hs := radon_nonempty_sides hA
    have hpos := hs.1.card_pos
    have hneg := hs.2.card_pos
    have hc : Aᶜ.card = 5-A.card := by rw [Finset.card_compl, Fintype.card_fin]
    refine ⟨A,hA,?_⟩
    have hn : min A.card (5-A.card) ≠ 1 := fun e => (one.mpr ⟨A,hA,e⟩) h
    omega
  · rintro ⟨A,hA,hcard⟩
    by_contra hn
    obtain ⟨B,hB,hcard'⟩ := one.mp hn
    rcases unique A B hA hB with rfl | rfl
    · omega
    · have hc : Aᶜ.card = 5-A.card := by rw [Finset.card_compl, Fintype.card_fin]
      have hu := A.card_le_univ
      simp only [Fintype.card_fin] at hu
      omega

end Youden
