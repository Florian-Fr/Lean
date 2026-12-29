module

public import TopComb.Corridor.Ports

/-! # Gluing the levels of a doubled corridor, arXiv:1603.06238 -/

@[expose] public section
noncomputable section
namespace TopComb.Corridor
open Finset

variable {V : Type} [DecidableEq V] {d m i j : ℕ} {B : ℕ → Layer V}

/-- The levels between the two caps meet only along the indicated ridges. -/
structure Chain (B : ℕ → Layer V) (d m : ℕ) : Prop where
  length : 2 ≤ m
  size : ∀ i ≤ m, #(B i).core + 2 = d
  first : (B 0).x = (B 0).y
  last : (B m).x = (B m).y
  tips : (B 0).x ≠ (B m).x
  internal : ∀ i, 0 < i → i < m → (B i).x ≠ (B i).y
  link : ∀ i < m, (B i).right = (B (i+1)).left
  shared : ∀ i j, i < j → j ≤ m → ∀ R : Finset V, #R + 1 = d →
    R ⊆ (B i).support → R ⊆ (B j).support → i+1 = j ∧ R = (B i).right

/-- All colored facets in the chain. -/
def family (B : ℕ → Layer V) (m : ℕ) : Set (Finset (V × Bool)) :=
  {A | ∃ i ≤ m, (B i).Has A}

namespace Chain
variable (h : Chain B d m)
include h

theorem card {A} (hi : i ≤ m) (hA : (B i).Has A) : #A = d := by
  obtain ⟨f,c,rfl⟩ := hA
  rw [Layer.card_face,h.size i hi]

theorem left_card (hi : i ≤ m) : #(B i).left + 1 = d := by
  rw [Layer.left,card_insert_of_notMem (B i).hx,h.size i hi]

theorem right_card (hi : i ≤ m) : #(B i).right + 1 = d := by
  rw [Layer.right,card_insert_of_notMem (B i).hy,h.size i hi]

theorem sides (hi : 0 < i) (hi' : i < m) : (B i).left ≠ (B i).right := by
  intro he
  have hm : (B i).x ∈ (B i).right := he ▸ mem_insert_self ..
  exact h.internal i hi hi' ((mem_insert.mp hm).resolve_right (B i).hx)

theorem distinct (hij : i < j) (hj : j ≤ m) {A} (ha : (B i).Has A)
    (hb : (B j).Has A) : False := by
  have hs := (Layer.proj ha).symm.trans (Layer.proj hb)
  have hl (k : ℕ) : (B k).left ⊆ (B k).support :=
    insert_subset_insert _ (subset_insert ..)
  have hr (k : ℕ) : (B k).right ⊆ (B k).support := subset_insert ..
  obtain ⟨he,he'⟩ := h.shared i j hij hj _ (h.left_card (by omega : i ≤ m))
    (hl i) (hs ▸ hl i)
  have hj' := (h.shared i j hij hj _ (h.right_card hj) (hs ▸ hr j) (hr j)).2
  rw [h.link i (by omega),he] at hj'
  have := h.length
  by_cases hi : i = 0
  · exact h.sides (i := j) (by omega) (by omega) hj'.symm
  exact h.sides (i := i) (by omega) (by omega) he'

theorem index_eq (hi : i ≤ m) (hj : j ≤ m) {A} (ha : (B i).Has A) (hb : (B j).Has A) :
    i = j := by
  rcases lt_trichotomy i j with he|he|he
  · exact (h.distinct he hj ha hb).elim
  · exact he
  · exact (h.distinct he hi hb ha).elim

theorem different (hi : i ≤ m) (hj : j ≤ m) (hne : i ≠ j)
    (hx : (B i).x = (B i).y) (hy : (B j).x = (B j).y) : (B i).x ≠ (B j).x := by
  have endpt (k) (hk : k ≤ m) (he : (B k).x = (B k).y) : k = 0 ∨ k = m := by
    by_contra! hh
    exact h.internal k (by omega) (by omega) he
  rcases endpt i hi hx with rfl|rfl <;> rcases endpt j hj hy with he|he <;>
    rw [he] <;> first | exact h.tips | exact h.tips.symm | omega

omit h in
/-- A shared ridge seen from level `i`. -/
def Seam (B : ℕ → Layer V) (i j : ℕ) (R : Finset V) : Prop :=
  (i+1 = j ∧ R = (B i).right) ∨ (j+1 = i ∧ R = (B i).left)

theorem seam (hi : i ≤ m) (hj : j ≤ m) (hne : i ≠ j)
    {A C R} (ha : (B i).Has A) (hc : (B j).Has C) (hr : #R + 1 = d)
    (hra : R ⊆ A) (hrc : R ⊆ C) : Seam B i j (R.image Prod.fst) := by
  have hinj : Set.InjOn Prod.fst (R : Set (V × Bool)) := by
    rintro ⟨x,c⟩ hx ⟨y,e⟩ hy he
    change x = y at he
    subst y
    by_contra hn
    have ht : c ≠ e := fun h => hn (Prod.ext rfl h)
    obtain ⟨a,b⟩ := Layer.double ha (hra hx) (hra hy) ht
    obtain ⟨u,v⟩ := Layer.double hc (hrc hx) (hrc hy) ht
    exact h.different hi hj hne (a.trans b.symm) (u.trans v.symm) (a.trans u.symm)
  have hq : #(R.image Prod.fst) + 1 = d := by rwa [card_image_of_injOn hinj]
  have sa := image_subset_image (f := Prod.fst) hra
  have sc := image_subset_image (f := Prod.fst) hrc
  rw [Layer.proj ha] at sa
  rw [Layer.proj hc] at sc
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · exact Or.inl (h.shared i j hlt hj _ hq sa sc)
  obtain ⟨he,hq⟩ := h.shared j i hlt hi _ hq sc sa
  exact Or.inr ⟨he,by rwa [h.link j (by omega),he] at hq⟩

theorem uniqueSeam (hj : j ≤ m) {k : ℕ} (hk : k ≤ m) {R}
    (ha : Seam B i j R) (hb : Seam B i k R) : j = k := by
  rcases ha with ⟨he,h₁⟩|⟨he,h₁⟩ <;> rcases hb with ⟨he',h₂⟩|⟨he',h₂⟩
  · omega
  · exact (h.sides (i := i) (by omega) (by omega) (h₂.symm.trans h₁)).elim
  · exact (h.sides (i := i) (by omega) (by omega) (h₁.symm.trans h₂)).elim
  · omega

end Chain
end TopComb.Corridor
