module

public import TopComb.ScaffoldBounds.Size

/-!
# Quadratic families of scaffold relations

In Example 5.16 of arXiv:2601.00209, two antichains on disjoint pairs of coordinates
have all their cross joins essential. The two lengths can be chosen independently.
-/

@[expose] public section

open CategoryTheory Finset

namespace TopComb.InitialScaffold.Grid

variable {d k l : ℕ}

theorem disconnected_binary {Q : Set (Point d)} {x y q : Q}
    (hx : x < q) (hy : y < q) (he : x.val ⊔ y.val = q.val)
    (h : ∀ z : Set.Iio q, x ≤ z.val ∨ y ≤ z.val) : ¬ IsConnected (Set.Iio q) := by
  intro hc
  have hn (z : Set.Iio q) (h₁ : x ≤ z.val) (h₂ : y ≤ z.val) : False := by
    have hl : q.val ≤ z.val.val := he ▸ (show x.val ⊔ y.val ≤ z.val.val from sup_le h₁ h₂)
    exact z.property.not_ge hl
  let f (z : Set.Iio q) := x ≤ z.val
  have hf {z w : Set.Iio q} (hle : z ≤ w) : f z = f w := by
    refine propext ⟨fun hz => le_trans hz hle, fun hw => ?_⟩
    exact (h z).resolve_right fun hz => hn w hw (le_trans hz hle)
  have eq := eq_of_component_eq f hf ((connected_iff_components.mp hc).2 ⟨x, hx⟩ ⟨y, hy⟩)
  exact hn ⟨y, hy⟩ (eq.mp le_rfl) le_rfl

theorem cross_family (a : Fin (k + 1) → Point d) (b : Fin (l + 1) → Point d)
    (ha : ∀ i j x, a x ≤ a i ⊔ b j → x = i) (hb : ∀ i j y, b y ≤ a i ⊔ b j → y = j)
    (hab : ∀ i j, ¬ a i ≤ b j) (hba : ∀ i j, ¬ b j ≤ a i) :
    ∃ Q : Set (Point d), Q.OrdConnected ∧ IsConnected Q ∧
      #(minima Q) = (k + 1) + (l + 1) ∧
      ∀ P : Subposet Q, IsScaffold P → (k + 1) * (l + 1) ≤ Nat.card (Arrow P.Obj) := by
  let M := Sum.elim a b
  let Q : Set (Point d) := {z | ∃ x, M x ≤ z}
  have hM (x y) (h : M x ≤ M y) : x = y := by
    cases x with
    | inl i =>
      cases y with
      | inl j => exact congrArg Sum.inl (ha j 0 i (le_sup_of_le_left h))
      | inr j => exact (hab i j h).elim
    | inr i =>
      cases y with
      | inl j => exact (hba j i h).elim
      | inr j => exact congrArg Sum.inr (hb 0 j i (le_sup_of_le_right h))
  have hu : IsUpperSet Q := by
    rintro x y h ⟨z, hz⟩
    exact ⟨z, hz.trans h⟩
  refine ⟨Q, hu.ordConnected, ?_, ?_, ?_⟩
  · have : Nonempty Q := ⟨M (.inl 0), .inl 0, le_rfl⟩
    apply IsConnected.of_constant_of_preserves_morphisms
    intro α f hf x y
    let z : Q := ⟨x.val ⊔ y.val, hu le_sup_left x.property⟩
    have hx : x ≤ z := (show x.val ≤ x.val ⊔ y.val from le_sup_left)
    have hy : y ≤ z := (show y.val ≤ x.val ⊔ y.val from le_sup_right)
    exact (hf (homOfLE hx)).trans (hf (homOfLE hy)).symm
  · have hm (x) : M x ∈ minima Q := by
      rw [mem_minima]
      refine ⟨⟨x, le_rfl⟩, ?_⟩
      rintro z ⟨y, hy⟩ hz
      exact hM y x (hy.trans hz) ▸ hy
    let F (x) : minima Q := ⟨M x, hm x⟩
    have hF : Function.Bijective F := by
      refine ⟨fun x y e => hM _ _ (le_of_eq (congrArg (fun z : minima Q => z.val) e)), ?_⟩
      intro z
      obtain ⟨⟨x, hx⟩, hz⟩ := mem_minima.mp z.property
      exact ⟨x, Subtype.ext (hx.antisymm (hz ⟨x, le_rfl⟩ hx))⟩
    simpa only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] using
      (Fintype.card_congr (Equiv.ofBijective F hF)).symm
  · intro P hP
    let m (i) : Q := ⟨a i, .inl i, le_rfl⟩
    let n (j) : Q := ⟨b j, .inr j, le_rfl⟩
    let q (i j) : Q := ⟨a i ⊔ b j, .inl i, le_sup_left⟩
    have hq (i j) : q i j ∈ P.obj := by
      have hx : m i < q i j :=
        lt_of_le_not_ge (show a i ≤ a i ⊔ b j from le_sup_left)
          fun h => hba i j (le_trans le_sup_right h)
      have hy : n j < q i j :=
        lt_of_le_not_ge (show b j ≤ a i ⊔ b j from le_sup_right)
          fun h => hab i j (le_trans le_sup_left h)
      apply (hP.objects _).mpr
      apply disconnected_binary hx hy rfl
      intro z
      obtain ⟨x, h⟩ := z.val.property
      cases x with
      | inl x =>
        obtain rfl := ha i j x (h.trans z.property.le)
        exact Or.inl h
      | inr y =>
        obtain rfl := hb i j y (h.trans z.property.le)
        exact Or.inr h
    let f (e : Fin (k + 1) × Fin (l + 1)) : P.Obj := ⟨q e.1 e.2, hq _ _⟩
    have hf : Function.Injective f := by
      rintro ⟨x, y⟩ ⟨i, j⟩ h
      have he : a x ⊔ b y = a i ⊔ b j := congrArg (fun z : P.Obj => z.val.val) h
      exact Prod.ext (ha i j x (le_sup_left.trans_eq he)) (hb i j y (le_sup_right.trans_eq he))
    have := finite_obj hu.ordConnected hP
    refine le_trans ?_ (obj_le_arrows hu.ordConnected hP)
    simpa only [Nat.card_prod, Nat.card_fin] using Nat.card_le_card_of_injective f hf

/-- Theorem 3.10 of arXiv:2601.00209, the quadratic lower bound in the worst case
for every `d > 3`. Taking the two lengths equal gives at least `n² / 4` arrows. -/
theorem exists_quadratic (hd : 3 < d) (k l : ℕ) :
    ∃ Q : Set (Point d), Q.OrdConnected ∧ IsConnected Q ∧
      #(minima Q) = (k + 1) + (l + 1) ∧
      ∀ P : Subposet Q, IsScaffold P → (k + 1) * (l + 1) ≤ Nat.card (Arrow P.Obj) := by
  let a (i : Fin (k + 1)) (t : Fin d) : ℕ :=
    if t.val = 0 then i.val + 1 else if t.val = 1 then k + 1 - i.val else 0
  let b (j : Fin (l + 1)) (t : Fin d) : ℕ :=
    if t.val = 2 then j.val + 1 else if t.val = 3 then l + 1 - j.val else 0
  apply cross_family a b
  · intro i j x h
    have h₁ := h ⟨0, by omega⟩
    have h₂ := h ⟨1, by omega⟩
    simp [a, b] at h₁ h₂
    omega
  · intro i j y h
    have h₁ := h ⟨2, by omega⟩
    have h₂ := h ⟨3, hd⟩
    simp [a, b] at h₁ h₂
    omega
  · intro i j h
    have h₁ := h ⟨0, by omega⟩
    simp [a, b] at h₁
  · intro i j h
    have h₁ := h ⟨2, by omega⟩
    simp [a, b] at h₁

end TopComb.InitialScaffold.Grid
