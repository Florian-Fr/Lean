module

public import TopComb.AlgebraicHelly.Lattice
public import TopComb.AlgebraicHelly.Triangles
import Mathlib.Tactic.Linarith

/-! # Parity classes and forbidden translates, arXiv:1508.02380 -/

@[expose] public section
noncomputable section
namespace TopComb.AlgebraicHelly
open Finset
open scoped Classical

variable {d : ℕ}

/-- Integer points outside the indicated union. -/
def outside {I : Type} (L : I → Set (Fin d → ℝ)) := lattice d \ ⋃ i, L i

theorem no_triangle {x y z : Fin d → ℝ} {A : Set (Fin d → ℝ)}
    (ha : Coset A) (hx : x ∉ A) (h₁ : midpoint ℝ x y ∈ A) (h₂ : midpoint ℝ x z ∈ A)
    (h₃ : midpoint ℝ y z ∈ A) : False := by
  have he : midpoint ℝ x y - midpoint ℝ y z + midpoint ℝ x z = x := by
    ext i
    have h (u v : Fin d → ℝ) := congrFun (midpoint_add_self ℝ u v) i
    simp only [Pi.add_apply, Pi.sub_apply] at h ⊢
    linarith only [h x y,h x z,h y z]
  exact hx (he ▸ ha _ h₁ _ h₃ _ h₂)

variable {I J : Type} [Fintype I] [Fintype J] {L : I → Set (Fin d → ℝ)}
  {p : J → Fin d → ℝ} {A : Set (Fin d → ℝ)} {T : Finset (Fin d → ℝ)}

theorem parity_bound (hl : ∀ i, Coset (L i)) (hi : Function.Injective p)
    (hp : ∀ i, p i ∈ outside L) (ht : ∀ x ∈ A, x ∈ outside L → x ∈ T)
    (hm : ∀ i j, i ≠ j → midpoint ℝ (p i) (p j) ∈ A)
    {k n : ℕ} (hb : TriangleBound k n) (hk : Fintype.card I + #T ≤ k)
    (v : Fin d → Fin 2) : #(univ.filter fun i => parity (p i) = v) ≤ n := by
  let U : I ⊕ T → Set (Fin d → ℝ) := Sum.elim L (fun t => {t.val})
  refine hb _ univ (fun c i j => midpoint ℝ (p i) (p j) ∈ U c)
    (by simpa using hk) (fun c i j h => by rwa [midpoint_comm]) ?_ ?_
  · intro i hi' j hj hij
    let m := midpoint ℝ (p i) (p j)
    have hmg := grid_mid (hp i).1 (hp j).1
      ((mem_filter.mp hi').2.trans (mem_filter.mp hj).2.symm)
    by_cases h : m ∈ ⋃ i, L i
    · obtain ⟨l,hl⟩ := Set.mem_iUnion.mp h
      exact ⟨Sum.inl l,mem_univ _,hl⟩
    exact ⟨Sum.inr ⟨m,ht m (hm _ _ hij) ⟨hmg,h⟩⟩,mem_univ _,rfl⟩
  · intro c _ i _ j _ l _ _ _ hjl h₁ h₂ h₃
    cases c with
    | inl c =>
      exact no_triangle (hl c) (fun h => (hp i).2 (Set.mem_iUnion.mpr ⟨c,h⟩))
        h₁ h₂ h₃
    | inr t =>
      have he : midpoint ℝ (p i) (p j) = midpoint ℝ (p i) (p l) :=
        (show midpoint ℝ (p i) (p j) = t.val from h₁).trans (Eq.symm h₂)
      have h := midpoint_add_self ℝ (p i) (p j)
      rw [he,midpoint_add_self] at h
      exact hjl (hi (add_left_cancel h.symm))


/-- Quantitative lattice Helly bound. Each of the at most `r-1` extra interior
points may account for one additional color. -/
theorem quantitative {r : ℕ} (hl : ∀ i, Coset (L i)) :
    Bound (Many (outside L) r) (triangleMax (Fintype.card I + (r-1)) * 2^d) := by
  refine Packing.bound ?_ (discrete_grid (S := outside L) (fun _ hx => hx.1))
  intro J _ p A T hi hp hT ht hm _ _ _ _
  have h := parity_bound hl hi hp ht hm (triangle_max (Fintype.card I + (r-1)))
    (Nat.add_le_add_left (by omega) _)
  have he := card_le_mul_card_image_of_maps_to (f := fun i => parity (p i))
    (s := univ) (fun _ _ => mem_univ _) _ (fun v _ => h v)
  simpa [Fintype.card_fun] using he

/-- Theorem 1.4 of arXiv:1508.02380, with the multicolor Ramsey constant. -/
theorem sublattices (H : I → AddSubgroup (Fin d → ℤ)) (o : I → Fin d → ℤ) :
    Bound (Hit (outside fun i => translate (H i) (o i))) (triangleMax (Fintype.card I) * 2^d) := by
  rw [← many_one]
  exact quantitative (r := 1) (fun i => translate_coset (H i) (o i))

/-- Theorem 1.2 of arXiv:1508.02380. The parity class of an integral interior
midpoint cannot itself contain any of the supporting points. -/
theorem planar_grid {B : Set (Fin 2 → ℝ)} (hb : Coset B) : Bound (Hit (lattice 2 \ B)) 6 := by
  let L := fun _ : Unit => B
  have e : outside L = lattice 2 \ B := by ext x; simp [outside,L]
  rw [← e,← many_one]
  suffices hp : Packing (outside L) 1 6 from fun {_} U s => hp.bound
    (discrete_grid (S := outside L) (fun _ hx => hx.1)) U s
  intro J _ p A T hi hp hT ht hm hm' _ _ _
  have hg (x) (hx : x ∈ A) (h : x ∈ lattice 2) : x ∈ B := by
    by_contra hn
    exact (card_pos.mpr ⟨x,ht x hx (e.symm ▸ (show x ∈ lattice 2 \ B from ⟨h,hn⟩))⟩).not_ge
      (by omega : #T ≤ 0)
  let f := fun i => parity (p i)
  have h : ∀ v, #(univ.filter fun i => f i = v) ≤ 2 :=
    parity_bound (L := L) (fun _ => hb) hi hp ht hm triangle_zero.step
      (by simpa using Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hT))
  have hc : Fintype.card (Fin 2 → Fin 2) = 4 := by simp
  by_cases hinj : Function.Injective f
  · exact (Fintype.card_le_of_injective f hinj).trans (by omega)
  unfold Function.Injective at hinj
  push Not at hinj
  obtain ⟨i,j,he,hn⟩ := hinj
  let x := midpoint ℝ (p i) (p j)
  have hx : x ∈ lattice 2 := grid_mid (hp i).1 (hp j).1 he
  have hax : x ∈ A := hm _ _ hn
  have hbx := hg x hax hx
  have ho : parity x ∉ univ.image f := by
    intro hy
    obtain ⟨l,_,hl⟩ := mem_image.mp hy
    have hbl := hg _ (hm' l x hax) (grid_mid (hp l).1 hx hl)
    have ha := hb _ hbl _ hbx _ hbl
    rw [sub_add_eq_add_sub, midpoint_add_self,add_sub_cancel_right] at ha
    exact (hp l).2 (Set.mem_iUnion.mpr ⟨(),ha⟩)
  have hlt := card_lt_univ_of_notMem ho
  have hle := card_le_mul_card_image (f := f) univ 2 (fun v _ => h v)
  rw [card_univ] at hle
  omega

end TopComb.AlgebraicHelly
