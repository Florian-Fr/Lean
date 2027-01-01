module

public import TopComb.SquareBraids.Unify

/-!
# The unified group and its conjugation relations

The alphabet contains only allowed triples (14). Since the third coordinate
is determined by the other two, it is included in the membership proof.
Equation (16) supplies the words, with the full parameter range (15).
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace TopComb.LadderGroup

open SquareBraids

variable {p n r s t u v a b c : ℕ} {A : Type*} [Group A]

/-- Unified letters with the last entry determined by the first two. -/
abbrev Triple (p n : ℕ) :=
  {z : ℕ × ℕ // ∃ c, Allowed p n z.1 z.2 c}

/-- The free letter ε(a,b,c), extended by the identity off its range. -/
def symbol (p n a b : ℕ) : FreeGroup (Triple p n) :=
  if h : ∃ c, Allowed p n a b c then FreeGroup.of ⟨(a,b),h⟩ else 1

theorem symbol_val (z : Triple p n) :
    symbol p n z.val.1 z.val.2 = FreeGroup.of z := dite_eq_left z.property

/-- Equation (16) with both inverse factors. -/
def tripleWords (p n : ℕ) : Set (FreeGroup (Triple p n)) :=
  {w | ∃ r s t u v, Valid p n r s t u v ∧
    w = symbol p n r (s+t+u+1) * symbol p n (r+s) t *
      (symbol p n r (s+t+u+1))⁻¹ * (symbol p n (r+s+1) t)⁻¹}

/-- The presentation after unifying the indices of the deleted edges. -/
abbrev Ladder (p n : ℕ) := PresentedGroup (tripleWords p n)

/-- The elements ε in the unified group. -/
def eps (p n a b : ℕ) := PresentedGroup.mk (tripleWords p n) (symbol p n a b)

theorem eps_val (z : Triple p n) :
    eps p n z.val.1 z.val.2 = PresentedGroup.of z := by
  rw [eps,symbol_val]
  rfl

theorem triple_iff (F : FreeGroup (Triple p n) →* A) :
    (∀ w ∈ tripleWords p n, F w = 1) ↔ Unified p n (fun a b => F (symbol p n a b)) := by
  constructor
  · intro h r s t u v ha
    have e := h _ ⟨r,s,t,u,v,ha,rfl⟩
    simpa only [map_mul,map_inv,mul_inv_eq_one] using e
  rintro h _ ⟨r,s,t,u,v,ha,rfl⟩
  simpa only [map_mul,map_inv,mul_inv_eq_one] using h _ _ _ _ _ ha

theorem eps_unified (p n : ℕ) : Unified p n (eps p n) :=
  (triple_iff (PresentedGroup.mk _)).mp (fun _ h => PresentedGroup.one_of_mem h)

/-- Every letter used in (16) is defined, including when n+3 = 2p or n+4 = 2p. -/
theorem all_indices (ha : Valid p n r s t u v) :
    Allowed p n r (s+t+u+1) v ∧ Allowed p n (r+s) t (u+v+1) ∧
    Allowed p n (r+s+1) t (u+v) := by
  dsimp only [Valid] at ha
  unfold Allowed
  constructor
  · omega
  constructor <;> omega

theorem unified_congr {e f : ℕ → ℕ → A} (he : Unified p n e)
    (h : ∀ a b c, Allowed p n a b c → e a b = f a b) : Unified p n f := by
  intro r s t u v ha
  obtain ⟨h₁,h₂,h₃⟩ := all_indices ha
  rw [← h _ _ _ h₁,← h _ _ _ h₂,← h _ _ _ h₃]
  exact he _ _ _ _ _ ha

/-- Evaluation in an arbitrary group of a family satisfying (16). -/
def evaluate {e : ℕ → ℕ → A} (he : Unified p n e) : Ladder p n →* A :=
  PresentedGroup.toGroup (f := fun z : Triple p n => e z.val.1 z.val.2) (by
    apply (triple_iff _).mpr
    apply unified_congr he
    intro a b c ha
    rw [symbol,dite_eq_left (Exists.intro c ha),FreeGroup.lift_apply_of])

theorem evaluate_apply {e : ℕ → ℕ → A} (he : Unified p n e) (ha : Allowed p n a b c) :
    evaluate he (eps p n a b) = e a b := by
  rw [eps,symbol,dite_eq_left (Exists.intro c ha)]
  exact PresentedGroup.toGroup.of _

/-- The preferred family of Proposition 6.2. -/
def preferred (p n : ℕ) (i : Index (n-1)) : Ladder p n :=
  base p n (eps p n) i.val

theorem generation_eq (hn : n+3 ≤ 2*p) :
    Subgroup.closure (Set.range (preferred p n)) = ⊤ := by
  apply top_unique
  intro x _
  apply PresentedGroup.generated_by
  intro z
  obtain ⟨c,h⟩ := z.property
  have hb : 1 ≤ z.val.2 ∧ z.val.2 ≤ n-1 := by unfold Allowed at h; omega
  have hm : 1 ≤ n-1 ∧ n-1 ≤ n-1 := by omega
  rw [← eps_val,generation (eps_unified p n) hn h,expand,move]
  have mem (i) (hi : 1 ≤ i ∧ i ≤ n-1) : base p n (eps p n) i ∈
      Subgroup.closure (Set.range (preferred p n)) :=
    Subgroup.subset_closure ⟨⟨i,hi⟩,rfl⟩
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.zpow_mem _ (mem _ hm) _)
    (mem _ hb)) (Subgroup.inv_mem _ (Subgroup.zpow_mem _ (mem _ hm) _))

end TopComb.LadderGroup
