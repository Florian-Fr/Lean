module

public import TopComb.TowerEvents.Decode
public import TopComb.TowerSize.Sharpness

/-!
# The compact size of the sharp family

A tower of inclusions needs no edge events. For Proposition 48 of
arXiv:2505.08755 the one-vertex examples have one generator at each
minimal grade. Thus the size in the product bound is exactly the
number of records in the compact description of §4.
-/

@[expose] public section

noncomputable section

open TopComb.PosetTowers Finset
open scoped Classical

universe u v

namespace TopComb.TowerEvents

variable {P : Type u} [PartialOrder P] {α : Type v}
    {V : P → Type u} [∀ x, LinearOrder (V x)]
    (T : Tower V) (lab : ∀ x, V x ↪ α)

variable [Finite P] [∀ x, Finite (V x)]

theorem Code.follow_empty (D : Code P α) (he : D.C = ∅) (n : ℕ) (x y : P) (a : α) :
    D.follow n x y a = a := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [Code.follow]
    split
    · simp [Code.step, he, ih]
    · rfl

/-- The event list is empty precisely for inclusions in the common label set. -/
theorem no_events_iff :
    (encode T lab).C = ∅ ↔ ∀ x y (h : x ≤ y) v, lab y (T.transition h v) = lab x v := by
  constructor
  · intro he x y h v
    rw [← transport_eq T lab h, Code.transport, Code.follow_empty _ he]
  · intro h
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨x,y,a,b⟩ hm
    obtain ⟨g,v,ha,hb,hne⟩ := (mem_events T lab).mp hm
    exact hne (ha.symm.trans ((h x y g.le v).symm.trans hb))

open TopComb.TowerSize TopComb.TowerBases

/-- Compact description of the one-vertex family of Proposition 48. -/
def exampleCode (m : ℕ) : Code (Level m) (Fin 1) :=
  encode (Level.oneVertex m) (fun _ => Function.Embedding.refl _)

theorem example_events (m : ℕ) : (exampleCode m).C = ∅ :=
  (no_events_iff _ _).mpr (fun _ _ _ _ => Subsingleton.elim _ _)

theorem example_birth {m : ℕ} (x : Level m) (σ : Finset (Fin 1)) :
    Born (Level.oneVertex m) x σ ↔ x.row = 0 ∧ σ = {0} := by
  constructor
  · intro h
    have he : σ = {0} := by
      have hn : σ.Nonempty := h.1
      obtain ⟨v,hv⟩ := hn
      ext w
      rw [mem_singleton]
      exact ⟨fun _ => Subsingleton.elim _ _,fun _ =>
        (Subsingleton.elim v w : v = w) ▸ hv⟩
    refine ⟨?_,he⟩
    by_contra hx
    let y : Level m := ⟨⟨x.row.val - 1,by omega⟩,x.index⟩
    have hg : y ⋖ x := (Level.cov_iff y x).mpr (by simp [y]; omega)
    subst σ
    exact h.2 y hg {0} (singleton_nonempty _)
      (by rw [image_singleton]; exact congrArg _ (Subsingleton.elim _ _))
  · rintro ⟨hx,rfl⟩
    refine ⟨singleton_nonempty _,fun y h _ _ => ?_⟩
    have := (Level.cov_iff _ _).mp h
    rw [hx] at this
    omega

theorem example_generators (m : ℕ) :
    (exampleCode m).S =
      univ.image (fun i : Fin m => ((⟨0,i⟩ : Level m),({0} : Finset (Fin 1)))) := by
  ext p
  rcases p with ⟨⟨r,i⟩,σ⟩
  rw [exampleCode,mem_generators]
  simp [example_birth,Level.mk.injEq]
  exact fun _ => eq_comm

theorem example_size (m : ℕ) : (exampleCode m).size = m := by
  rw [Code.size,example_events,example_generators,card_image_of_injective]
  · simp
  · intro i j h
    exact congrArg (fun p => p.1.index) h

/-- Proposition 48 in terms of the number of generator and event records.
The second term of a minimal resolution has order `n t₁`. -/
theorem sharp_encoded (k : Type) [Field k] (m : ℕ) (hm : 2 ≤ m) :
    (exampleCode m).size = m ∧ Nat.card (Level m) = 3*m ∧ edges (Level m) = 2*m^2 ∧
    ∃ R : Resolution ((Level.oneVertex m).chains k 0), Minimal R ∧
      Nat.card R.rel.Labels = m*(m-1) ∧ Nat.card R.syz.Labels = m*(m-1)^2 ∧
      2 * Nat.card R.syz.Labels ≤ (exampleCode m).size * edges (Level m) ∧
      (exampleCode m).size * edges (Level m) ≤ 8 * Nat.card R.syz.Labels := by
  obtain ⟨hn,he,R,h,hg,h₁,h₂,h₃⟩ := Level.proposition48 k m hm
  rw [example_size m]
  rw [hg] at h₃
  exact ⟨rfl,hn,he,R,h,h₁,h₂,h₃⟩

end TopComb.TowerEvents
