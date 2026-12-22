module

public import Mathlib.SetTheory.Cardinal.SchroederBernstein
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Data.Int.DivMod

/-!
# Matching arithmetic progressions of bit patterns

Each labelled family of bit patterns comes with an auxiliary pattern. This permits
a change of a single label while retaining enough information for injectivity. Applying
the Schröder–Bernstein theorem with the equality of the two observed patterns gives
a bijection which can be prescribed at one point.
-/

@[expose] public section

namespace NeuralCodes.Counter

/-- The auxiliary pattern and the patterns indexed by labels. -/
abbrev World (Q : Type) := (ℤ → Bool) × (Q → ℤ → Bool)

/-- A world and a choice of residue class. -/
abbrev Orbit (Q : Type) (m : ℕ) := World Q × Fin m

variable {Q : Type} {m n : ℕ}

/-- Read the bit pattern for a label along a shifted arithmetic progression. -/
def profile (i : Q) (r : ℤ) (x : Orbit Q m) (z : ℤ) : Bool :=
  x.1.2 i ((m : ℤ) * z + x.2.val + r)

/-- Encode two patterns and a residue in a single pattern. -/
private theorem spare (m : ℕ) :
    ∃ E : ((ℤ → Bool) × (ℤ → Bool) × Fin m) → (ℤ → Bool), Function.Injective E := by
  obtain ⟨u, hu⟩ := Countable.exists_injective_nat (ℤ ⊕ ℤ ⊕ Fin m)
  let v : (ℤ ⊕ ℤ ⊕ Fin m) → ℤ := fun t => u t
  have hv : Function.Injective v := by
    intro a b h
    apply hu
    exact_mod_cast (show (u a : ℤ) = u b from h)
  let bits := fun x : (ℤ → Bool) × (ℤ → Bool) × Fin m =>
    Sum.elim x.1 (Sum.elim x.2.1 (fun k => decide (x.2.2 = k)))
  refine ⟨fun x => Function.extend v (bits x) (fun _ => false), ?_⟩
  intro x y h
  dsimp only at h
  have he (t) : bits x t = bits y t := by
    rw [← hv.extend_apply (bits x) (fun _ => false) t, h, hv.extend_apply]
  refine Prod.ext (funext fun z => he (.inl z)) (Prod.ext (funext fun z => he (.inr (.inl z))) ?_)
  simpa [bits] using he (.inr (.inr y.2.2))

private theorem match_inj (hn : 0 < n) (i j : Q) (r s : ℤ) :
    ∃ f : Orbit Q m → Orbit Q n, Function.Injective f ∧
      ∀ a, profile i r a = profile j s (f a) := by
  classical
  obtain ⟨E, hE⟩ := spare m
  let label := fun (a : Orbit Q m) (k : Q) =>
    if k = j then fun z : ℤ => profile i r a ((z - s) / n) else a.1.2 k
  let f : Orbit Q m → Orbit Q n := fun a =>
    ((E (a.1.1, a.1.2 j, a.2), label a), ⟨0, hn⟩)
  refine ⟨f, ?_, ?_⟩
  · intro x y h
    have hx := hE (show E (x.1.1, x.1.2 j, x.2) = E (y.1.1, y.1.2 j, y.2)
      from congrArg (fun b => b.1.1) h)
    obtain ⟨haux, hj, hres⟩ := Prod.mk.inj hx |>.imp_right Prod.mk.inj
    refine Prod.ext (Prod.ext haux ?_) hres
    funext k
    by_cases he : k = j
    · exact he.symm ▸ hj
    have hk : label x k = label y k := congrArg (fun b => b.1.2 k) h
    simpa [label, he] using hk
  · intro a
    funext z
    have hn' : (n : ℤ) ≠ 0 := by omega
    simp [profile, f, label, Int.mul_ediv_cancel_left z hn']

/-- Two orbits with matching profiles admit a profile-preserving bijection sending
the first distinguished point to the second. -/
theorem match_orbits (hm : 0 < m) (hn : 0 < n) (i j : Q) (r s : ℤ)
    (x : Orbit Q m) (y : Orbit Q n) (h : profile i r x = profile j s y) :
    ∃ e : Orbit Q m ≃ Orbit Q n, e x = y ∧ ∀ a, profile i r a = profile j s (e a) := by
  classical
  obtain ⟨f, hf, h₁⟩ := match_inj (m := m) hn i j r s
  obtain ⟨g, hg, h₂⟩ := match_inj (m := n) hm j i s r
  obtain ⟨u, hu, he⟩ := Function.Embedding.schroeder_bernstein_of_rel hf hg
    (fun a b => profile i r a = profile j s b) h₁ (fun b => (h₂ b).symm)
  refine ⟨(Equiv.ofBijective u hu).trans (Equiv.swap (u x) y),
    Equiv.swap_apply_left _ _, ?_⟩
  intro a
  change profile i r a = profile j s (Equiv.swap (u x) y (u a))
  rw [he a]
  have hxy : profile j s (u x) = profile j s y := (he x).symm.trans h
  rw [Equiv.swap_apply_def]
  split_ifs <;> grind

end NeuralCodes.Counter
