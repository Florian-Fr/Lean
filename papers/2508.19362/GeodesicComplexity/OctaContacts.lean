module

public import GeodesicComplexity.Defs
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Ordered edge contacts on the octahedron

For the lower bound in Section 3.3 of arXiv:2508.19362, the signs of three continuous
coordinates distinguish the faces. A path between opposite faces meets all three coordinate
planes. Each possible order of meeting the planes defines a closed set in path space. If the
three contacts of every ordered triple fall in separate thirds of the time interval, then
the order is unique, and a continuous choice of paths determines a locally constant order.
-/

open Set unitInterval

namespace GeodesicComplexity.Octahedron

variable {X : Type*} [MetricSpace X]

/-- An ordered triple of contacts with the three coordinate planes. -/
def Contact (f : X → Fin 3 → ℝ) (γ : C(I, X)) (p : Equiv.Perm (Fin 3)) : Prop :=
  ∃ a b c : I, a ≤ b ∧ b ≤ c ∧ f (γ a) (p 0) = 0 ∧ f (γ b) (p 1) = 0 ∧ f (γ c) (p 2) = 0

variable {f : X → Fin 3 → ℝ}

/-- A path whose three coordinates change sign meets the planes in some order. -/
theorem exists_contact (hf : Continuous f) (γ : C(I, X))
    (h0 : ∀ i, 0 < f (γ 0) i) (h1 : ∀ i, f (γ 1) i < 0) :
    ∃ p, Contact f γ p := by
  have h (i : Fin 3) : ∃ a : I, f (γ a) i = 0 := by
    have hi : Continuous (fun a : I => f (γ a) i) :=
      (continuous_apply i).comp (hf.comp γ.continuous)
    obtain ⟨a, _, ha⟩ := intermediate_value_Icc' (zero_le_one' I) hi.continuousOn
      (show (0 : ℝ) ∈ Icc (f (γ 1) i) (f (γ 0) i) from ⟨(h1 i).le, (h0 i).le⟩)
    exact ⟨a, ha⟩
  choose u hu using h
  let p := Tuple.sort u
  exact ⟨p, u (p 0), u (p 1), u (p 2), Tuple.monotone_sort u (by decide : (0 : Fin 3) ≤ 1),
    Tuple.monotone_sort u (by decide : (1 : Fin 3) ≤ 2), hu _, hu _, hu _⟩

/-- Contact in a fixed order is closed under uniform limits of paths, by compactness of the
three time intervals. -/
theorem isClosed_contact (hf : Continuous f) (p : Equiv.Perm (Fin 3)) :
    IsClosed {γ : C(I, X) | Contact f γ p} := by
  let S : Set (C(I, X) × I × I × I) := {z |
    z.2.1 ≤ z.2.2.1 ∧ z.2.2.1 ≤ z.2.2.2 ∧ f (z.1 z.2.1) (p 0) = 0 ∧
      f (z.1 z.2.2.1) (p 1) = 0 ∧ f (z.1 z.2.2.2) (p 2) = 0}
  have hS : IsClosed S := by
    refine (isClosed_le ?_ ?_).inter <| (isClosed_le ?_ ?_).inter <|
      (isClosed_eq ?_ continuous_const).inter <| (isClosed_eq ?_ continuous_const).inter <|
        isClosed_eq ?_ continuous_const
    all_goals fun_prop
  have heq : {γ : C(I, X) | Contact f γ p} = Prod.fst '' S := by
    ext γ
    constructor
    · rintro ⟨a, b, c, h⟩
      exact ⟨(γ, a, b, c), h, rfl⟩
    · rintro ⟨⟨γ, a, b, c⟩, h, rfl⟩
      exact ⟨a, b, c, h⟩
  rw [heq]
  exact isClosedMap_fst_of_compactSpace S hS

/-- In every ordered triple of contacts the three times lie in separate thirds. -/
def Timed (f : X → Fin 3 → ℝ) (γ : C(I, X)) : Prop :=
  ∀ (p : Equiv.Perm (Fin 3)) (a b c : I), a ≤ b → b ≤ c →
    f (γ a) (p 0) = 0 → f (γ b) (p 1) = 0 → f (γ c) (p 2) = 0 →
    (a : ℝ) < 1 / 3 ∧ 1 / 3 < (b : ℝ) ∧ (b : ℝ) < 2 / 3 ∧ 2 / 3 < (c : ℝ)


variable {γ : C(I, X)} {p q : Equiv.Perm (Fin 3)}

private noncomputable def third (a : I) : Fin 3 :=
  if (a : ℝ) < 1 / 3 then 0 else if (a : ℝ) < 2 / 3 then 1 else 2

private lemma third_eq {a b c : I}
    (h : (a : ℝ) < 1 / 3 ∧ 1 / 3 < (b : ℝ) ∧ (b : ℝ) < 2 / 3 ∧ 2 / 3 < (c : ℝ)) :
    third a = 0 ∧ third b = 1 ∧ third c = 2 := by
  exact ⟨ite_eq_left h.1, (ite_eq_right (not_lt.mpr h.2.1.le)).trans (ite_eq_left h.2.2.1),
    (ite_eq_right (not_lt.mpr (h.2.1.trans (h.2.2.1.trans h.2.2.2)).le)).trans
      (ite_eq_right (not_lt.mpr h.2.2.2.le))⟩

private lemma third_injective (ht : Timed f γ) (u : Fin 3 → I)
    (hu : ∀ i, f (γ (u i)) i = 0) : Function.Injective (third ∘ u) := by
  let r := Tuple.sort u
  have h := third_eq (ht r (u (r 0)) (u (r 1)) (u (r 2))
    (Tuple.monotone_sort u (by decide : (0 : Fin 3) ≤ 1))
    (Tuple.monotone_sort u (by decide : (1 : Fin 3) ≤ 2)) (hu _) (hu _) (hu _))
  have hr (i : Fin 3) : (third ∘ u) (r i) = i := by
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  intro i j hij
  obtain ⟨i, rfl⟩ := r.surjective i
  obtain ⟨j, rfl⟩ := r.surjective j
  rw [hr, hr] at hij
  exact congrArg r hij

/-- The order is unique even if a coordinate plane has several contact times. Choosing one
time for each plane and sorting places one contact in each third of the time interval. -/
theorem Timed.unique (ht : Timed f γ) (hp : Contact f γ p) (hq : Contact f γ q) : p = q := by
  obtain ⟨a, b, c, hab, hbc, ha, hb, hc⟩ := hp
  obtain ⟨d, e, g, hde, heg, hd, he, hg⟩ := hq
  obtain ⟨ha', hb', hc'⟩ := third_eq (ht p a b c hab hbc ha hb hc)
  obtain ⟨hd', he', hg'⟩ := third_eq (ht q d e g hde heg hd he hg)
  have h (i : Fin 3) : ∃ t : I, f (γ t) i = 0 := by
    obtain ⟨k, rfl⟩ := p.surjective i
    fin_cases k
    · exact ⟨a, ha⟩
    · exact ⟨b, hb⟩
    · exact ⟨c, hc⟩
  choose u hu using h
  have heq (i j : Fin 3) (s t : I) (hs : f (γ s) i = 0) (ht' : f (γ t) j = 0)
      (hst : third s = third t) : i = j := by
    by_contra hij
    let v := Function.update (Function.update u i s) j t
    have hv (k : Fin 3) : f (γ (v k)) k = 0 := by
      by_cases hkj : k = j
      · subst k
        simpa [v] using ht'
      by_cases hki : k = i
      · subst k
        simpa [v, hij] using hs
      simpa [v, hkj, hki] using hu k
    exact hij (third_injective ht v hv (by simpa [v, hij] using hst))
  apply Equiv.ext
  intro i
  fin_cases i
  · exact heq _ _ a d ha hd (ha'.trans hd'.symm)
  · exact heq _ _ b e hb he (hb'.trans he'.symm)
  · exact heq _ _ c g hc hg (hc'.trans hg'.symm)

open Filter Topology

/-- Near a path with separated contact times, no other contact order occurs. The neighborhood
is in the entire path space, so it restricts to the image of any continuous planner. -/
theorem Contact.eventually_eq (hf : Continuous f) (ht : Timed f γ) (hp : Contact f γ p) :
    ∀ᶠ δ in 𝓝 γ, ∀ q, Contact f δ q → q = p := by
  refine eventually_all.mpr fun q => ?_
  by_cases hqp : q = p
  · exact Eventually.of_forall (fun _ _ => hqp)
  have hn : γ ∈ {δ : C(I, X) | Contact f δ q}ᶜ := fun h => hqp (ht.unique h hp)
  exact ((isClosed_contact hf q).isOpen_compl.eventually_mem hn).mono
    (fun _ hneg hq => (hneg hq).elim)

end GeodesicComplexity.Octahedron
