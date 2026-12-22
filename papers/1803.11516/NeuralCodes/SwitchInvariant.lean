module

public import NeuralCodes.Switch
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Grade
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# The square in the variable complex

As long as the four sides of the square survive in an ambient collapse, edge `{0,1}` belongs to
a triangle of the variable complex. This triangle contains one of the two
signal edges.

The obstruction is the mod-two cochain marking just one edge of the square. If that edge
has no incident triangle in the surviving part of the ball, the cochain is closed there.
Running the collapse backwards extends it to a cocycle on the ball, contradicting the filling
of the square by four triangles.
-/

@[expose] public section

open PreAbstractSimplicialComplex Finset

namespace NeuralCodes.SAT

variable {V : Type*} [DecidableEq V] {K L B : PreAbstractSimplicialComplex V}

private def cob (c : Finset V → ZMod 2) (t : Finset V) : ZMod 2 :=
  ∑ x ∈ t, c (t.erase x)

private theorem cob_cob (c : Finset V → ZMod 2) (t : Finset V) : cob (cob c) t = 0 := by
  unfold cob
  rw [sum_sigma']
  refine sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨x, y⟩ _
    change c ((t.erase x).erase y) + c ((t.erase y).erase x) = 0
    rw [erase_right_comm]
    grind
  · intro p hp _ he
    exact (mem_erase.mp (mem_sigma.mp hp).2).1 (congrArg Sigma.fst he)
  · intro p hp
    obtain ⟨hx, hy⟩ := mem_sigma.mp hp
    exact mem_sigma.mpr ⟨(mem_erase.mp hy).2, mem_erase.mpr ⟨(mem_erase.mp hy).1.symm, hx⟩⟩

private def ClosedOn (B L : PreAbstractSimplicialComplex V) (c : Finset V → ZMod 2) : Prop :=
  ∀ t ∈ B, t ∈ L → t.card = 3 → cob c t = 0

private theorem lift_pair
    (h : ElementaryCollapsesTo K L)
    (hb : ∀ ⦃σ τ⦄, σ ∈ B → σ.card = 3 → τ ∈ K → σ ⊆ τ → τ ∈ B)
    {c : Finset V → ZMod 2} (hc : ClosedOn B L c) :
    ∃ d, ClosedOn B K d ∧ ∀ s ∈ L, d s = c s := by
  obtain ⟨σ, τ, hp, hcov, hm⟩ := h.exists_pair
  obtain ⟨w, hw, rfl⟩ := Finset.covBy_iff_exists_insert.mp hcov
  let τ := insert w σ
  -- Adjust the value at the lower face to enforce the equation at the upper face.
  let d := fun s => if s = σ then c s - cob c τ else c s
  have hd : ∀ s ∈ L, d s = c s := fun s hs => ite_eq_right ((hm s).mp hs).2.1
  have hu : cob d τ = 0 := by
    have he : ∑ x ∈ σ, d (τ.erase x) = ∑ x ∈ σ, c (τ.erase x) := by
      refine sum_congr rfl fun x hx => ite_eq_right ?_
      intro heq
      exact notMem_erase x τ (heq.symm ▸ hx)
    change ∑ x ∈ insert w σ, d (τ.erase x) = 0
    rw [sum_insert hw, he, show τ.erase w = σ from erase_insert hw]
    have hcτ : cob c τ = c σ + ∑ x ∈ σ, c (τ.erase x) := by
      change ∑ x ∈ insert w σ, c (τ.erase x) = _
      rw [sum_insert hw, show τ.erase w = σ from erase_insert hw]
    simp [d, hcτ]
    grind
  have hold : ClosedOn B L d := by
    intro t ht hl hn
    refine Eq.trans ?_ (hc t ht hl hn)
    refine sum_congr rfl fun x hx => hd _ ((L.isRelLowerSet_faces hl).2 (erase_subset _ _) ?_)
    exact card_pos.mp (by rw [card_erase_of_mem hx, hn]; decide)
  refine ⟨d, ?_, hd⟩
  intro t ht hk hn
  by_cases htσ : t = σ
  · subst t
    -- For a triangle paired with a tetrahedron, the other three triangle equations suffice.
    have htB : τ ∈ B := hb ht hn hp.upper_mem hp.lower_ssubset_upper.subset
    have hz : ∑ x ∈ σ, cob d (τ.erase x) = 0 := by
      refine sum_eq_zero fun x hx => ?_
      have hxτ : x ∈ τ := mem_insert_of_mem hx
      have hsize : (τ.erase x).card = 3 := by
        rw [card_erase_of_mem hxτ, show τ.card = σ.card + 1 from card_insert_of_notMem hw, hn]
      have hne := card_pos.mp (show 0 < (τ.erase x).card by omega)
      refine hold _ ((B.isRelLowerSet_faces htB).2 (erase_subset _ _) hne)
        ((hm _).mpr ⟨(K.isRelLowerSet_faces hp.upper_mem).2 (erase_subset _ _) hne, ?_, ?_⟩)
        hsize
      · exact fun he => notMem_erase x τ (he.symm ▸ hx)
      · exact fun he => notMem_erase x τ (he.symm ▸ hxτ)
    have hzero := cob_cob d τ
    change ∑ x ∈ insert w σ, cob d (τ.erase x) = 0 at hzero
    rwa [sum_insert hw, hz, add_zero, show τ.erase w = σ from erase_insert hw] at hzero
  by_cases htτ : t = τ
  · exact htτ.symm ▸ hu
  exact hold t ht ((hm t).mpr ⟨hk, htσ, htτ⟩) hn

private theorem lift_cocycle
    (h : CollapsesTo K L)
    (hb : ∀ ⦃σ τ⦄, σ ∈ B → σ.card = 3 → τ ∈ K → σ ⊆ τ → τ ∈ B)
    {c : Finset V → ZMod 2} (hc : ClosedOn B L c) :
    ∃ d, ClosedOn B K d ∧ ∀ s ∈ L, d s = c s := by
  induction h using CollapsesTo.trans_induction_on generalizing c with
  | refl => exact ⟨_, hc, fun _ _ => rfl⟩
  | single h => exact lift_pair h hb hc
  | trans h₁ h₂ ih₁ ih₂ =>
    obtain ⟨d, hd, hdc⟩ := ih₂ (fun _ _ ha hn ht => hb ha hn (h₁.le ht)) hc
    obtain ⟨e, he, hed⟩ := ih₁ hb hd
    exact ⟨_, he, fun s hs => (hed s (h₂.le hs)).trans (hdc s hs)⟩

private theorem cob_triangle (c : Finset V → ZMod 2) {x y z : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    cob c {x, y, z} = c {y, z} + (c {x, z} + c {x, y}) := by
  have hx : x ∉ ({y, z} : Finset V) := by simp [hxy, hxz]
  have hy : y ∉ ({z} : Finset V) := by simp [hyz]
  rw [cob, sum_insert hx, sum_insert hy, sum_singleton, erase_insert hx,
    erase_insert_of_ne hxy, erase_insert hy, erase_insert_of_ne hxz,
    erase_insert_of_ne hyz, erase_singleton, insert_empty_eq]

private theorem mem_join_iff {A C : PreAbstractSimplicialComplex (Fin 6)}
    {s : Finset (Fin 6)} : s ∈ A ⊔ C ↔ s ∈ A ∨ s ∈ C := Iff.rfl

private theorem filling (e : Fin 6 ↪ V) {d : Finset V → ZMod 2}
    (hb : ball.map e ≤ K) (hd : ClosedOn (ball.map e) K d) :
    d {e 0, e 1} + d {e 0, e 3} + d {e 2, e 1} + d {e 2, e 3} = 0 := by
  have ht (x y : Fin 6) (hxy : x ≠ y) (hx : x ≠ 5) (hy : y ≠ 5)
      (h : ({x, y, 5} : Finset (Fin 6)) ∈ ball) :
      d {e y, e 5} + (d {e x, e 5} + d {e x, e y}) = 0 := by
    have hB := (image_mem_map_iff e.injective).mpr h
    have hn := (card_eq_three
      (s := ({x, y, 5} : Finset (Fin 6)))).mpr ⟨x, y, 5, hxy, hx, hy, rfl⟩
    have hc := hd _ hB (hb hB) ((card_image_of_injective _ e.injective).trans hn)
    rwa [image_insert, image_insert, image_singleton,
      cob_triangle d (e.injective.ne hxy) (e.injective.ne hx) (e.injective.ne hy)] at hc
  have h₁ := ht 0 1 (by decide) (by decide) (by decide)
    (by simp only [ball, mem_join_iff, mem_simplex]; decide)
  have h₂ := ht 0 3 (by decide) (by decide) (by decide)
    (by simp only [ball, mem_join_iff, mem_simplex]; decide)
  have h₃ := ht 2 1 (by decide) (by decide) (by decide)
    (by simp only [ball, mem_join_iff, mem_simplex]; decide)
  have h₄ := ht 2 3 (by decide) (by decide) (by decide)
    (by simp only [ball, mem_join_iff, mem_simplex]; decide)
  grind

/-- A collapse preserving the square leaves a triangle at edge `{0,1}` inside the variable
complex. The coface condition allows attachments along any graph in the complex. -/
theorem switch_triangle (e : Fin 6 ↪ V) (h : CollapsesTo K L) (hb : ball.map e ≤ K)
    (hclosed : ∀ ⦃σ τ⦄, σ ∈ ball.map e → σ.card = 3 → τ ∈ K → σ ⊆ τ → τ ∈ ball.map e)
    (he : equator.map e ≤ L) :
    ∃ t ∈ ball.map e, t ∈ L ∧ t.card = 3 ∧ ({e 0, e 1} : Finset V) ⊆ t := by
  by_contra hn
  let c := fun s : Finset V => if s = (({0, 1} : Finset (Fin 6)).image e) then
    (1 : ZMod 2) else 0
  have hc : ClosedOn (ball.map e) L c := by
    intro t ht hl hsize
    refine sum_eq_zero fun x _ => ite_eq_right ?_
    intro hxt
    apply hn
    refine ⟨t, ht, hl, hsize, ?_⟩
    rw [image_insert, image_singleton] at hxt
    rw [← hxt]
    exact erase_subset _ _
  obtain ⟨d, hd, hdc⟩ := lift_cocycle h hclosed hc
  have hs (x y : Fin 6) (hxy : ({x, y} : Finset (Fin 6)) ∈ equator) :
      d {e x, e y} = if ({x, y} : Finset (Fin 6)) = {0, 1} then 1 else 0 := by
    have hdxy := hdc _ (he ((image_mem_map_iff e.injective).mpr hxy))
    simp only [c, image_inj e.injective] at hdxy
    rwa [image_insert, image_singleton] at hdxy
  have hz := filling e hb hd
  rw [hs 0 1, hs 0 3, hs 2 1, hs 2 3] at hz
  · revert hz
    decide
  all_goals simp only [equator, tree, mem_join_iff, mem_simplex]; decide

private theorem signal_in_triangle {s : Finset (Fin 6)} (hs : s ∈ ball) (hn : s.card = 3)
    (hsub : ({0, 1} : Finset (Fin 6)) ⊆ s) : ∃ v, signal v ⊆ s := by
  have h0 := hsub (mem_insert_self 0 {1})
  have h1 := hsub (show 1 ∈ ({0, 1} : Finset (Fin 6)) by decide)
  by_cases h4 : 4 ∈ s
  · exact ⟨true, insert_subset h0 (singleton_subset_iff.mpr h4)⟩
  by_cases h5 : 5 ∈ s
  · exact ⟨false, insert_subset h1 (singleton_subset_iff.mpr h5)⟩
  have hsmall : s ⊆ ({0, 1} : Finset (Fin 6)) := by
    simp only [ball, mem_join_iff, mem_simplex] at hs
    rcases hs with ((⟨-, h⟩ | ⟨-, h⟩) | ⟨-, h⟩) | ⟨-, h⟩
    · intro x hx
      have hx' := h hx
      simp only [mem_insert, mem_singleton] at hx' ⊢
      grind
    · exact absurd (h h1) (by decide)
    · exact absurd (h h0) (by decide)
    · exact absurd (h h0) (by decide)
  have hc := card_le_card hsmall
  rw [hn, card_pair (by decide)] at hc
  exact absurd hc (by decide)

/-- At least one signal edge survives every ambient collapse preserving the square.
Other pieces of the ambient complex may meet the variable complex along a graph. -/
theorem switch_signal (e : Fin 6 ↪ V) (h : CollapsesTo K L) (hb : ball.map e ≤ K)
    (hclosed : ∀ ⦃σ τ⦄, σ ∈ ball.map e → σ.card = 3 → τ ∈ K → σ ⊆ τ → τ ∈ ball.map e)
    (he : equator.map e ≤ L) : ∃ v : Bool, (signal v).image e ∈ L := by
  obtain ⟨t, ht, hl, hn, hsub⟩ := switch_triangle e h hb hclosed he
  obtain ⟨s, hs, rfl⟩ := mem_map_iff.mp ht
  rw [card_image_of_injective _ e.injective] at hn
  have hsub' : ({0, 1} : Finset (Fin 6)).image e ⊆ s.image e := by
    rwa [image_insert, image_singleton]
  obtain ⟨v, hv⟩ := signal_in_triangle hs hn ((image_subset_image_iff e.injective).mp hsub')
  exact ⟨v, (L.isRelLowerSet_faces hl).2 (image_subset_image hv)
    ((show (signal v).Nonempty by cases v <;> decide).image e)⟩

end NeuralCodes.SAT
