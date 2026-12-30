module

public import TopComb.PosetSorting.GapWordRecurrence
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting the free classes of a face

In a simple network the gradients along the tight edges can be prescribed
independently. Together with one value on each class of equalities, they
form a coordinate system on vertex potentials. This supplies the number
of classes needed in the recurrence for ranked words.
-/

@[expose] public section
noncomputable section
open Finset Function
open scoped Classical

namespace TopComb.PosetSorting.GapModel

universe u
variable {V : Type u} {E Q : Type*} {P : GapModel V E} {π : V → Q}
    {F : Finset E} {h : E → ℝ}

private def freeSetoid (P : GapModel V E) (F : Finset E) : Setoid V where
  r a b := ∀ g, P.G.Free (F \ P.B) g → g a = g b
  iseqv := ⟨fun _ _ _ => rfl, fun h g hg => (h g hg).symm,
    fun h₁ h₂ g hg => (h₁ g hg).trans (h₂ g hg)⟩

private def coords (P : GapModel V E) (F : Finset E) (s : Q → V) :
    (V → ℝ) →ₗ[ℝ] ((Q → ℝ) × (↥(F \ P.B) → ℝ)) where
  toFun g := (fun q => g (s q), fun e => P.G.grad g e.val)
  map_add' f g := by
    apply Prod.ext
    · rfl
    · ext e
      simp [Network.grad]
      ring
  map_smul' c f := by
    apply Prod.ext
    · rfl
    · ext e
      simp [Network.grad,mul_sub]

private theorem coords_bijective (hp : Projection P F π)
    (hs : P.G.Simple h) (hf : P.G.Valid h F) :
    Bijective (P.coords F (surjInv hp.surj)) := by
  let s := surjInv hp.surj
  have hsec (q : Q) : π (s q) = q := surjInv_eq hp.surj q
  constructor
  · intro f g he
    have hfree : P.G.Free (F \ P.B) (f - g) := by
      intro e he'
      have hex : P.G.grad f e = P.G.grad g e := congrFun (congrArg Prod.snd he) ⟨e,he'⟩
      simp only [Network.grad,Pi.sub_apply] at hex ⊢
      linarith
    ext v
    have h₁ : f (s (π v)) = g (s (π v)) := congrFun (congrArg Prod.fst he) (π v)
    have h₂ := hp.desc _ hfree _ _ (hsec (π v))
    simp only [Pi.sub_apply] at h₂
    linarith
  · rintro ⟨y,z⟩
    obtain ⟨p,hp'⟩ := hs (F \ P.B) (hf.subset sdiff_subset)
      (fun e => if he : e ∈ F \ P.B then -z ⟨e,he⟩ else 0)
    refine ⟨fun v => y (π v) + (p v - p (s (π v))), ?_⟩
    apply Prod.ext
    · ext q
      change y (π (s q)) + (p (s q) - p (s (π (s q)))) = y q
      rw [hsec,sub_self,add_zero]
    · ext e
      specialize hp' e.val e.property
      rw [dite_eq_left e.property,Network.grad] at hp'
      change y (π (P.G.dst e)) + (p (P.G.dst e) - p (s (π (P.G.dst e)))) -
        (y (π (P.G.src e)) + (p (P.G.src e) - p (s (π (P.G.src e))))) = z e
      rw [hp.edges e e.property]
      linarith

variable [Fintype V]

/-- The number of free classes plus the number of tied edges is the number of vertices. -/
theorem Projection.card [Fintype Q] (hp : Projection P F π)
    (hs : P.G.Simple h) (hf : P.G.Valid h F) :
    Fintype.card Q + #(F \ P.B) = Fintype.card V := by
  have e := LinearEquiv.ofBijective _ (coords_bijective hp hs hf)
  simpa only [Module.finrank_prod,Module.finrank_pi,Fintype.card_coe] using e.finrank_eq.symm

/-- Quotient by equality of all free potentials. -/
theorem exists_projection (P : GapModel V E) (F : Finset E) :
    ∃ (Q : Type u) (_ : Fintype Q) (π : V → Q), Projection P F π := by
  let Q := Quotient (freeSetoid P F)
  let π : V → Q := Quotient.mk _
  have hπ : Surjective π := Quotient.mk_surjective
  refine ⟨Q,Fintype.ofSurjective π hπ,π,hπ,?_,?_⟩
  · intro e he
    apply Quotient.sound
    exact fun g hg => (sub_eq_zero.mp (hg e he)).symm
  · intro g hg a b he
    exact Quotient.exact he g hg

/-- The quotient of a face with three fixed distinguished edges. -/
theorem face_projection (hs : P.G.Simple h) (hf : P.G.Valid h F) (hB : P.B ⊆ F)
    {n : ℕ} (hcard : Fintype.card V = F.card + n) :
    ∃ (Q : Type u) (_ : Fintype Q) (π : V → Q), Projection P F π ∧ Fintype.card Q = n+3 := by
  obtain ⟨Q,hQ,π,hp⟩ := exists_projection P F
  have h := hp.card hs hf
  have hle := card_le_card hB
  rw [card_sdiff_of_subset hB, card_B] at h
  rw [card_B] at hle
  exact ⟨Q,hQ,π,hp,by omega⟩

/-- The word recurrence in terms of the dimension of a simple face. -/
theorem word_recurrence_of_simple [Fintype E] (P : GapModel V E) (k l u : ℕ)
    (hs : P.G.Simple h) (hf : P.G.Valid h F) (hB : P.B ⊆ F)
    (hcard : Fintype.card V = F.card + k+l+u+2)
    (hb : Bounds P) {g : V → ℝ} (hn : ∀ e ∉ P.B, 0 ≤ P.G.grad g e)
    (hg : P.G.Free (F \ P.B) g) :
    (∑ J ∈ P.words F k l u, P.weight g J) =
      (g P.y - g P.x) * (#(P.words F (k+1) l u) : ℝ) +
      (g P.z - g P.y) * (#(P.words F k (l+1) u) : ℝ) +
      ((g P.t - g P.o) - (g P.z - g P.x)) * (#(P.words F k l (u+1)) : ℝ) := by
  obtain ⟨Q,hQ,π,hp,hc⟩ := face_projection hs hf hB (n := k+l+u+2) (by omega)
  exact P.word_recurrence k l u hp hc hb hn hg

end TopComb.PosetSorting.GapModel
